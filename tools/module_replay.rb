# frozen_string_literal: true

require "json"
require "open3"
require "fileutils"
require_relative "../lib/checker"
require_relative "signature"

# Init.Prelude の宣言を空の環境から再構築する。依存先を飛ばして公理化しない。
class ModuleReplay
  def initialize(entries)
    @entries = entries.to_h { |e| [e.fetch("name"), e] }
    raise "duplicate declaration" unless @entries.size == entries.size
    @checker = MiniLean::Checker.new(lean_nat: true)
    @results = {}
    @active = {}
  end

  def run
    @entries.keys.sort.each { |name| visit(name) }
    @results
  end

  private

  def signature(entry)
    Signature.new(entry["name"], entry["type"], entry["levels"], entry["body"])
  end

  def visit(name)
    return @results[name].first if @results.key?(name)
    return "cycle" if @active[name]
    return "missing" unless @entries.key?(name)

    @active[name] = true
    begin
      entry = @entries.fetch(name)
      @results[name] = replay(entry)
    rescue MiniLean::Error, SystemStackError, RuntimeError => e
      @results[name] = ["failed", e.message[0, 300]]
    ensure
      @active.delete(name)
    end
    @results.fetch(name).first
  end

  def replay(entry)
    kind = entry["kind"]
    safety = entry["unsafe"] ? :unsafe : (:partial if entry["partial"])
    members = if kind == "inductive"
                family_members(entry)
              elsif safety && kind == "definition"
                entry["group"].map { |name| @entries.fetch(name) }
              else
                [entry]
              end
    deps = members.flat_map { |m| m.fetch("deps") }.uniq
    deps -= members.map { |m| m["name"] } if kind == "inductive" || (safety && kind == "definition")
    deps |= entry["group"] if %w[constructor recursor].include?(kind)
    deps.each do |dep|
      status = visit(dep)
      return ["blocked", dep, status] unless %w[checked assumed generated primitive].include?(status)
    end

    @checker.with_limits(max_heartbeats: 150_000) do
      return install_restricted(entry, members, safety) if safety
      case kind
      when "inductive"
        install_family(entry)
      when "constructor", "recursor"
        signature(entry).compare(@checker)
        ["generated"]
      when "quotient"
        unless @quotient
          @checker.install_quotient(include_sound: false)
          @quotient = true
        end
        signature(entry).compare(@checker)
        ["primitive"]
      else
        install_value(entry)
      end
    end
  end

  def install_restricted(entry, members, safety)
    sig = signature(entry)
    if entry["kind"] == "definition"
      raise "invalid group" unless members.include?(entry)
      definitions = members.map do |row|
        member = signature(row)
        raise "invalid member" unless row[safety.to_s] && member.params == sig.params && member.proof
        [member.name, [member.type, member.proof, hint(row)]]
      end
      @checker.mutual(definitions, levels: sig.params, safety: safety)
      members.each { |row| @results[row["name"]] = ["checked", safety] }
    else
      raise "unsupported safety" unless safety == :unsafe && %w[axiom opaque].include?(entry["kind"])
      raise "missing body" unless sig.proof || entry["kind"] == "axiom"
      @checker.unsafe_opaque(sig.name, sig.params, sig.type, sig.proof)
    end
    [entry["kind"] == "axiom" ? "assumed" : "checked", safety]
  end

  def hint(entry)
    value = entry["hint"]
    value.is_a?(String) ? value.to_sym : value
  end

  def family_members(entry)
    entry["group"].flat_map do |name|
      type = @entries.fetch(name)
      [type, *type["ctors"].map { |ctor| @entries.fetch(ctor) }]
    end
  end

  def install_family(entry)
    group = entry["group"].to_h do |name|
      row = @entries.fetch(name)
      cases = row["ctors"].to_h { |ctor| [ctor, signature(@entries.fetch(ctor)).type] }
      [name, [signature(row).type, cases]]
    end
    @checker.inductive(group, parameters: entry["params"], levels: signature(entry).params)
    group.each_key { |name| @results[name] = ["checked"] }
    ["checked"]
  end

  def install_value(entry)
    sig = signature(entry)
    kind = entry["kind"]
    raise "unknown declaration" unless %w[definition opaque theorem axiom].include?(kind)
    raise "missing body" unless sig.proof || kind == "axiom"
    if kind == "theorem"
      @checker.with_levels(sig.params) do
        raise "not a proposition" unless MiniLean::Levels.equal?(@checker.universe(sig.type), 0)
      end
    end
    @checker.polymorphic(sig.name, sig.params, sig.type, sig.proof,
                         opaque: kind != "definition", hint: hint(entry))
    [kind == "axiom" ? "assumed" : "checked"]
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(File.expand_path("..", __dir__))
  FileUtils.mkdir_p("tmp")
  parts = %w[Export Module].map { |file| File.read("tools/#{file}.lean", encoding: "UTF-8") }
  File.write("tmp/Module.lean", (["import Lean.CoreM"] + parts).join("\n"), encoding: "UTF-8")
  out, status = Open3.capture2e("lean", "tmp/Module.lean")
  abort out unless status.success?
  entries = File.foreach("tmp/prelude.jsonl", encoding: "UTF-8").map do |line|
    JSON.parse(line, max_nesting: false)
  end
  abort "incomplete export" unless out.lines.map(&:strip).include?("EXPORTED #{entries.size}") && entries.size == 2351
  results = ModuleReplay.new(entries).run
  File.write("tmp/replay.json", JSON.pretty_generate(results.sort.to_h))
  counts = results.values.map(&:first).tally
  p counts
  # 証明が公理に置き換わっても件数だけでは気づけない。公理名も固定する。
  axioms = results.select { |_, result| result.first == "assumed" }.keys.sort
  expected = %w[Classical.choice Quot.lcInv Quot.sound isScalarObj lcAny lcCast
                lcErased lcProof lcUnreachable lcVoid sorryAx]
  abort "unexpected axioms" unless axioms == expected.sort
  abort "unexpected totals" unless counts == {
    "checked" => 2051, "generated" => 285, "primitive" => 4, "assumed" => 11
  }

  if ARGV.include?("--negative")
    # メモリ上のコピーだけを書き換え、公式ファイルと正常時の記録は残す。
    name = "Nat.mul_pos"
    theorem = entries.find { |e| e["name"] == name && e["kind"] == "theorem" }
    raise "missing theorem" unless theorem
    theorem["body"] = ["sort", 0]
    invalid = ModuleReplay.new(entries).run
    abort "bad proof accepted" unless invalid.fetch(name).first == "failed"
    abort "dependent declaration accepted" unless invalid.value?(["blocked", name, "failed"])
    puts "REJECTED #{name} and blocked its dependents"
  end
end
