# frozen_string_literal: true

require "json"
require "open3"
require "fileutils"
require_relative "../lib/checker"
require_relative "signature"
require_relative "module_nodes"

# 公式モジュールの宣言を空の環境から再構築する。依存先を飛ばして公理化しない。
class ModuleReplay
  # 名前は import 文と出力先の両方に使う。空要素や改行、パス区切りは許可しない。
  TARGET = /\A(?:Init|Std)(?:\.[A-Za-z0-9_]+)*\z/
  # 同じ命題に複数の証明が付く場合は、登録前にすべての証明を検査する。
  def self.merge_modules(rows)
    names = {}
    rows.each do |source, entry|
      name = entry.fetch("name")
      sources, first, alternatives = names[name] ||= [[], entry, []]
      raise "duplicate in #{source}: #{name}" if sources.include?(source)
      unless first == entry
        metadata = %w[type body nodes deps]
        compatible = first["kind"] == "theorem" && first.except(*metadata) == entry.except(*metadata)
        raise "conflicting declaration: #{name}" unless compatible
        alternatives << entry unless alternatives.include?(entry)
      end
      sources << source
    end
    names.values.map do |_, first, alternatives|
      next first if alternatives.empty?

      deps = [first, *alternatives].flat_map { |entry| entry.fetch("deps") }.uniq
      first.merge("deps" => deps, "alternatives" => alternatives)
    end
  end

  DEFAULT_STEPS = 150_000

  attr_reader :checker

  # 選択した宣言から再帰的に環境を作る。途中まで登録できた環境は返さない。
  # 公理を使う場合は、呼び出し元が名前を明示する。
  def self.checked_environment(rows, roots:, allowed_axioms: [], **options)
    replay = new(merge_modules(rows), **options)
    results = replay.run(roots: roots, compare_metadata: true)
    results.each do |name, (status, detail)|
      case status
      when "checked", "generated", "primitive" then next
      when "assumed"
        raise "unexpected axiom: #{name}" unless allowed_axioms.include?(name)
      else
        raise "#{name}: #{status} #{detail}"
      end
    end
    replay.checker
  end

  # 計算規則の右辺は Signature が比較する。ここでは宣言全体の付加情報を照合する。
  def verify_metadata(entry)
    name = entry.fetch("name")
    info = checker.constant_info(name)
    safety = entry.fetch("unsafe") ? :unsafe : (entry.fetch("partial") ? :partial : :safe)
    raise "wrong safety: #{name}" unless info.safety == safety
    raise "wrong declaration kind: #{name}" unless info.kind.to_s == entry.fetch("kind")
    raise "wrong level count: #{name}" unless info.levels.size == entry.fetch("levels").size

    expected = entry.fetch("details").dup
    expected["all"] = entry.fetch("group") if %i[definition theorem opaque inductive recursor].include?(info.kind)
    expected["hint"] = entry.fetch("hint") if info.kind == :definition
    actual = info.details.except(:rules).transform_keys(&:to_s)
    actual.transform_values! { |value| value.is_a?(Symbol) ? value.to_s : value }
    raise "metadata mismatch: #{name} Lean #{expected.inspect} Ruby #{actual.inspect}" unless expected == actual
  end

  def initialize(entries, steps: DEFAULT_STEPS, module_names: [], origins: {}, extra_origins: {},
                 nat_max_bytes: MiniLean::NatSize.configured_bytes)
    raise ArgumentError, "expected a positive step limit" unless steps.is_a?(Integer) && steps.positive?
    @steps = steps
    @atoms = {}
    @entries = entries.to_h { |e| [e.fetch("name"), e] }
    raise "duplicate declaration" unless @entries.size == entries.size
    @origins = origins
    @checker = MiniLean::Checker.new(lean_nat: true, module_names: module_names, nat_max_bytes: nat_max_bytes)
    extra_origins.each { |name, index| @checker.record_extra_origin(name, index) }
    @results = {}
    @active = {}
  end

  def run(roots: @entries.keys, compare_metadata: false)
    @files = {}
    roots.each { |name| @entries.fetch(name) }
    @progress = block_given? ? proc { |*args| yield(*args) } : nil
    roots.sort.each { |name| visit(name) }
    @results.each do |name, (status, _)|
      next unless %w[checked assumed generated primitive].include?(status)
      verify_metadata(@entries.fetch(name)) if compare_metadata
      @checker.record_module_origin(name, @origins.fetch(name)) if @origins.key?(name)
    end
    @results
  ensure
    @files.each_value(&:close)
    @files = nil
  end

  # 部分検査では依存先を訪れて初めて対象が分かる。全宣言数を分母にしない。
  def run_logged(path, target, roots: nil)
    selection = roots ? { roots: roots } : {}
    File.open(path, "w") do |log|
      log.sync = true
      run(**selection, compare_metadata: true) do |done, total, name, result|
        log.puts JSON.generate([name, *result])
        count = roots ? "#{done} visited" : "#{done}/#{total}"
        warn "#{target} #{count}" if (done % 100).zero?
        warn "failed #{name} #{result.last[0, 80]}" if result.first == "failed"
      end
    end
  end

  private

  def signature(entry)
    nodes = entry["nodes"]
    nodes = nodes.read_from(@files) if @files && nodes.is_a?(ModuleNodes)
    Signature.new(entry["name"], entry["type"], entry["levels"], entry["body"],
                  nodes: nodes, atoms: @atoms)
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
    result = @results.fetch(name)
    @progress&.call(@results.size, @entries.size, name, result)
    result.first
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
    # Quot 自身の型には Eq が現れないが、四宣言の一括登録には必要。
    deps |= ["Eq"] if kind == "quotient"
    deps.each do |dep|
      status = visit(dep)
      return ["blocked", dep, status] unless %w[checked assumed generated primitive].include?(status)
    end

    @checker.with_limits(max_heartbeats: @steps) do
      case kind
      when "inductive"
        install_family(entry)
      when "constructor", "recursor"
        sig = signature(entry)
        @checker.verify_signature(sig.name, sig.params, sig.type, unsafe: entry["unsafe"])
        sig.compare_rules(@checker, entry.fetch("rules"), exact_binders: true) if kind == "recursor"
        ["generated"]
      when "quotient"
        @checker.install_quotient(include_sound: false)
        signature(entry).compare(@checker, exact_binders: true)
        ["primitive"]
      else
        return install_restricted(entry, members, safety) if safety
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
        [member.name, [member.type, member.proof, hint(row), row["group"]]]
      end
      @checker.mutual(definitions, levels: sig.params, safety: safety)
      members.each { |row| @results[row["name"]] = ["checked", safety] }
    else
      raise "unsupported safety" unless safety == :unsafe && %w[axiom opaque].include?(entry["kind"])
      raise "missing body" unless sig.proof || entry["kind"] == "axiom"
      if entry["kind"] == "axiom"
        @checker.unsafe_axiom(sig.name, sig.params, sig.type)
      else
        @checker.unsafe_opaque(sig.name, sig.params, sig.type, sig.proof, all: entry["group"])
      end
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
    @checker.inductive(group, parameters: entry["params"], levels: signature(entry).params,
                       unsafe: entry["unsafe"])
    group.each_key { |name| @results[name] = ["checked"] }
    ["checked"]
  end

  def install_value(entry)
    sig = signature(entry)
    kind = entry["kind"]
    raise "unknown declaration" unless %w[definition opaque theorem axiom].include?(kind)
    raise "missing body" unless sig.proof || kind == "axiom"
    if kind == "theorem"
      alternatives = entry.fetch("alternatives", []).map do |row|
        other = signature(row)
        raise "conflicting theorem type" unless sig.type == other.type
        other.proof
      end
      @checker.theorem(sig.name, sig.type, sig.proof, levels: sig.params,
                       alternatives: alternatives, all: entry["group"])
    else
      @checker.polymorphic(sig.name, sig.params, sig.type, sig.proof,
                           opaque: kind != "definition", hint: hint(entry), all: entry["group"])
    end
    [kind == "axiom" ? "assumed" : "checked"]
  end
end

def ModuleReplay.export(target)
  raise ArgumentError unless ModuleReplay::TARGET.match?(target)
  directory = "tmp/#{target}"
  FileUtils.mkdir_p(directory)
  parts = %w[Export TermTable Module].map { |file| File.read("tools/#{file}.lean", encoding: "UTF-8") }
  script = "#{directory}/Module.lean"
  File.write(script, (["import Lean.CoreM", "import #{target}"] + parts).join("\n"), encoding: "UTF-8")
  path = "#{directory}/modules.jsonl"
  out, status = Open3.capture2e({ "REPLAY_MODULE" => target }, "lean", script)
  abort out unless status.success?
  rows = ModuleNodes.read_rows(path)
  abort "incomplete export" unless out.lines.map(&:strip).include?("EXPORTED #{rows.size}") && rows.any?
  [rows, out]
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(File.expand_path("..", __dir__))
  require "optparse"
  steps = ModuleReplay::DEFAULT_STEPS
  roots = []
  variants = negative = inductives = false
  OptionParser.new do |options|
    options.on("--steps=N", Integer) { |n| steps = n }
    options.on("--only=NAME", String) { |name| roots << name }
    options.on("--variants") { variants = true }
    options.on("--inductives") { inductives = true }
    options.on("--negative") { negative = true }
  end.parse!
  abort "expected positive --steps" unless steps.positive?
  abort "choose one mode" if [negative, variants, inductives, !roots.empty?].count(true) > 1
  warn "Ruby step limit per declaration: #{steps}"
  targets = ARGV
  target = targets.first || "Init.Prelude"
  abort "expected one Init or Std module" unless targets.size <= 1 && ModuleReplay::TARGET.match?(target)
  directory = "tmp/#{target}"
  rows, out = ModuleReplay.export(target)
  entries = ModuleReplay.merge_modules(rows)
  module_names = JSON.parse(out.lines.find { |line| line.start_with?("MODULES ") }.delete_prefix("MODULES "))
  indices = module_names.each_with_index.to_h
  origins = {}
  rows.each do |source, entry|
    origins[entry.fetch("name")] ||= indices.fetch(source)
  end
  out.lines.grep(/^EXTRA /).each do |line|
    source, name = JSON.parse(line.delete_prefix("EXTRA "))
    origins[name] = [origins.fetch(name), indices.fetch(source)].min if origins.key?(name)
  end
  extras = out.lines.grep(/^CODEGEN /).map { |line| JSON.parse(line.delete_prefix("CODEGEN ")) }
  extra_origins = {}
  extras.each do |source, name, _, _|
    extra_origins[name] ||= indices.fetch(source)
  end
  options = { steps: steps, module_names: module_names, origins: origins, extra_origins: extra_origins }
  entries.each do |entry|
    name = entry.fetch("name")
    next if extra_origins.key?(name) # 二つの表にある名前の優先順位は登録後に照合する。
    abort "module mismatch: #{name}" unless origins.fetch(name) == entry.fetch("origin")
  end
  if inductives
    # 型から再帰子への依存はないため、生成物も明示的に検査対象に加える。
    families = entries.group_by { |entry| entry.fetch("kind") }
    %w[inductive constructor recursor].each do |kind|
      members = families.fetch(kind, [])
      puts "#{kind} #{members.size}"
      roots.concat(members.map { |entry| entry.fetch("name") })
    end
    abort "no inductive declarations" if roots.empty?
  end
  if roots.any?
    unknown = roots - entries.map { |entry| entry.fetch("name") }
    abort "unknown declarations: #{unknown.join(', ')}" if unknown.any?
    replay = ModuleReplay.new(entries, **options)
    results = replay.run_logged("#{directory}/selected-progress.jsonl", target, roots: roots)
    File.write("#{directory}/selected.json", JSON.pretty_generate(results.sort.to_h))
    puts "PARTIAL #{roots.size} selected declarations and dependencies"
    p results.values.map(&:first).tally
    abort "selection failed" if results.values.any? { |status,| %w[failed blocked].include?(status) }
    exit 0
  end

  if variants
    roots = entries.select { |e| e.key?("alternatives") }.map { |e| e.fetch("name") }
    abort "no alternative proofs" if roots.empty?
    results = ModuleReplay.new(entries, **options).run(roots: roots, compare_metadata: true)
    File.write("#{directory}/variants.json", JSON.pretty_generate(results.sort.to_h))
    puts "PARTIAL #{roots.size} theorems and dependencies"
    p results.values.map(&:first).tally
    abort "variant rejected" unless roots.all? { |n| results.fetch(n).first == "checked" }
    exit 0
  end

  replay = ModuleReplay.new(entries, **options)
  results = replay.run_logged("#{directory}/progress.jsonl", target)
  File.write("#{directory}/replay.json", JSON.pretty_generate(results.sort.to_h))
  counts = results.values.map(&:first).tally
  p counts
  recursors = entries.select { |entry| entry["kind"] == "recursor" && results.fetch(entry["name"]).first == "generated" }
  puts "RULES #{recursors.size} recursors, #{recursors.sum { |entry| entry.fetch('rules').size }} rules"
  # 証明が公理に置き換わっても件数だけでは気づけない。公理名も固定する。
  axioms = results.select { |_, result| result.first == "assumed" }.keys.sort
  expected = %w[Classical.choice Quot.lcInv Quot.sound isScalarObj lcAny lcCast
                lcErased lcProof lcUnreachable lcVoid sorryAx]
  expected << "propext" if rows.any? { |source, _| source == "Init.Core" }
  abort "unexpected axioms" unless axioms == expected.sort
  totals = {
    "Init" => [67950, 1456, 4, 12],
    "Init.Prelude" => [2051, 285, 4, 11],
    "Init.Core" => [4040, 437, 4, 12],
    "Init.Data.Nat.Basic" => [4931, 439, 4, 12],
    "Init.Data.List.Basic" => [5706, 477, 4, 12],
    "Init.Data.List.Lemmas" => [12959, 658, 4, 12],
    "Init.Data.Array.Lemmas" => [20928, 690, 4, 12],
    "Init.Data.String.Basic" => [33734, 762, 4, 12]
  }
  abort "replay failed" if counts.key?("failed") || counts.key?("blocked")
  entries.each do |entry|
    name = entry.fetch("name")
    abort "missing module for #{name}" unless replay.checker.module_index_for(name) == entry.fetch("origin")
  end
  puts "ORIGINS #{entries.size} declarations in #{origins.values.uniq.size} modules"
  extras.each do |_, name, expected_index, declared|
    abort "wrong auxiliary origin: #{name}" unless replay.checker.module_index_for(name) == expected_index
    next if declared
    begin
      replay.checker.constant_info(name)
      abort "unexpected declaration: #{name}"
    rescue MiniLean::Error => e
      raise unless e.kind == :unknownConstant
    end
  end
  puts "CODEGEN #{extra_origins.size} auxiliary names"
  expected_extras = { "Init.Prelude" => 411, "Init.Core" => 4347 }[target]
  abort "incomplete auxiliary names" if expected_extras && extra_origins.size != expected_extras
  if totals.key?(target)
    abort "unexpected totals" unless counts.values_at("checked", "generated", "primitive", "assumed") == totals[target]
  end

  if negative
    # メモリ上のコピーだけを書き換え、公式ファイルと正常時の記録は残す。
    name = "Nat.mul_pos"
    theorem = entries.find { |e| e["name"] == name && e["kind"] == "theorem" }
    raise "missing theorem" unless theorem
    theorem["body"] = ["sort", 0]
    invalid = ModuleReplay.new(entries, **options).run
    abort "bad proof accepted" unless invalid.fetch(name).first == "failed"
    abort "dependent declaration accepted" unless invalid.value?(["blocked", name, "failed"])
    puts "REJECTED #{name} and blocked its dependents"
  end
end
