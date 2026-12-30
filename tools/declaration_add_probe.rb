# frozen_string_literal: true

require "open3"
require_relative "../lib/prelude"

module DeclarationAddProbe
  module_function

  def native_rows
    exe = File.expand_path("../tmp/declaration_add_native.exe", __dir__)
    raise "run tools/build_declaration_add_native.ps1 first" unless File.file?(exe)

    output, status = Open3.capture2e(exe)
    raise "native declaration probe failed (#{status.exitstatus}): #{output}" unless status.success?
    parsed = output.lines.filter_map do |line|
      match = line.match(/^DECL_NATIVE (\S+) (\d+)$/)
      [match[1], native_status(match[2].to_i)] if match
    end
    raise "native declaration probe returned #{parsed.size} rows; expected 300" unless parsed.size == 300
    raise "native declaration probe returned duplicate labels" unless parsed.map(&:first).uniq.size == parsed.size
    parsed.to_h
  end

  def native_status(code)
    { 0 => :ok, 1 => :error, 2 => :timeout, 3 => :interrupted, 4 => :depth }.fetch(code)
  end

  def ruby_rows
    base = MiniLean::Prelude.new
    nat = ["const", "Nat", []]
    cases = {
      "axiom-sort" => [:axiom, { name: "DeclSweep.validSort", type: ["sort", 0] }],
      "axiom-pi" => [:axiom, { name: "DeclSweep.validPi", type: ["pi", nat, nat, "n", "default"] }],
      "axiom-not-sort" => [:axiom, { name: "DeclSweep.badNotSort", type: ["nat", 0] }],
      "definition-valid" => [:definition, { name: "DeclSweep.validDefinition", type: nat,
                                            value: ["const", "Nat.zero", []] }],
      "definition-invalid" => [:definition, { name: "DeclSweep.invalidDefinition", type: nat,
                                              value: ["sort", 0] }],
      "theorem-valid" => [:theorem, {
        name: "DeclSweep.validTheorem",
        type: ["app", ["app", ["app", ["const", "Eq", [1]], nat], ["const", "Nat.zero", []]], ["const", "Nat.zero", []]],
        value: ["app", ["app", ["const", "Eq.refl", [1]], nat], ["const", "Nat.zero", []]]
      }],
      "opaque-valid" => [:opaque, { name: "DeclSweep.validOpaque", type: nat,
                                    value: ["const", "Nat.zero", []] }],
      "mutual-partial" => [:mutual, { members: [{ name: "DeclSweep.partialMember", safety: :partial,
                                                  type: nat, value: ["const", "Nat.zero", []] }] }],
      "inductive-valid" => [:inductive, { families: {
        "DeclSweep.Inductive" => [["sort", 1], { "DeclSweep.Inductive.mk" => ["const", "DeclSweep.Inductive", []] }]
      } }]
    }
    rows = {}
    cases.each do |label, (kind, data)|
      (0..32).each do |limit|
        rows["#{label}-#{limit}"] = attempt(base, kind, data, limit: limit)
      end
    end
    cancelled = -> { true }
    rows["axiom-valid-cancelled"] = attempt(base, :axiom,
                                             { name: "DeclSweep.validSort", type: ["sort", 0] },
                                             limit: 8, cancelled: cancelled)
    rows["axiom-loose-cancelled"] = attempt(base, :axiom,
                                             { name: "DeclSweep.badLoose", type: ["var", 0] },
                                             limit: 8, cancelled: cancelled)
    rows["axiom-duplicate-cancelled"] = attempt(base, :axiom,
                                                 { name: "Nat", type: ["sort", 0] },
                                                 limit: 8, cancelled: cancelled)
    rows
  end

  def attempt(base, kind, data, limit:, cancelled: nil)
    Thread.new do
      base.add_decl_core(kind, max_heartbeats: limit, cancelled: cancelled, **data)
      :ok
    rescue MiniLean::HeartbeatExceeded
      :timeout
    rescue MiniLean::Interrupted
      :interrupted
    rescue MiniLean::Error
      :error
    end.value
  end

  def compare
    native = native_rows
    ruby = ruby_rows
    raise "declaration probe labels differ: Lean=#{native.keys} Ruby=#{ruby.keys}" unless native.keys.sort == ruby.keys.sort
    native.each do |label, official|
      observed = ruby.fetch(label)
      raise "declaration status mismatch for #{label}: Lean=#{official}, Ruby=#{observed}" unless observed == official
      puts "DECL_NATIVE #{label} #{official}"
    end
  end
end

DeclarationAddProbe.compare if $PROGRAM_NAME == __FILE__
