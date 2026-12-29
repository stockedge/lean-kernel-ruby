# frozen_string_literal: true

require_relative "module_replay"

# 入力と弱頭正規形を公式カーネルから取得し、束縛名や注釈も含めて比べる。
module NatHeadProbe
  extend MiniLean::Terms
  module_function

  def official
    path = "tmp/NatHeads.lean"
    FileUtils.mkdir_p("tmp")
    parts = %w[Export NatHeads CompareNat].map { |name| File.read("tools/#{name}.lean", encoding: "UTF-8") }
    File.write(path, (["import Lean.CoreM"] + parts).join("\n"), encoding: "UTF-8")
    out, status = Open3.capture2e("lean", path)
    abort out unless status.success?
    heads = out.lines.grep(/^HEAD /).map { |line| JSON.parse(line.delete_prefix("HEAD "), max_nesting: false) }
    comparisons = out.lines.grep(/^COMPARE /).map { |line| JSON.parse(line.delete_prefix("COMPARE ")) }
    [heads, comparisons]
  end

  def prepare(rows, names)
    checker = ModuleReplay.checked_environment(rows, roots: names + %w[Eq Nat.pred],
                                               allowed_axioms: %w[propext Classical.choice],
                                               steps: 2_000_000)
    entry = MiniLean::Context::DiagnosticScope::Entry.new(
      variable: ["fvar", "n"], name: "n", info: "default", type: const("Nat"), value: nil
    )
    checker.in_local_context([entry])
  end

  def compare(rows, cases, comparisons)
    names = (["Nat.add"] + MiniLean::Primitives::OPERATIONS.keys.map { |op| "Nat.#{op}" }).sort
    keys = names.product(%w[nz zn nn ns sn ss nt tn tt])
    abort "incomplete comparisons" unless cases.map { |row| row.take(2) }.sort == keys.sort
    checker = prepare(rows, names)
    if rows.is_a?(ModuleExport)
      names.each do |name|
        raise "missing module for #{name}" unless checker.module_name_for(name)
      end
      puts "ORIGINS #{names.size} operations"
    end
    failures = []
    cases.each do |name, label, term, type, head|
      abort "type mismatch: #{name} #{label}" unless checker.kernel_check(term) == type
      actual = checker.kernel_whnf(term)
      next if actual == head

      failures << [name, label]
      File.write("tmp/#{name}-#{label}.json", JSON.generate([head, actual], max_nesting: false))
    end
    abort "different heads: #{failures.inspect}" unless failures.empty?
    puts "MATCHED #{cases.size} types and heads"
    abort "incomplete comparisons" unless comparisons.map(&:first).uniq.size == 25 && comparisons.size == 25
    comparisons.each do |label, left, right, expected|
      checker.check(left, checker.infer(right))
      abort "different equality: #{label}" unless checker.kernel_is_def_eq?(left, right) == expected
    end
    puts "MATCHED #{comparisons.size} equality checks"
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(File.expand_path("..", __dir__))
  reuse = ARGV.delete("--reuse")
  abort "usage: ruby tools/nat_head_probe.rb [--reuse]" unless ARGV.empty?
  rows = reuse ? ModuleExport.read("tmp/Init.Data.Nat/modules.jsonl") : ModuleReplay.export("Init.Data.Nat").first
  NatHeadProbe.compare(rows, *NatHeadProbe.official)
end
