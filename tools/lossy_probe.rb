# frozen_string_literal: true

require_relative "module_replay"

# 公式版の最小予算と Ruby の消費量を比較し、展開回数の異なる定義を表示する。
module LossyProbe
  SOURCE = "Init.Data.String.Lemmas.Lossy"
  TARGET = "_private.#{SOURCE}.0.String.fromUTF8Lossy_surrogate_append._proof_1_10"
  module_function

  def official
    output, status = Open3.capture2e("lean", "tools/LossyBudget.lean")
    abort output unless status.success?
    cost = output[/^COST #{Regexp.escape(TARGET)} (\d+) ok/, 1]
    counts = output.scan(/^UNFOLD (.+) (\d+)/).to_h.transform_values(&:to_i)
    abort "incomplete Lean measurements" unless cost && !counts.empty?
    [Integer(cost), counts]
  end

  def measure(rows)
    entries = ModuleReplay.merge_modules(rows)
    target = entries.find { |entry| entry.fetch("name") == TARGET }
    abort "missing #{TARGET}" unless target
    replay = ModuleReplay.new(entries, steps: 2_000_000)
    deps = replay.run(roots: target.fetch("deps"))
    deps.each do |name, result|
      abort "#{name} #{result.inspect}" unless %w[checked assumed primitive generated].include?(result.first)
    end
    # 依存先の検査が終わってから、対象の証明だけを新しいスレッドで測る。
    sig = Signature.new(TARGET, target.fetch("type"), target.fetch("levels"),
                        target.fetch("body"), nodes: target.fetch("nodes"))
    replay.checker.enable_diagnostics
    Thread.new do
      checked = replay.checker.add_decl_core(:theorem, name: "lossProbe", levels: sig.params,
                                             type: sig.type, value: sig.proof, max_rec_depth: 100_000)
      [MiniLean::Budget.kernel_counter.total, checked.unfold_counts]
    end.value
  end

  def compare(expected, actual)
    lean, left = expected
    ruby, right = actual
    puts "HEARTBEATS Lean=#{lean} Ruby=#{ruby}"
    names = left.keys | right.keys
    differences = names.select { |name| left[name] != right[name] }
    differences.sort.each do |name|
      puts "UNFOLD #{name} Lean=#{left.fetch(name, 0)} Ruby=#{right.fetch(name, 0)}"
    end
    puts "MATCHED #{names.size - differences.size}/#{names.size}"
    lean == ruby && differences.empty?
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(File.expand_path("..", __dir__))
  abort "usage: ruby tools/lossy_probe.rb [--reuse]" unless [[], ["--reuse"]].include?(ARGV)
  expected = LossyProbe.official
  rows = if ARGV.empty?
           ModuleReplay.export(LossyProbe::SOURCE).first
         else
           ModuleNodes.read_rows("tmp/#{LossyProbe::SOURCE}/modules.jsonl")
         end
  exit LossyProbe.compare(expected, LossyProbe.measure(rows))
end
