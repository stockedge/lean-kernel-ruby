# frozen_string_literal: true

require_relative "module_replay"

# 公式版の最小予算と Ruby の消費量を比較し、展開回数の異なる定義を表示する。
module LossyProbe
  SOURCE = "Init.Data.String.Lemmas.Lossy"
  TARGET = "_private.#{SOURCE}.0.String.fromUTF8Lossy_surrogate_append._proof_1_10"
  module_function

  def official(x, y)
    env = { "LOSSY_X" => x.to_s, "LOSSY_Y" => y.to_s }
    output, status = Open3.capture2e(env, "lean", "tools/LossyBudget.lean")
    abort output unless status.success?
    cost = output[/^COST #{Regexp.escape(TARGET)} (\d+) ok/, 1]
    counts = output.scan(/^UNFOLD (.+) (\d+)/).to_h.transform_values(&:to_i)
    abort "incomplete Lean measurements" unless cost && !counts.empty?
    [Integer(cost), counts]
  end

  def prepare(rows)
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
    [replay.checker, sig]
  end

  def resize(term, x, y, memo = {}.compare_by_identity)
    return term unless term.is_a?(Array)
    memo[term] ||= case term
                   in ["nat", 32] then ["nat", x]
                   in ["nat", 64] then ["nat", y]
                   else term.map { |part| resize(part, x, y, memo) }
                   end
  end

  def measure(checker, sig, x, y)
    type, proof = resize([sig.type, sig.proof], x, y)
    Thread.new do
      checked = checker.add_decl_core(:theorem, name: "lossProbe", levels: sig.params,
                                      type: type, value: proof, max_rec_depth: 100_000)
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
  small = ARGV.delete("--small")
  abort "usage: ruby tools/lossy_probe.rb [--reuse] [--small]" unless [[], ["--reuse"]].include?(ARGV)
  rows = if ARGV.empty?
           ModuleReplay.export(LossyProbe::SOURCE).first
         else
           ModuleNodes.read_rows("tmp/#{LossyProbe::SOURCE}/modules.jsonl")
         end
  checker, sig = LossyProbe.prepare(rows)
  sizes = small ? [[0, 0], [1, 0], [1, 1], [1, 2], [2, 1], [2, 2], [4, 8]] : [[32, 64]]
  results = sizes.map do |x, y|
    puts "BOUNDS #{x} #{y}"
    LossyProbe.compare(LossyProbe.official(x, y), LossyProbe.measure(checker, sig, x, y))
  end
  exit results.all?
end
