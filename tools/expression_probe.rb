# frozen_string_literal: true

require_relative "module_replay"

# 式をデータとして表す Lean.Expr と、その判定関数を Ruby カーネルで計算する。
module ExpressionProbe
  extend MiniLean::Terms
  module_function

  def samples
    FileUtils.mkdir_p("tmp")
    parts = %w[Export Expression].map { |name| File.read("tools/#{name}.lean", encoding: "UTF-8") }
    script = "tmp/RunExpression.lean"
    File.write(script, (["import Lean.CoreM"] + parts).join("\n"), encoding: "UTF-8")
    out, status = Open3.capture2e("lean", script)
    abort out unless status.success?
    out.lines.grep(/^EXPR /).map { |line| JSON.parse(line.delete_prefix("EXPR ")) }
  end

  def compare(rows)
    cases = samples
    predicates = cases.first.fetch(2)
    constructors = cases.map { |term,| spine(term).first.fetch(1) }
    raise "incomplete expression cases" unless cases.size == 12 && constructors.uniq.size == 12
    raise "incomplete predicates" unless predicates.size == 12 && predicates.uniq.size == 12

    roots = %w[Lean.Expr.rec Lean.Level.rec Lean.Literal.rec Bool.true Bool.false]
    roots |= predicates | cases.flat_map { |_, deps,| deps }
    replay = ModuleReplay.from_export(rows, steps: 2_000_000)
    results = replay.run(roots: roots, compare_metadata: true)
    axioms = results.select { |_, result| result.first == "assumed" }.keys.sort
    puts "Axioms #{axioms.join(', ')}"
    raise "unexpected axioms" unless axioms == %w[Classical.choice propext]
    results.each do |name, (status, detail)|
      raise "#{name} #{status} #{detail}" unless %w[checked generated primitive assumed].include?(status)
    end
    kernel = replay.checker
    puts results.values.map(&:first).tally
    expected = kernel.constant_info("Lean.Expr").details.fetch(:constructors)
    raise "constructor list mismatch" unless constructors.sort == expected.sort

    cases.each_with_index do |(sample, _, names, answers), i|
      raise "inconsistent matrix" unless names == predicates && answers.size == names.size
      raise "wrong sample type" unless kernel.kernel_check(sample) == const("Lean.Expr")
      names.zip(answers).each do |name, answer|
        term = app(const(name), sample)
        raise "wrong type for #{name}" unless kernel.kernel_check(term) == const("Bool")
        actual = kernel.kernel_whnf(term)
        unless actual == const("Bool.#{answer}")
          raise "#{name} on #{constructors[i]}: expected #{answer}, got #{actual.inspect}"
        end
      end
      puts "#{constructors[i]} #{answers.map { |ok| ok ? 1 : 0 }.join}"
    end
    puts "EXPR #{cases.size * predicates.size} comparisons"
  end
end

if $PROGRAM_NAME == __FILE__
  Dir.chdir(File.expand_path("..", __dir__))
  rows = case ARGV
         in [] then ModuleReplay.export("Lean.Expr").first
         in ["--reuse"] then ModuleExport.read("tmp/Lean.Expr/modules.jsonl")
         else abort "usage: ruby tools/expression_probe.rb [--reuse]"
         end
  ExpressionProbe.compare(rows)
end
