# frozen_string_literal: true

require_relative "../lib/checker"

checker = MiniLean::Checker.new
term = ["mdata", { "source" => "example" }, ["nat", 12]]
addition = checker.app(checker.const("Nat.add"), checker.nat(2), checker.nat(3))

# 通常は記録しない。ブロック内だけ実際の推論・簡約呼び出しを記録する。
checker.with_learning_trace do |trace|
  inferred_type = checker.infer(term)
  reduced_term = checker.whnf(addition)

  puts "推論結果: #{inferred_type.inspect}"
  puts "簡約結果: #{reduced_term.inspect}"
  puts "\n構造化イベント:"
  trace.events.each { |event| p event }
  puts "\n学習用の木:"
  puts trace.render_japanese
end
