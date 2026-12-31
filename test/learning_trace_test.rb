# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/checker"

class LearningTraceTest < Minitest::Test
  def test_trace_is_opt_in_and_does_not_change_inference_or_reduction
    checker = MiniLean::Checker.new
    term = ["mdata", {}, ["nat", 7]]
    addition = checker.app(checker.const("Nat.add"), checker.nat(2), checker.nat(3))
    expected_type = checker.infer(term)
    expected_value = checker.whnf(addition)
    recorder = nil

    checker.with_learning_trace do |trace|
      recorder = trace
      assert_equal expected_type, checker.infer(term)
      assert_equal expected_value, checker.whnf(addition)
    end

    assert_equal expected_type, checker.infer(term)
    assert_equal expected_value, checker.whnf(addition)
    assert_operator recorder.events.length, :>=, 4
    infer_events = recorder.events.select { |event| event[:operation] == :infer }
    whnf_events = recorder.events.select { |event| event[:operation] == :whnf }
    assert_equal %i[start start result result], infer_events.map { |event| event[:event] }
    assert_equal 3, whnf_events.count { |event| event[:event] == :start }
    assert_equal 3, whnf_events.count { |event| event[:event] == :result }
    assert_equal 1, whnf_events.count { |event| event[:event] == :step }
    assert_equal infer_events.first[:id], infer_events[1][:parent_id]
    assert_match(/型推論/, recorder.render_japanese)
    assert_match(/弱頭簡約/, recorder.render_japanese)
    assert recorder.events.any? { |event| event[:event] == :step && event[:rule] == "リテラル・プリミティブ" }
  end

  def test_nested_calls_form_a_tree_and_errors_are_recorded_and_scope_is_cleaned
    checker = MiniLean::Checker.new
    recorder = nil
    error = assert_raises(MiniLean::Error) do
      checker.with_learning_trace do |trace|
        recorder = trace
        checker.infer(["mvar", 0])
      end
    end
    assert_match(/meta variables/, error.message)
    assert_equal :error, recorder.events.last[:event]
    assert_equal :infer, recorder.events.last[:operation]

    # The previous observer was restored even when inference raised.
    next_recorder = nil
    checker.with_learning_trace do |trace|
      next_recorder = trace
      checker.infer(["nat", 1])
    end
    assert_equal [1], next_recorder.events.select { |event| event[:event] == :start }.map { |event| event[:id] }
  end

  def test_nested_trace_scope_restores_the_outer_recorder
    checker = MiniLean::Checker.new
    outer = nil
    inner = nil
    checker.with_learning_trace do |trace|
      outer = trace
      checker.infer(["nat", 1])
      checker.with_learning_trace do |nested|
        inner = nested
        checker.infer(["nat", 2])
      end
      checker.infer(["nat", 3])
    end

    assert_equal 2, outer.events.count { |event| event[:event] == :start }
    assert_equal 1, inner.events.count { |event| event[:event] == :start }
    refute_equal outer, inner
  end
end
