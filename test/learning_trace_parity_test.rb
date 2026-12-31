# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../lib/learning_trace"
require_relative "../lib/official_lean_verifier"

class LearningTraceParityTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @identity_type = pi(sort(1), pi(var(0), var(1), name: "x"), name: "A")
    @identity = lam(sort(1), lam(var(0), var(0), name: "x"), name: "A")
    @application = app(app(@identity, const("Nat")), nat(3))
    @addition = app(const("Nat.add"), nat(2), nat(3))
    @wrong_dependent_term = lam(sort(1), lam(var(0), var(1), name: "x"), name: "A")
  end

  def test_traced_and_untraced_results_match_explicit_dependent_reduction_outcomes
    plain = MiniLean::Prelude.new
    traced = MiniLean::Prelude.new
    plain_values = [plain.check(@identity, @identity_type), plain.infer(@application),
                    plain.whnf(@application), plain.infer(@addition), plain.whnf(@addition)]
    trace = nil
    traced_values = traced.with_learning_trace do |recorder|
      trace = recorder
      [traced.check(@identity, @identity_type), traced.infer(@application), traced.whnf(@application),
       traced.infer(@addition), traced.whnf(@addition)]
    end

    assert_equal [true, const("Nat"), nat(3), const("Nat"), nat(5)], plain_values
    assert_equal plain_values, traced_values
    assert trace.events.any? { |event| event[:event] == :step }
    assert trace.events.all? { |event| event.frozen? }

    bad_error = assert_raises(MiniLean::Error) { plain.check(@wrong_dependent_term, @identity_type) }
    traced_error = assert_raises(MiniLean::Error) do
      traced.with_learning_trace { traced.check(@wrong_dependent_term, @identity_type) }
    end
    assert_equal [bad_error.kind, bad_error.message], [traced_error.kind, traced_error.message]

    verified = MiniLean::OfficialLeanVerifier.new.verify_many([
      { term: @identity, type: @identity_type },
      { term: @application, type: const("Nat") },
      { term: @addition, type: const("Nat") },
      { term: @wrong_dependent_term, type: @identity_type }
    ])
    skip "official Lean 4.37.1 unavailable: #{verified.first.message}" if verified.first.status == :unavailable
    assert_equal %i[accepted accepted accepted rejected], verified.map(&:status)
  end

  def test_nested_traces_restore_the_previous_observer_and_keep_snapshots
    checker = MiniLean::Checker.new
    input = ["mdata", {}, ["nat", 7]]
    snapshot = Marshal.load(Marshal.dump(input))
    outer = nil
    inner = nil
    checker.with_learning_trace do |outer_recorder|
      outer = outer_recorder
      assert_equal const("Nat"), checker.infer(input)
      checker.with_learning_trace do |inner_recorder|
        inner = inner_recorder
        assert_equal nat(8), checker.whnf(nat(8))
      end
      assert_equal const("Nat"), checker.infer(nat(9))
    end

    assert_equal snapshot, input
    assert_equal 3, outer.events.count { |event| event[:event] == :start }
    assert_equal 1, inner.events.count { |event| event[:event] == :start }
    refute_same outer, inner
    outer_snapshot = outer.events.find { |event| event[:event] == :start }[:input]
    input[2][1] = 999
    refute_equal input.inspect, outer_snapshot
    assert_equal outer_snapshot, outer.events.find { |event| event[:event] == :start }[:input]
    before = outer.events.length
    checker.infer(nat(10))
    assert_equal before, outer.events.length
  end

  def test_trace_records_budget_error_and_restores_checker_afterward
    checker = MiniLean::Prelude.new
    term = 16.times.reduce(nat(0)) { |value, _| app(const("Nat.succ"), value) }
    plain_error = assert_raises(MiniLean::DepthExceeded) do
      checker.with_limits(max_rec_depth: 1) { checker.infer(term) }
    end
    recorder = nil
    traced_error = assert_raises(MiniLean::DepthExceeded) do
      checker.with_limits(max_rec_depth: 1) do
        checker.with_learning_trace do |trace|
          recorder = trace
          checker.infer(term)
        end
      end
    end
    assert_equal [plain_error.kind, plain_error.message], [traced_error.kind, traced_error.message]
    assert_equal :error, recorder.events.last[:event]
    assert_equal :infer, recorder.events.last[:operation]
    assert_equal const("Nat"), checker.infer(nat(2))
  end
end
