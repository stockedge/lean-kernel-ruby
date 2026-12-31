# frozen_string_literal: true

require "minitest/autorun"
require "stringio"
require_relative "../lib/learning_repl"

class ReplProofTest < Minitest::Test
  def setup
    @output = StringIO.new
    @repl = MiniLean::LearningRepl.new(output: @output)
  end

  def test_prove_runs_script_checks_term_and_verifies_with_official_lean
    result = @repl.process_line(
      "#prove forall (A : Type) (x : A), A := by intro A; intro x; assumption"
    )

    assert_equal :prove, result.first
    details = result.fetch(1)
    assert_equal :accepted, details.fetch(:verification_status)
    assert_equal "lam", details.fetch(:term).first
    assert_match(/証明項:/, @output.string)
    assert_match(/公式 Lean 検証: 受理/, @output.string)
  end

  def test_goal_macro_and_registered_ruby_tactic_extension
    @repl = MiniLean::LearningRepl.new(output: @output, verifier: verifier_result(:accepted, "registered tactic fixture"))
    @repl.register_macro("natIdentityGoal", arity: 0) do
      [:pi, "x", [:name, "Nat"], [:name, "Nat"]]
    end
    @repl.register_tactic(:named) do |proof, name|
      proof.solve!(proof.goal.hypothesis(name))
    end

    result = @repl.process_line("#prove @natIdentityGoal() := by intro x; named x")

    assert_equal :prove, result.first
    assert_equal :accepted, result.last.fetch(:verification_status)
    assert_match(/公式 Lean 検証: 受理/, @output.string)
  end

  def test_rejected_and_unavailable_verifier_statuses_are_distinct
    rejected = MiniLean::OfficialLeanVerifier::Result.new(status: :rejected, message: "rejected fixture")
    unavailable = MiniLean::OfficialLeanVerifier::Result.new(status: :unavailable, message: "lean missing fixture")
    verifier = Object.new
    verifier.define_singleton_method(:verify) { |term:, type:| term && type ? rejected : unavailable }
    repl = MiniLean::LearningRepl.new(output: @output, verifier: verifier)

    result = repl.process_line("#prove forall (x : Nat), Nat := by intro x; assumption")

    assert_equal :rejected, result.last.fetch(:verification_status)
    assert_match(/公式 Lean 検証: 拒否/, @output.string)

    verifier.define_singleton_method(:verify) { |term:, type:| term && type ? unavailable : rejected }
    @output.truncate(0)
    @output.rewind
    result = repl.process_line("#prove forall (x : Nat), Nat := by intro x; assumption")

    assert_equal :unavailable, result.last.fetch(:verification_status)
    assert_match(/公式 Lean 検証: 利用不可/, @output.string)
  end

  def test_bad_script_reports_error_and_repl_recovers_without_evaluating_ruby
    @repl = MiniLean::LearningRepl.new(output: @output, verifier: verifier_result(:accepted, "recovery fixture"))
    failed = @repl.process_line("#prove forall (x : Nat), Nat := by Kernel.check x")
    next_result = @repl.process_line("#prove forall (x : Nat), Nat := by intro x; assumption")

    assert_equal :error, failed.first
    assert_equal :prove, next_result.first
    assert_match(/unknown tactic|invalid|expected/i, failed.last)
    assert_match(/error:/, @output.string)
  end

  def test_trace_proof_shows_goal_transitions_candidate_checker_and_official_result
    result = @repl.process_line(
      "#trace_proof forall (A : Type) (x : A), A := by intro A; intro x; assumption"
    )

    assert_equal :trace_proof, result.first
    details = result.fetch(1)
    assert_equal :accepted, details.fetch(:local_status)
    assert_equal :accepted, details.fetch(:official_status)
    events = details.fetch(:events)
    assert_predicate events, :frozen?
    assert_equal ["intro A", "intro x", "assumption"], events.map { |event| event.fetch(:command) }
    assert_predicate events.first, :frozen?
    assert_predicate events.first.fetch(:before), :frozen?
    assert_nil events.last.fetch(:after)
    refute events.last.key?(:error)
    assert_match(/A : Type/, @output.string)
    assert_match(/x : A/, @output.string)
    assert_match(/候補項を設定/, @output.string)
    assert_match(/Ruby Checker: 受理/, @output.string)
    assert_match(/公式 Lean 検証: 受理/, @output.string)
    refute_match(/#<Object:/, @output.string)
  end

  def test_trace_proof_disambiguates_shadowed_names
    @repl = MiniLean::LearningRepl.new(output: @output, verifier: verifier_result(:accepted, "shadow fixture"))
    result = @repl.process_line(
      "#trace_proof forall (x : Nat) (x : Nat), Nat := by intro x; intro x; exact x"
    )

    assert_equal :trace_proof, result.first
    assert_equal :accepted, result.last.fetch(:local_status)
    assert_match(/x \(内側\) : Nat/, @output.string)
    assert_match(/x \(外側\) : Nat/, @output.string)
    refute_match(/#<Object:/, @output.string)
  end

  def test_trace_proof_failure_has_no_checker_or_official_claim_and_recovers
    @repl = MiniLean::LearningRepl.new(output: @output, verifier: verifier_result(:accepted, "recovery fixture"))
    failed = @repl.process_line("#trace_proof forall (x : Nat), Nat := by intro x; missing")
    next_result = @repl.process_line("#check 3")

    assert_equal :trace_proof, failed.first
    assert_equal :not_run, failed.last.fetch(:local_status)
    assert_equal :not_run, failed.last.fetch(:official_status)
    assert_equal "missing", failed.last.fetch(:events).last.fetch(:command)
    assert_match(/unknown tactic/, failed.last.fetch(:events).last.fetch(:error))
    assert_equal :check, next_result.first
    assert_match(/Ruby Checker: 未実行/, @output.string)
    assert_match(/公式 Lean 検証: 未実行/, @output.string)
  end

  def test_trace_proof_preserves_official_verifier_unavailable_status
    @repl = MiniLean::LearningRepl.new(output: @output, verifier: verifier_result(:unavailable, "Lean missing fixture"))
    result = @repl.process_line("#trace_proof forall (x : Nat), Nat := by intro x; assumption")

    assert_equal :accepted, result.last.fetch(:local_status)
    assert_equal :unavailable, result.last.fetch(:official_status)
    assert_match(/公式 Lean 検証: 利用不可/, @output.string)
  end

  private

  def verifier_result(status, message)
    result = MiniLean::OfficialLeanVerifier::Result.new(status: status, message: message)
    verifier = Object.new
    verifier.define_singleton_method(:verify) { |term:, type:| result }
    verifier
  end
end
