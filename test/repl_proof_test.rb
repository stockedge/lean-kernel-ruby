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

  private

  def verifier_result(status, message)
    result = MiniLean::OfficialLeanVerifier::Result.new(status: status, message: message)
    verifier = Object.new
    verifier.define_singleton_method(:verify) { |term:, type:| result }
    verifier
  end
end
