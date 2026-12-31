# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/tactics"

class TacticsTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @checker = MiniLean::Checker.new
    @goal = pi(sort(1), pi(var(0), var(1), name: "x"), name: "A")
  end

  def test_intro_and_assumption_build_and_recheck_identity
    result = MiniLean::Tactics::Proof.new(@checker, @goal).run do
      intro("A")
      intro("x")
      assumption
    end

    expected = lam(sort(1), lam(var(0), var(0), name: "x"), name: "A")
    assert_equal expected, result
    assert @checker.check(result, @goal)
  end

  def test_user_tactic_and_registered_extension_are_rechecked
    registry = MiniLean::Tactics::Registry.default
    registry.register(:named_hypothesis) do |proof, name|
      proof.solve!(proof.goal.hypothesis(name))
    end
    result = MiniLean::Tactics::Proof.new(@checker, @goal, tactics: registry).run do
      intro("A")
      intro("x")
      apply(:named_hypothesis, "x")
    end
    assert @checker.check(result, @goal)

    user_result = MiniLean::Tactics::Proof.new(@checker, @goal).run do
      intro("A")
      intro("x")
      user { |open_goal| open_goal.hypothesis("x") }
    end
    assert_equal result, user_result
  end

  def test_bad_user_tactic_is_rejected_by_checker
    error = assert_raises(MiniLean::Error) do
      MiniLean::Tactics::Proof.new(@checker, @goal).run do
        intro("A")
        intro("x")
        user { |_open_goal| sort(0) }
      end
    end
    assert_equal :exprTypeMismatch, error.kind
  end

  def test_unsolved_and_malformed_tactic_scripts_fail_clearly
    proof = MiniLean::Tactics::Proof.new(@checker, @goal)
    error = assert_raises(MiniLean::Tactics::Error) { proof.run { intro("A") } }
    assert_equal "proof script left a goal unsolved", error.message
    assert_raises(MiniLean::Tactics::Error) do
      MiniLean::Tactics::Proof.new(@checker, const("Nat")).run { intro }
    end
    assert_raises(MiniLean::Tactics::Error) do
      MiniLean::Tactics::Proof.new(@checker, sort(0)).run { user { |_goal| nil } }
    end
  end

  def test_optional_verification_returns_explicit_official_status
    proof = identity_proof
    unavailable = proof.verify(
      verifier: MiniLean::OfficialLeanVerifier.new(lean_command: "codex-no-such-lean-executable")
    )
    assert_equal :unavailable, unavailable.status
    assert_match(/not found/, unavailable.message)

    rejected_verifier = Object.new
    rejected_verifier.define_singleton_method(:verify) do |term:, type:|
      MiniLean::OfficialLeanVerifier::Result.new(status: :rejected, message: "fixture rejection")
    end
    rejected = proof.verify(verifier: rejected_verifier)
    assert_equal :rejected, rejected.status
    assert_equal "fixture rejection", rejected.message
  end

  def test_bad_or_mutated_candidate_cannot_bypass_local_check
    bad = MiniLean::Tactics::Proof.new(@checker, @goal)
    assert_raises(MiniLean::Error) do
      bad.run do
        intro("A")
        intro("x")
        user { |_open_goal| sort(0) }
      end
    end
    verifier_called = false
    verifier = Object.new
    verifier.define_singleton_method(:verify) do |term:, type:|
      verifier_called = true
      MiniLean::OfficialLeanVerifier::Result.new(status: :accepted, message: "should not run")
    end
    assert_raises(MiniLean::Tactics::Error) { bad.verify(verifier: verifier) }
    refute verifier_called

    completed = identity_proof
    completed.term[2][2] = sort(0)
    assert_raises(MiniLean::Error) { completed.verify(verifier: verifier) }
    refute verifier_called
  end

  def test_official_lean_accepts_the_tactic_generated_identity
    result = identity_proof.verify
    skip "Lean 4.37.1 unavailable: #{result.message}" if result.status == :unavailable
    assert_equal :accepted, result.status
    assert_match(/accepted/, result.message)
  end

  private

  def identity_proof
    MiniLean::Tactics::Proof.new(@checker, @goal).tap do |proof|
      proof.run do
        intro("A")
        intro("x")
        assumption
      end
    end
  end
end
