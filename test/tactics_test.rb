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
end
