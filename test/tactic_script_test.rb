# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/tactic_script"

class TacticScriptTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @checker = MiniLean::Checker.new
    @goal = pi(sort(1), pi(var(0), pi(var(1), var(2), name: "y"), name: "x"), name: "A")
    @registry = MiniLean::Tactics::Registry.default
  end

  def test_intro_accepts_multiple_binders_and_assumption_selects_exact_name
    proof = MiniLean::Tactics::Proof.new(@checker, @goal, tactics: @registry)
    term = MiniLean::Tactics::Script.new(@registry).run(proof, "intro A x y; assumption x")

    assert_equal lam(sort(1), lam(var(0), lam(var(1), var(1), name: "y"), name: "x"), name: "A"), term
    assert @checker.check(term, @goal)
  end

  def test_requested_sequential_intro_script_proves_identity
    identity_goal = pi(sort(1), pi(var(0), var(1), name: "x"), name: "A")
    proof = MiniLean::Tactics::Proof.new(@checker, identity_goal, tactics: @registry)
    term = MiniLean::Tactics::Script.new(@registry).run(proof, "intro A; intro x; assumption")

    assert_equal lam(sort(1), lam(var(0), var(0), name: "x"), name: "A"), term
    assert @checker.check(term, identity_goal)
  end

  def test_assumption_without_name_still_matches_the_goal_type
    proof = MiniLean::Tactics::Proof.new(@checker, @goal, tactics: @registry)
    term = MiniLean::Tactics::Script.new(@registry).run(proof, "intro A x y; assumption")
    assert @checker.check(term, @goal)
  end

  def test_exact_selects_a_local_hypothesis_by_lean_style_command
    proof = MiniLean::Tactics::Proof.new(@checker, @goal, tactics: @registry)
    term = MiniLean::Tactics::Script.new(@registry).run(proof, "intro A x y; exact x")
    assert_equal lam(sort(1), lam(var(0), lam(var(1), var(1), name: "y"), name: "x"), name: "A"), term
    assert @checker.check(term, @goal)
  end

  def test_explicitly_registered_tactic_receives_arguments_and_is_checked
    @registry.register(:use_hypothesis) do |proof, name|
      proof.solve!(proof.goal.hypothesis(name))
    end
    proof = MiniLean::Tactics::Proof.new(@checker, @goal, tactics: @registry)
    term = MiniLean::Tactics::Script.new(@registry).run(proof, "intro A x y; use_hypothesis x")
    assert @checker.check(term, @goal)
  end

  def test_unknown_malformed_and_unsolved_scripts_fail_closed
    script = MiniLean::Tactics::Script.new(@registry)
    ["", "intro A;", "intro A;;assumption", "intro A; unknown", "intro A; assumption x y",
     "intro A; exact", "intro A; exact x y", "intro A; eval x", "intro A, x",
     "intro A; user arbitrary_string"].each do |source|
      proof = MiniLean::Tactics::Proof.new(@checker, @goal, tactics: @registry)
      assert_raises(MiniLean::Tactics::Error, source) { script.run(proof, source) }
    end

    proof = MiniLean::Tactics::Proof.new(@checker, @goal, tactics: @registry)
    error = assert_raises(MiniLean::Tactics::Error) { script.run(proof, "intro A; assumption missing") }
    assert_match(/no hypothesis named/, error.message)
  end

  def test_registered_tactic_argument_errors_become_recoverable_tactic_errors
    @registry.register(:needs_two, &->(_proof, _first, _second) {})
    proof = MiniLean::Tactics::Proof.new(@checker, @goal, tactics: @registry)
    error = assert_raises(MiniLean::Tactics::Error) do
      MiniLean::Tactics::Script.new(@registry).run(proof, "intro A; needs_two only_one")
    end
    assert_match(/argument error/, error.message)
  end

  def test_bad_registered_tactic_is_rejected_by_kernel_checker
    @registry.register(:bad_term) { |proof| proof.solve!(sort(0)) }
    proof = MiniLean::Tactics::Proof.new(@checker, pi(sort(0), sort(0)), tactics: @registry)
    error = assert_raises(MiniLean::Error) do
      MiniLean::Tactics::Script.new(@registry).run(proof, "intro x; bad_term")
    end
    assert_equal :exprTypeMismatch, error.kind
  end
end
