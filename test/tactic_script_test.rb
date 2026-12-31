# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/tactic_script"
require_relative "../lib/learning_repl"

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

  def test_observer_receives_immutable_per_invocation_goal_snapshots
    shadowed_goal = pi(sort(1), pi(sort(1), pi(var(0), var(1), name: "x"), name: "A"), name: "A")
    proof = MiniLean::Tactics::Proof.new(@checker, shadowed_goal, tactics: @registry)
    events = []
    MiniLean::Tactics::Script.new(@registry).run(proof, "intro A A x; exact x") do |event|
      events << event
    end

    assert_equal ["intro A", "intro A", "intro x", "exact x"], events.map { |event| event.fetch(:command) }
    assert_nil events.last.fetch(:after)
    assert_equal %i[after before command], events.first.keys.sort
    events.each do |event|
      assert event.frozen?
      assert event.fetch(:command).frozen?
      assert_goal_frozen(event.fetch(:before))
      assert_goal_frozen(event.fetch(:after)) if event.fetch(:after)
    end

    before_shadowing = events[1].fetch(:after).hypotheses.select { |hypothesis| hypothesis.name == "A" }
    after_shadowing = events[2].fetch(:before).hypotheses.select { |hypothesis| hypothesis.name == "A" }
    assert_equal 2, before_shadowing.length
    assert_equal 2, after_shadowing.length
    before_tokens = before_shadowing.map { |hypothesis| hypothesis.term.fetch(1) }
    after_tokens = after_shadowing.map { |hypothesis| hypothesis.term.fetch(1) }
    assert_equal before_tokens, after_tokens
    refute_same before_tokens.first, before_tokens.last
  end

  def test_observer_gets_an_error_event_before_script_error_is_raised
    proof = MiniLean::Tactics::Proof.new(@checker, @goal, tactics: @registry)
    events = []
    assert_raises(MiniLean::Tactics::Error) do
      MiniLean::Tactics::Script.new(@registry).run(proof, "intro A; assumption missing") do |event|
        events << event
      end
    end
    assert_equal "assumption missing", events.last.fetch(:command)
    assert_instance_of MiniLean::Tactics::Goal, events.last.fetch(:before)
    assert_nil events.last.fetch(:after)
    assert_match(/no hypothesis named/, events.last.fetch(:error))
    assert events.last.fetch(:error).frozen?
    assert events.last.frozen?
  end

  def test_named_exact_uses_definitional_equality_for_dependent_goal_types
    checker = MiniLean::Prelude.new
    parser = MiniLean::LeanSyntaxParser.new
    elaborator = MiniLean::Elaborator.new(checker)
    sources = [
      "forall (x : Nat), (fun (T : Type) => T) Nat",
      "forall (A : Type) (x : A), (fun (T : Type) => T) A",
      "forall (A : Type) (B : Type) (x : B), (fun (T : Type) => T) B"
    ]

    ["intro x", "intro A x", "intro A B x"].zip(sources).each do |intros, source|
      goal, = elaborator.elaborate(parser.parse(source))
      ["exact x", "assumption"].each do |ending|
        proof = MiniLean::Tactics::Proof.new(checker, goal, tactics: @registry)
        term = MiniLean::Tactics::Script.new(@registry).run(proof, "#{intros}; #{ending}")
        assert checker.check(term, goal)
      end
    end
  end

  private

  def assert_goal_frozen(goal)
    assert goal.frozen?
    assert goal.type.frozen?
    assert_tree_frozen(goal.type)
    assert goal.hypotheses.frozen?
    goal.hypotheses.each do |hypothesis|
      assert hypothesis.frozen?
      assert hypothesis.name.frozen?
      assert_tree_frozen(hypothesis.type)
      assert_tree_frozen(hypothesis.term)
    end
  end

  def assert_tree_frozen(value)
    case value
    when Array
      assert value.frozen?
      value.each { |item| assert_tree_frozen(item) }
    when Hash
      assert value.frozen?
      value.each { |key, item| assert_tree_frozen(key); assert_tree_frozen(item) }
    when String
      assert value.frozen?
    else
      assert value.frozen? unless value.nil? || value.equal?(true) || value.equal?(false) || value.is_a?(Numeric) || value.is_a?(Symbol)
    end
  end
end
