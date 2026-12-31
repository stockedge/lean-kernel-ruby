# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/elaboration"

class ElaborationTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @checker = MiniLean::Checker.new
    @checker.declare("Nat", sort(1))
    @checker.declare("A", sort(0))
    @checker.declare("a", const("A"))
    identity_type = pi(sort(0), pi(var(0), var(1), name: "x"), name: "T", info: :implicit)
    identity_value = lam(sort(0), lam(var(0), var(0), name: "x"), name: "T", info: :implicit)
    @checker.declare("identity", identity_type, identity_value)
    @elaborator = MiniLean::Elaborator.new(@checker)
  end

  def test_resolves_names_and_inserts_an_implicit_argument
    term, type = @elaborator.elaborate([:app, [:name, "identity"], [:name, "a"]])
    assert_equal ["app", ["app", const("identity"), const("A")], const("a")], term
    assert_equal const("A"), type
  end

  def test_infers_implicit_argument_from_a_binder_argument
    term, type = @elaborator.elaborate(
      [:lam, "x", [:name, "A"], [:app, [:name, "identity"], [:name, "x"]]]
    )

    assert_equal lam(const("A"), app(app(const("identity"), const("A")), var(0)), name: "x"), term
    assert_equal pi(const("A"), const("A"), name: "x"), type
  end

  def test_unifies_alpha_renamed_dependent_binders_and_rebases_meta_scope
    meta = @elaborator.send(:fresh, context_size: 1)
    left = pi(sort(0), pi(var(0), meta, name: "inner"), name: "outer")
    right = pi(sort(0), pi(var(0), var(1), name: "x"), name: "A")

    @elaborator.send(:unify, left, right, [], [])
    instantiated = @elaborator.send(:instantiate, left)
    assert MiniLean::Terms.expr_eqv?(instantiated, right)
    assert_equal var(0), @elaborator.instance_variable_get(:@assignments).fetch(meta[1])
  end

  def test_meta_created_outside_a_binder_cannot_capture_its_variable
    meta = @elaborator.send(:fresh)
    left = pi(sort(0), meta, name: "x")
    right = pi(sort(0), var(0), name: "y")

    error = assert_raises(MiniLean::Elaborator::ElaborationError) do
      @elaborator.send(:unify, left, right, [], [])
    end
    assert_match(/local context/, error.message)
  end

  def test_unifier_compares_every_entry_in_a_universe_argument_list
    left = const("C", [:succ, :u], [:succ, :v])
    right = const("C", [:succ, :w], [:succ, :v])

    assert_raises(MiniLean::Elaborator::ElaborationError) do
      @elaborator.send(:unify, left, right, [], [])
    end
  end

  def test_named_lambda_uses_de_bruijn_variables_and_checks_in_kernel
    term, type = @elaborator.elaborate([:lam, "x", [:name, "A"], [:name, "x"]])
    assert_equal lam(const("A"), var(0), name: "x"), term
    assert_equal pi(const("A"), const("A"), name: "x"), type
  end

  def test_typed_and_inferred_let_expressions_check_in_kernel
    typed = @elaborator.elaborate([:let, "x", [:name, "A"], [:name, "a"], [:name, "x"]])
    inferred = @elaborator.elaborate([:let, "x", nil, [:name, "a"], [:name, "x"]])
    expected_term = ["let", const("A"), const("a"), var(0), "x"]
    assert_equal [expected_term, const("A")], typed
    assert_equal [expected_term, const("A")], inferred
    assert @checker.check(typed[0], typed[1])
    assert @checker.check(inferred[0], inferred[1])
  end

  def test_let_value_is_substituted_into_a_dependent_body_type
    term, type = @elaborator.elaborate(
      [:let, "T", [:sort, 0], [:name, "A"],
       [:lam, "x", [:name, "T"], [:name, "x"]]]
    )
    assert_equal ["let", sort(0), const("A"), lam(var(0), var(0), name: "x"), "T"], term
    assert_equal pi(const("A"), const("A"), name: "x"), type
    assert @checker.check(term, type)
  end

  def test_let_inside_lambda_keeps_outer_de_bruijn_scope
    term, type = @elaborator.elaborate(
      [:lam, "A", [:sort, 1],
       [:let, "T", [:sort, 1], [:name, "A"],
        [:lam, "x", [:name, "T"], [:name, "x"]]]]
    )
    assert_equal ["lam", sort(1),
                  ["let", sort(1), var(0), lam(var(0), var(0), name: "x"), "T"], "A", "default"], term
    assert_equal pi(sort(1), pi(var(0), var(1), name: "x"), name: "A"), type
    assert @checker.check(term, type)
  end

  def test_nested_let_shadowing_resolves_the_nearest_name
    @checker.declare("b", const("A"))
    term, type = @elaborator.elaborate(
      [:let, "x", [:name, "A"], [:name, "a"],
       [:let, "x", nil, [:name, "b"], [:name, "x"]]]
    )
    assert_equal ["let", const("A"), const("a"),
                  ["let", const("A"), const("b"), var(0), "x"], "x"], term
    assert_equal const("A"), type
    assert @checker.check(term, type)
  end

  def test_nested_let_uses_let_bound_type_when_checking_an_annotated_value
    term, type = @elaborator.elaborate(
      [:let, "A", nil, [:name, "Nat"],
       [:let, "x", [:name, "A"], [:nat, 3], [:name, "x"]]]
    )
    assert_equal ["let", sort(1), const("Nat"),
                  ["let", var(0), nat(3), var(0), "x"], "A"], term
    assert_equal const("Nat"), type
    assert @checker.check(term, type)
  end

  def test_let_bound_type_and_value_work_under_a_lambda
    term, type = @elaborator.elaborate(
      [:lam, "n", [:name, "Nat"],
       [:let, "A", nil, [:name, "Nat"],
        [:let, "x", [:name, "A"], [:name, "n"], [:name, "x"]]]]
    )
    assert_equal ["lam", const("Nat"),
                  ["let", sort(1), const("Nat"),
                   ["let", var(0), var(1), var(0), "x"], "A"], "n", "default"], term
    assert_equal pi(const("Nat"), const("Nat"), name: "n"), type
    assert @checker.check(term, type)
  end

  def test_let_rejects_a_value_that_does_not_match_its_annotation
    error = assert_raises(MiniLean::Elaborator::ElaborationError) do
      @elaborator.elaborate([:let, "x", [:name, "A"], [:sort, 0], [:name, "x"]])
    end
    assert_match(/type mismatch|expected|inferred/i, error.message)
  end

  def test_let_does_not_resolve_a_name_outside_its_body
    error = assert_raises(MiniLean::Elaborator::ElaborationError) do
      @elaborator.elaborate([:let, "x", nil, [:name, "a"], [:name, "missing"]])
    end
    assert_match(/unknown|not found/, error.message)
  end

  def test_let_value_cannot_reference_its_own_name
    error = assert_raises(MiniLean::Elaborator::ElaborationError) do
      @elaborator.elaborate([:let, "x", nil, [:name, "x"], [:name, "x"]])
    end
    assert_match(/unknown|not found/, error.message)
  end

  def test_out_of_scope_name_is_reported
    error = assert_raises(MiniLean::Elaborator::ElaborationError) do
      @elaborator.elaborate([:name, "missing"])
    end
    assert_match(/unknown|not found|unknown constant/i, error.message)
  end

  def test_mismatch_is_reported
    error = assert_raises(MiniLean::Elaborator::ElaborationError) do
      @elaborator.elaborate([:app, [:name, "identity"], [:name, "a"]], expected: sort(0))
    end
    assert_match(/mismatch|unify|function/i, error.message)
  end

  def test_unifier_rejects_occurs_and_out_of_scope_assignments
    assert_raises(MiniLean::Elaborator::ElaborationError) do
      @elaborator.send(:unify, ["mvar", 0], ["app", ["mvar", 0], const("A")], [], [])
    end
    assert_raises(MiniLean::Elaborator::ElaborationError) do
      @elaborator.send(:assign, 1, var(0), [], [])
    end
  end
end
