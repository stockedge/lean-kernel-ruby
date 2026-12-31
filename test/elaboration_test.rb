# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/elaboration"

class ElaborationTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @checker = MiniLean::Checker.new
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
