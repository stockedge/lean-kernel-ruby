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
