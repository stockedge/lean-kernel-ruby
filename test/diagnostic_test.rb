# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class DiagnosticTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
  end

  def test_failure_preserves_the_innermost_scope
    local = nil
    error = assert_raises(MiniLean::Error) do
      @k.assuming(@n, nat(2)) do |x|
        local = x
        @k.infer(lam(@n, lam(sort(1), app(const("Nat.succ"), var(0)))))
      end
    end
    assert_equal :appTypeMismatch, error.kind
    assert_equal [sort(1), @n], error.context
    assert_equal [@n, nat(2)], error.locals.fetch(local)
    assert_raises(MiniLean::Error) { @k.infer(local) }
  end

  def test_polymorphic_theorem_is_atomic_and_opaque
    type = pi(sort(:u), pi(var(0), app(const("Eq", :u), var(1), var(0), var(0))))
    proof = lam(sort(:u), lam(var(0), app(const("Eq.refl", :u), var(1), var(0))))
    error = assert_raises(MiniLean::Error) do
      @k.theorem("refl", type, proof, levels: [:u], alternatives: [nat(0)])
    end
    assert_equal :declTypeMismatch, error.kind
    assert_raises(MiniLean::Error) { @k.infer(const("refl", 1)) }

    @k.theorem("refl", type, proof, levels: [:u])
    [0, 1, 2].each do |level|
      expected = pi(sort(level), pi(var(0), app(const("Eq", level), var(1), var(0), var(0))))
      assert_equal expected, @k.infer(const("refl", level))
      assert_equal const("refl", level), @k.whnf(const("refl", level))
    end
  end

  def test_nat_recursor_requires_a_result_universe
    assert_raises(MiniLean::Error) { @k.infer(const("Nat.rec")) }
    assert_equal [:u], @k.level_params("Nat.rec")
  end

  def test_missing_proof_is_not_an_axiom
    p = app(const("Eq", 1), @n, nat(0), nat(1))
    assert_raises(MiniLean::Error) { @k.theorem("falseClaim", p, nil) }
    error = assert_raises(MiniLean::Error) { @k.infer(const("falseClaim")) }
    assert_equal :unknownConstant, error.kind
  end

  def test_nested_argument_keeps_its_own_diagnostic
    bad = app(const("Nat.succ"), @n)
    error = assert_raises(MiniLean::Error) { @k.declare("bad", @n, bind(@n, bad, nat(0))) }
    assert_equal :appTypeMismatch, error.kind
    assert_equal @n, error.details[:expected]
    assert_equal sort(1), error.details[:actual]
    assert_equal @n, error.details[:term]
  end

  def test_priority
    term = app(["fvar", :x], ["mvar", :y])
    error = assert_raises(MiniLean::Error) { @k.declare("bad", @n, term) }
    assert_equal :declHasMVars, error.kind
    assert_equal "bad", error.details[:name]
    duplicate = assert_raises(MiniLean::Error) { @k.theorem("Nat", term, nil) }
    assert_equal :alreadyDeclared, duplicate.kind
  end

  def test_resource_error_classification
    error = assert_raises(MiniLean::Interrupted) do
      @k.with_limits(cancelled: -> { true }) { @k.infer(@n) }
    end
    assert_equal :interrupted, error.kind
  end
end
