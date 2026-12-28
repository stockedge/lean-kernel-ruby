# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/checker"

class SpineReductionTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @kernel = MiniLean::Checker.new(lean_nat: true)
    @nat = const("Nat")
    @kernel.polymorphic("Nat", [], sort(1))
    @kernel.polymorphic("Nat.succ", [], pi(@nat, @nat))
    @binary = pi(@nat, pi(@nat, @nat))
    @kernel.polymorphic("Nat.add", [], @binary)
  end

  def test_large_offset_on_an_open_term
    amount = 2**32 + 32
    @kernel.assuming(@nat) do |x|
      sum = app(const("Nat.add"), x, nat(amount))
      expected = app(const("Nat.succ"), app(const("Nat.add"), x, nat(amount - 1)))
      @kernel.with_limits(max_heartbeats: 100) do
        assert_equal expected, @kernel.whnf(sum)
        assert @kernel.check(sum, @nat)
      end
    end
  end

  def test_function_projection_keeps_both_arguments
    record = const("Operation")
    @kernel.inductive({ "Operation" => [sort(1), { "Operation.mk" => pi(@binary, record) }] })
    value = app(const("Operation.mk"), const("Nat.add"))
    call = app(proj("Operation", 0, value), nat(2**32), nat(32))
    assert_equal @nat, @kernel.infer(call)
    assert_equal nat(2**32 + 32), @kernel.whnf(call)
  end

  def test_public_inference_still_rejects_an_invalid_argument
    invalid = app(const("Nat.add"), nat(1), sort(0))
    error = assert_raises(MiniLean::Error) { @kernel.check(invalid, @nat) }
    assert_equal :appTypeMismatch, error.kind
  end

  def test_reduction_cache_separates_local_definitions
    cache = MiniLean::ComparisonCache.new
    call = app(const("Nat.succ"), var(0))
    one = MiniLean::Context::LocalDefinition.new(@nat, nat(1))
    two = MiniLean::Context::LocalDefinition.new(@nat, nat(2))
    assert_equal nat(2), cache.reduced_head(call, [one]) { nat(2) }
    assert_equal nat(2), cache.reduced_head(call, [one]) { flunk }
    assert_equal nat(3), cache.reduced_head(call, [two]) { nat(3) }
  end
end
