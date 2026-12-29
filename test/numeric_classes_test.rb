# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class NumericClassesTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
  end

  def test_numeral_requires_an_instance_for_the_same_index
    read = app(const("OfNat.ofNat", 0), @n, nat(7))
    valid = app(read, app(const("instOfNatNat"), nat(7)))
    assert_equal @n, @k.kernel_check(valid)
    assert_equal nat(7), @k.kernel_whnf(valid)
    invalid = app(read, app(const("instOfNatNat"), nat(8)))
    assert_raises(MiniLean::Error) { @k.kernel_check(invalid) }
  end

  def test_a_numeral_can_denote_a_value_of_another_type
    bool = const("Bool")
    instance = app(const("OfNat.mk", 0), bool, nat(7), const("Bool.true"))
    term = app(const("OfNat.ofNat", 0), bool, nat(7), instance)
    assert_equal bool, @k.kernel_check(term)
    assert_equal const("Bool.true"), @k.kernel_whnf(term)
  end

  def test_addition_uses_the_supplied_operation
    read = app(const("HAdd.hAdd", 0, 0, 0), @n, @n, @n)
    multiply = app(const("Add.mk", 0), @n, const("Nat.mul"))
    [[const("instAddNat"), 7], [multiply, 12]].each do |instance, result|
      dictionary = app(const("instHAdd", 0), @n, instance)
      term = app(read, dictionary, nat(3), nat(4))
      assert_equal @n, @k.kernel_check(term)
      assert_equal nat(result), @k.kernel_whnf(term)
    end
  end

  def test_power_crosses_two_dictionary_conversions
    power = app(const("instPowNat", 0), @n, const("instNatPowNat"))
    dictionary = app(const("instHPow", 0, 0), @n, @n, power)
    term = app(const("HPow.hPow", 0, 0, 0), @n, @n, @n, dictionary, nat(3), nat(4))
    assert_equal @n, @k.kernel_check(term)
    assert_equal nat(81), @k.kernel_whnf(term)
  end
end
