# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class NatReductionTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
    @x = @k.declare("x", @n)
    @y = @k.declare("y", @n)
  end

  def add(a, b) = app(const("Nat.add"), a, b)
  def succ(a) = app(const("Nat.succ"), a)

  def test_only_right_argument_controls_reduction
    assert_equal @x, @k.whnf(add(@x, nat(0)))
    refute @k.equal_terms?(add(nat(0), @x), @x)
    assert_equal succ(add(@x, @y)), @k.whnf(add(@x, succ(@y)))
    refute @k.equal_terms?(add(@x, @y), add(@y, @x))
  end

  def test_large_offsets
    k = 10**40
    value = add(@x, nat(k))
    assert @k.equal_terms?(value, succ(add(@x, nat(k - 1))))
    assert @k.equal_terms?(add(add(@x, nat(1)), nat(k - 1)), value)
    refute @k.equal_terms?(value, add(@x, nat(k + 1)))
    refute @k.equal_terms?(value, add(@y, nat(k)))
  end

  def test_recursion_on_open_addition
    # 後者の分岐は再帰結果を使わず、直前の数を返す。
    step = lam(@n, lam(@n, var(1)))
    pred = app(const("Nat.rec", 1), lam(@n, @n), nat(0), step)
    term = app(pred, add(@x, nat(5)))
    assert @k.check(term, @n)
    assert @k.equal_terms?(term, add(@x, nat(4)))
  end
end
