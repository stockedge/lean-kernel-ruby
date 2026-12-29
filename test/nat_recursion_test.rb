# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class NatRecursionTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
    @a = var(1)
    @b = var(0)
    @succ = app(const("Nat.succ"), @b)
  end

  # 二つの変数を区別し、再帰項で引数の順番を入れ替えた場合も検出する。
  def compare(left, right)
    lhs = lam(@n, lam(@n, left))
    rhs = lam(@n, lam(@n, right))
    @k.check(lhs, @k.infer(rhs))
    @k.kernel_is_def_eq?(lhs, rhs)
  end

  def test_arithmetic_recurses_on_the_right
    { "Nat.mul" => nat(0), "Nat.pow" => nat(1), "Nat.sub" => @a }.each do |name, base|
      assert compare(app(const(name), @a, nat(0)), base)
    end
    mul, pow, sub = %w[Nat.mul Nat.pow Nat.sub].map { |name| app(const(name), @a) }
    assert compare(app(mul, @succ), app(const("Nat.add"), app(mul, @b), @a))
    assert compare(app(pow, @succ), app(const("Nat.mul"), app(pow, @b), @a))
    assert compare(app(sub, @succ), app(const("Nat.pred"), app(sub, @b)))
    refute compare(app(const("Nat.mul"), nat(0), @a), nat(0))
    refute compare(app(sub, @a), nat(0))
  end

  def test_comparisons_peel_successors_in_pairs
    %w[Nat.beq Nat.ble].each do |name|
      op = const(name)
      assert compare(app(op, app(const("Nat.succ"), @a), @succ), app(op, @a, @b))
      assert compare(app(op, @succ, nat(0)), const("Bool.false"))
      refute compare(app(op, @b, @b), const("Bool.true"))
    end
    assert compare(app(const("Nat.ble"), nat(0), @b), const("Bool.true"))
    refute compare(app(const("Nat.beq"), nat(0), @b), const("Bool.true"))
  end
end
