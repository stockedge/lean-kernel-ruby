# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class BoundaryTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
  end

  def test_unsafe_mutual
    @k.unsafe_mutual({ "a" => [@n, const("b")], "b" => [@n, const("a")] })
    assert_raises(MiniLean::Error) { @k.declare("safe", @n, const("a")) }
    assert_raises(MiniLean::Error) { @k.unsafe_mutual({ "bad" => [@n, @n] }) }
    assert_raises(MiniLean::Error) { @k.infer(const("bad")) }
  end

  def test_partial_visibility
    @k.mutual({ "loop" => [@n, const("loop")] }, safety: :partial)
    @k.mutual({ "again" => [@n, const("loop")] }, safety: :partial)
    @k.mutual({ "raw" => [@n, const("again")] }, safety: :unsafe)
    assert_raises(MiniLean::Error) { @k.infer(const("loop")) }
    assert_raises(MiniLean::Error) { @k.mutual({ "bad" => [@n, const("raw")] }, safety: :partial) }
    assert_raises(MiniLean::Error) { @k.mutual({}, safety: :partial) }
    assert_raises(MiniLean::Error) { @k.mutual({ "bad" => [@n, nat(0)] }, safety: :safe) }
    assert_equal @n, @k.infer(@k.declare("bad", @n, nat(0)))
  end

  def test_string_from_characters
    char = const("Char")
    chars = app(const("List.nil", 0), char)
    "Aあ🍵".codepoints.reverse_each do |code|
      value = app(const("Char.ofNat"), nat(code))
      chars = app(const("List.cons", 0), char, value, chars)
    end
    term = app(const("String.ofList"), chars)
    assert @k.check(term, const("String"))
    assert_equal const("String.ofByteArray"), spine(@k.whnf(term)).first
    assert @k.equal_terms?(string("Aあ🍵"), term)
  end

  def test_arithmetic_boundaries
    { "mod" => 5, "div" => 0, "pow" => 1 }.each do |op, n|
      assert_equal nat(n), @k.whnf(app(const("Nat.#{op}"), nat(5), nat(0)))
    end
    assert_raises(MiniLean::Error) { @k.whnf(app(const("Nat.pow"), nat(2), nat(10**9))) }
  end

  def test_indexed_recursion
    v = const("V")
    at = ->(i) { app(v, i) }
    succ = ->(i) { app(const("Nat.succ"), i) }
    step = forall(@n) { |i| pi(at[i], at[succ[i]]) }
    @k.inductive({ "V" => [pi(@n, sort(1)), { "start" => at[nat(0)], "next" => step }] })
    motive = lambda_of(@n) { |i| lam(at[i], @n) }
    branch = lambda_of(@n) { |i| lam(at[i], lam(@n, succ[var(0)])) }
    rec = app(const("V.rec", 1), motive, nat(0), branch)
    two = app(const("next"), nat(1), app(const("next"), nat(0), const("start")))
    assert @k.check(app(rec, nat(2), two), @n)
    assert_equal nat(2), @k.whnf(app(rec, nat(2), two))
    assert_raises(MiniLean::Error) { @k.infer(app(rec, nat(1), two)) }
  end

  def test_nonuniform_recursion
    family = const("F")
    bad = forall(sort(1)) { |a| pi(app(family, @n), app(family, a)) }
    assert_raises(MiniLean::Error) do
      @k.inductive({ "F" => [pi(sort(1), sort(1)), { "f" => bad }] }, parameters: 1)
    end
  end
end
