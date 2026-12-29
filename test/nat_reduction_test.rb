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

  def test_kernel_unfolds_checked_addition_and_restores_the_teaching_view
    info = @k.constant_info("Nat.add")
    assert_equal :definition, info.kind
    assert @k.check(info.value, info.type)
    assert_equal "lam", @k.kernel_whnf(app(const("Nat.add"), @x)).first
    term = add(@x, nat(2))
    assert_equal succ(add(@x, nat(1))), @k.whnf(term)
    head, args = spine(@k.kernel_whnf(term))
    assert_equal const("Nat.succ"), head
    assert_equal const("Nat.rec", 1), spine(args.first).first
    assert_equal succ(add(@x, nat(1))), @k.whnf(term)
    assert @k.kernel_is_def_eq?(term, succ(succ(@x)))
  end

  def test_without_a_checked_definition_no_offset_rule_is_available
    k = MiniLean::Checker.new(lean_nat: false)
    k.declare("Nat", sort(1))
    k.declare("Nat.add", pi(@n, pi(@n, @n)))
    k.declare("Nat.succ", pi(@n, @n))
    x = k.declare("x", @n)
    assert_equal add(x, nat(0)), k.whnf(add(x, nat(0)))
    refute k.equal_terms?(add(x, nat(1)), succ(x))
    refute k.kernel_is_def_eq?(add(x, nat(1)), succ(x))
  end

  # 公式テスト etaFirst.lean の tst2 と同じ証明を組み立てる。
  def test_eta_expansion_of_addition_with_an_unknown_right_operand
    fn = const("Nat.add")
    expanded = lam(@n, lam(@n, add(var(1), var(0))))
    assert @k.equal_terms?(expanded, fn)
    assert @k.equal_terms?(fn, expanded)
    assert_equal @k.kernel_whnf(add(@x, @y)), @k.whnf(add(@x, @y))

    type = pi(@n, pi(@n, @n))
    claim = app(const("Eq", 1), type, expanded, fn)
    proof = app(const("Eq.refl", 1), type, expanded)
    @k.theorem("etaAdd", claim, proof)
    assert_equal :theorem, @k.constant_info("etaAdd").kind
    assert @k.add_decl_core(:theorem, name: "etaChecked", type: claim, value: proof)
    refute @k.equal_terms?(lam(@n, lam(@n, add(var(0), var(1)))), fn)
  end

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
