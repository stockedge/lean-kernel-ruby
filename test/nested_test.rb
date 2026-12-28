# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class NestedTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
  end

  def test_nested_list
    list = const("Chain")
    empty = forall(sort(1)) { |a| app(list, a) }
    cons = forall(sort(1)) { |a| pi(a, pi(app(list, a), app(list, a))) }
    @k.inductive({ "Chain" => [pi(sort(1), sort(1)), { "nil" => empty, "cons" => cons }] },
                 parameters: 1)
    tree = const("Tree")
    trees = app(list, tree)
    @k.nested_inductive("Tree", sort(1), { "leaf" => tree, "node" => pi(trees, tree) },
                        container: trees)
    children = app(const("nil"), tree)
    2.times { children = app(const("cons"), tree, const("leaf"), children) }
    node = app(const("node"), children)
    sum = lam(tree, lam(trees, lam(@n, lam(@n, app(const("Nat.add"), var(1), var(0))))))
    leaves = app(const("Tree.rec", 1), lam(tree, @n), lam(trees, @n),
                 nat(1), lam(trees, lam(@n, var(0))), nat(0), sum)
    assert @k.check(app(leaves, node), @n)
    assert_equal nat(2), @k.whnf(app(leaves, node))
  end

  def test_parameterized_nested_type
    tree = const("Rose", :u)
    list = const("List", :u)
    type = sort([:succ, :u])
    tip = forall(type) { |a| pi(a, app(tree, a)) }
    node = forall(type) { |a| pi(app(list, app(tree, a)), app(tree, a)) }
    @k.nested_inductive("Rose", pi(type, type), { "tip" => tip, "node" => node },
                        parameters: 1, levels: [:u])
    t = app(const("Rose", 0), @n)
    ts = app(const("List", 0), t)
    one = app(const("tip", 0), @n, nat(8))
    xs = app(const("List.cons", 0), t, one, app(const("List.nil", 0), t))
    value = app(const("node", 0), @n, xs)
    sum = lam(t, lam(ts, lam(@n, lam(@n, app(const("Nat.add"), var(1), var(0))))))
    rec = app(const("Rose.rec", 1, 0), @n, lam(t, @n), lam(ts, @n),
              lam(@n, var(0)), lam(ts, lam(@n, var(0))), nat(0), sum)
    assert @k.check(app(rec, value), @n)
    assert_equal nat(8), @k.whnf(app(rec, value))
  end

  def test_double_nesting
    tree = const("Rose")
    list = const("List", 0)
    row = app(list, tree)
    grid = app(list, row)
    @k.nested_inductive("Rose", sort(1), { "tip" => tree, "rows" => pi(grid, tree) })
    singleton = lambda do |type, x|
      app(const("List.cons", 0), type, x, app(const("List.nil", 0), type))
    end
    value = app(const("rows"), singleton[row, singleton[tree, const("tip")]])
    sum = lambda do |a, xs|
      lam(a, lam(xs, lam(@n, lam(@n, app(const("Nat.add"), var(1), var(0))))))
    end
    rec = app(const("Rose.rec", 1), lam(tree, @n), lam(grid, @n), lam(row, @n),
              nat(1), lam(grid, lam(@n, var(0))), nat(0), sum[row, grid], nat(0), sum[tree, row])
    assert @k.check(app(rec, value), @n)
    assert_equal nat(1), @k.whnf(app(rec, value))
  end

  def test_equality_elimination
    eq = app(const("Eq", 1), @n, nat(3))
    motive = lambda_of(@n) { |x| lam(app(eq, x), @n) }
    rec = app(const("Eq.rec", 1, 1), @n, nat(3), motive, nat(8), nat(3))
    h = @k.declare("h", app(eq, nat(3)))
    assert @k.check(app(rec, h), @n)
    assert_equal nat(8), @k.whnf(app(rec, h))
    assert_raises(MiniLean::Error) { @k.infer(app(rec, nat(3))) }
  end

  def test_empty_inductive
    empty = const("Empty")
    @k.inductive({ "Empty" => [sort(0), {}] })
    absurd = app(const("Empty.rec", 1), lam(empty, @n))
    assert @k.check(absurd, pi(empty, @n))
  end
end
