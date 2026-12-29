# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class IndexedContainerTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
    @tree = const("Forest")
    row = const("Row")
    empty = forall(sort(1)) { |a| app(row, a, nat(0)) }
    cons = forall(sort(1)) do |a|
      forall(@n) do |i|
        tail = app(row, a, i)
        pi(a, pi(tail, app(row, a, app(const("Nat.succ"), i))))
      end
    end
    ctors = { "Row.nil" => empty, "Row.cons" => cons }
    @k.inductive({ "Row" => [pi(sort(1), pi(@n, sort(1))), ctors] }, parameters: 1)
    @rows = app(row, @tree)
    node = forall(@n) { |i| pi(app(@rows, i), @tree) }
    @k.nested_inductive("Forest", sort(1), { "leaf" => @tree, "node" => node })
    @empty = app(const("Row.nil"), @tree)
  end

  def test_index_mismatch
    assert @k.check(app(const("node"), nat(0), @empty), @tree)
    assert_raises(MiniLean::Error) { @k.infer(app(const("node"), nat(1), @empty)) }
    assert_raises(MiniLean::Error) { @k.infer(app(const("Row.cons"), @tree, nat(1), const("leaf"), @empty)) }
  end

  def test_auxiliary_recursion
    motive = lambda_of(@n) { |i| lam(app(@rows, i), @n) }
    node = lambda_of(@n) { |i| lam(app(@rows, i), lam(@n, var(0))) }
    step = lambda_of(@n) do |i|
      sum = lam(@n, lam(@n, app(const("Nat.add"), var(1), var(0))))
      lam(@tree, lam(app(@rows, i), sum))
    end
    rec = app(const("Forest.rec_1", 1), lam(@tree, @n), motive, nat(1), node, nat(0), step)
    row = @empty
    3.times do |i|
      call = app(rec, nat(i), row)
      assert @k.check(call, @n)
      assert_equal nat(i), @k.whnf(call)
      row = app(const("Row.cons"), @tree, nat(i), const("leaf"), row)
    end
    assert_raises(MiniLean::Error) { @k.infer(app(rec, nat(0), row)) }
  end
end
