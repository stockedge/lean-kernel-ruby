# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class MutualParentTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @expr = const("ExprTree")
    @block = const("BlockTree")
    @list = app(const("List", 0), @expr)
    @group = {
      "ExprTree" => [sort(1), { "atom" => @expr, "wrap" => pi(@block, @expr) }],
      "BlockTree" => [sort(1), { "seq" => pi(@list, @block) }]
    }
  end

  def test_auxiliary_belongs_to_first_parent
    @k.inductive(@group)
    assert_raises(MiniLean::Error) { @k.infer(const("BlockTree.rec_1", 1)) }
    n = const("Nat")
    pass = ->(t) { lam(t, lam(n, var(0))) }
    add = lam(n, lam(n, app(const("Nat.add"), var(1), var(0))))
    args = [lam(@expr, n), lam(@block, n), lam(@list, n), nat(1), pass[@block], pass[@list],
            nat(0), lam(@expr, lam(@list, add))]
    xs = app(const("List.nil", 0), @expr)
    2.times { xs = app(const("List.cons", 0), @expr, const("atom"), xs) }
    block = app(const("seq"), xs)
    expr = app(const("wrap"), block)
    { "ExprTree.rec" => expr, "BlockTree.rec" => block, "ExprTree.rec_1" => xs }.each do |name, x|
      term = app(const(name, 1), *args, x)
      assert @k.check(term, n)
      assert_equal nat(2), @k.whnf(term)
    end
  end

  def test_negative_second_parent_restores_whole_group
    invalid = @group.merge("BlockTree" => [sort(1), { "seq" => pi(pi(@list, @expr), @block) }])
    assert_raises(MiniLean::Error) { @k.inductive(invalid) }
    %w[ExprTree BlockTree atom wrap seq].each do |name|
      assert_raises(MiniLean::Error) { @k.infer(const(name)) }
    end
    @k.inductive(@group)
    assert @k.check(const("atom"), @expr)
  end
end
