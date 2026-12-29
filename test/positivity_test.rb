# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class PositivityTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
    @tree = const("Arbor")
  end

  def alias_for(name, body)
    fn = @k.declare(name, pi(sort(1), sort(1)), lam(sort(1), body))
    app(fn, @tree)
  end

  def test_positive_and_erased
    children = alias_for("Child", pi(@n, var(1)))
    ignored = alias_for("Ignore", @n)
    ctors = { "leaf" => @tree, "node" => pi(children, @tree), "label" => pi(ignored, @tree) }
    @k.inductive({ "Arbor" => [sort(1), ctors] })
    step = lam(children, lam(pi(@n, @n), app(var(0), nat(5))))
    rec = app(const("Arbor.rec", 1), lam(@tree, @n), nat(0), step, lam(@n, var(0)))
    value = app(const("node"), lam(@n, app(const("label"), var(0))))
    assert @k.check(app(rec, value), @n)
    assert_equal nat(5), @k.whnf(app(rec, value))
  end

  def test_recursion_flags_use_declared_domains
    u = sort(1)
    @k.declare("outParam", pi(u, u), lam(u, var(0)))
    @k.declare("optParam", pi(u, pi(var(0), u)), lam(u, lam(var(0), var(1))))
    annotated = app(const("outParam"), pi(@n, @tree))
    optional = app(const("optParam"), @n, app(lam(u, nat(0)), @tree))
    [[annotated, 2], [optional, 1]].each do |domain, arity|
      family = { "Arbor" => [u, { "node" => pi(domain, @tree) }] }
      checked = @k.add_decl_core(:inductive, families: family)
      info = checked.find_constant("Arbor").details
      assert_equal [true, false], info.fetch_values(:recursive, :reflexive)
      branch = checked.find_constant("Arbor.rec").type[2][1]
      assert_equal arity, telescope(branch).first.size
    end
  end

  def test_unsafe_wrapper_has_no_induction_hypothesis
    wrapper = @k.declare("Wrapper", pi(sort(1), sort(1)))
    field = app(wrapper, @tree)
    family = { "Arbor" => [sort(1), { "node" => pi(field, @tree) }] }
    error = assert_raises(MiniLean::Error) { @k.inductive(family) }
    assert_equal "arg #1 of 'node' contains a non valid occurrence of the datatypes being declared", error.message
    @k.inductive(family, unsafe: true)
    recursor = @k.find_constant("Arbor.rec")
    assert_equal :unsafe, recursor.safety
    branch = recursor.type[2][1]
    assert_equal 1, telescope(branch).first.size
    assert_raises(MiniLean::Error) { @k.infer(@tree) }
  end

  def test_hidden_negative
    field = alias_for("Negative", pi(var(0), @n))
    error = assert_raises(MiniLean::Error) do
      @k.inductive({ "Arbor" => [sort(1), { "bad" => pi(field, @tree) }] })
    end
    assert_equal "arg #1 of 'bad' has a non positive occurrence of the datatypes being declared", error.message
    assert_raises(MiniLean::Error) { @k.infer(@tree) }
  end
end
