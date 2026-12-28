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

  def test_hidden_negative
    field = alias_for("Negative", pi(var(0), @n))
    error = assert_raises(MiniLean::Error) do
      @k.inductive({ "Arbor" => [sort(1), { "bad" => pi(field, @tree) }] })
    end
    assert_match(/negative occurrence/, error.message)
    assert_raises(MiniLean::Error) { @k.infer(@tree) }
  end
end
