# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class LetTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
  end

  def test_dependent_result_preserves_alias
    identity = bind(sort(1), @n, lam(var(0), var(0)))
    type = bind(sort(1), @n, pi(var(0), var(1)))
    assert_equal type, @k.infer(identity)
    assert @k.check(identity, pi(@n, @n))
    assert_equal nat(7), @k.whnf(app(identity, nat(7)))
  end

  def test_unused_definition_does_not_capture_outer_variable
    term = lam(sort(1), bind(@n, nat(0), lam(var(1), var(0))))
    assert_equal pi(sort(1), pi(var(0), var(1))), @k.infer(term)
  end

  def test_beta_dependencies
    constant = lam(@n, @n)
    term = bind(@n, nat(0), bind(app(constant, var(0)), nat(0), var(0)))
    assert_equal @n, @k.infer(term)
    id = lam(sort(1), var(0))
    term = bind(sort(1), @n, bind(app(id, var(0)), nat(0), var(0)))
    assert_equal bind(sort(1), @n, var(0)), @k.infer(term)
  end

  def test_invalid_unused_values_are_still_checked
    [@n, var(0), const("unknown"), ["mvar", 0]].each do |value|
      assert_raises(MiniLean::Error) { @k.infer(bind(@n, value, nat(1))) }
    end
    assert_raises(MiniLean::Error) { @k.infer(bind(@n, nat(0), var(1))) }
  end
end
