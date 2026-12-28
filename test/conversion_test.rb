# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class ConversionTest < Minitest::Test
  include MiniLean::Terms

  def test_k_compares_indices_under_binders
    k = MiniLean::Prelude.new
    n = const("Nat")
    fn = pi(n, n)
    term = lambda_of(fn) do |f|
      expanded = lambda_of(n) { |x| app(f, x) }
      eq = app(const("Eq", 1), fn, f)
      motive = lambda_of(fn) { |g| lam(app(eq, g), n) }
      lambda_of(app(eq, expanded)) do |h|
        app(const("Eq.rec", 1, 1), fn, f, motive, nat(7), expanded, h)
      end
    end
    expected = lambda_of(fn) do |f|
      lam(app(const("Eq", 1), fn, f, f), nat(7))
    end
    assert k.check(term, k.infer(expected))
    assert k.equal_terms?(term, expected)
  end
end
