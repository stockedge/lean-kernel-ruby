# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../tools/signature"

class SignatureTest < Minitest::Test
  include MiniLean::Terms

  def test_level_order_matters
    k = MiniLean::Prelude.new
    k.polymorphic("F", %i[u v], pi(sort(:u), sort(:v)))
    type = pi(sort(["param", "a"]), sort(["param", "b"]))
    assert Signature.new("F", type, %w[a b]).compare(k)
    assert_raises(MiniLean::Error) { Signature.new("F", type, %w[b a]).compare(k) }
  end

  def test_level_operators
    level = ["imax", ["succ", ["param", "u"]], ["max", 0, ["param", "v"]]]
    signature = Signature.new("S", sort(level), %w[u v])
    assert_equal sort([:imax, [:succ, :level0], [:max, 0, :level1]]), signature.type
    assert_raises(KeyError) { Signature.new("S", sort(level), %w[u]) }
  end
end
