# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../tools/signature"

class SignatureTest < Minitest::Test
  include MiniLean::Terms

  def test_annotations_are_removed_only_on_the_outer_spine
    n = const("Nat")
    type = app(const("optParam", 1), n, nat(0))
    type = app(const("autoParam", 1), type, const("syntax"))
    type = app(const("semiOutParam", 1), app(const("outParam", 1), type))
    assert_equal n, consume_type_annotations(type)
    assert_equal pi(n, type), consume_type_annotations(pi(n, type))
    partial = app(const("optParam", 1), n)
    assert_equal partial, consume_type_annotations(partial)
  end

  def test_rule_comparison_detects_an_incorrect_body_or_header
    k = MiniLean::Prelude.new
    info = k.constant_info("Nat.rec")
    signature = Signature.new(info.name, info.type, ["u"])
    rows = info.details.fetch(:rules).map do |rule|
      [rule[:constructor], rule[:fields], MiniLean::Levels.replace(rule[:rhs], { u: ["param", "u"] })]
    end
    signature.compare_rules(k, rows)
    assert_raises(RuntimeError) { signature.compare_rules(k, rows.reverse) }
    assert_raises(RuntimeError) { signature.compare_rules(k, rows.take(1)) }
    rows.last[2] = nat(0)
    error = assert_raises(RuntimeError) { signature.compare_rules(k, rows) }
    assert_match(/rule body mismatch/, error.message)
  end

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
