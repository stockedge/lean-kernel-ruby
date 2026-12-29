# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../tools/signature"

class SignatureTest < Minitest::Test
  include MiniLean::Terms

  def test_parameter_references_are_local_to_a_declaration
    first = ["param", "u", 0]
    second = ["param", "u", 1]
    type = ["sort", ["max", first, second]]
    sig = Signature.new("Pair", type, ["u"], ["const", "f", [first, second]])
    _, u, other = sig.type.last
    assert_equal u, other
    refute_same u, other
    assert_same u, sig.proof.last.first
    assert_same other, sig.proof.last.last
    refute_same u, Signature.new("Next", type, ["u"]).type.last[1]
    assert_equal sort(:level0), Signature.new("Legacy", ["sort", ["param", "u"]], ["u"]).type
    assert_raises(RuntimeError) { Signature.new("Bad", type, %w[u v], ["sort", ["param", "v", 0]]) }
    assert_raises(RuntimeError) { Signature.new("Bad", ["sort", ["param", "u", -1]], ["u"]) }
  end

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

  def test_quotient_relation_is_explicit_only_for_type_and_constructor
    k = MiniLean::Prelude.new
    %w[Quot Quot.mk Quot.lift Quot.ind Quot.sound].each do |name|
      info = k.constant_info(name)
      assert_equal ["α", "implicit"], info.type.drop(3)
      visibility = %w[Quot Quot.mk].include?(name) ? "default" : "implicit"
      assert_equal ["r", visibility], info.type[2].drop(3)
    end
    type = MiniLean::Levels.replace(k.constant_info("Quot").type, { u: ["param", "u"] })
    type[2][4] = "implicit"
    changed = Signature.new("Quot", type, ["u"])
    assert changed.compare(k)
    assert_raises(RuntimeError) { changed.compare(k, exact_binders: true) }
  end

  def test_recursor_annotations_are_checked_in_module_replay
    k = MiniLean::Prelude.new
    info = k.constant_info("Nat.rec")
    mapping = { u: ["param", "u"] }
    type = MiniLean::Levels.replace(info.type, mapping)
    signature = Signature.new(info.name, type, ["u"])
    rows = info.details.fetch(:rules).map do |rule|
      [rule[:constructor], rule[:fields], MiniLean::Levels.replace(rule[:rhs], mapping)]
    end
    assert_equal ["motive", "implicit"], type.drop(3)
    assert_equal ["motive", "default"], rows.first.last.drop(3)
    signature.compare_rules(k, rows, exact_binders: true)
    rows.first.last[3] = "wrong"
    assert_raises(RuntimeError) { signature.compare_rules(k, rows, exact_binders: true) }
    rows.first.last[3] = "motive"
    type[4] = "default"
    changed = Signature.new(info.name, type, ["u"])
    assert_raises(RuntimeError) { changed.compare_rules(k, rows, exact_binders: true) }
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
