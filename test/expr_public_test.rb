# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/expr_public_probe"

class ExprPublicTest < Minitest::Test
  def test_public_expression_helpers_match_lean_4_37_1
    assert ExprPublicProbe.compare!
  end

  def test_annotation_consumption_only_strips_an_outer_annotation
    nat = ["const", "Nat", []]
    out = ["app", ["const", "outParam", []], nat]
    nested = ["app", ["const", "List", []], out]
    assert_equal nat, MiniLean::ExprPublic.consume_type_annotations(out)
    assert_same nested, MiniLean::ExprPublic.consume_type_annotations(nested)
  end

  def test_loose_bound_variable_range_accounts_for_binder_depth
    nested = ["pi", ["const", "Nat", []], ["app", ["const", "f", []], ["var", 1]]]
    assert_equal 1, MiniLean::ExprPublic.loose_bvar_range(nested)
    assert MiniLean::ExprPublic.has_loose_bvar?(nested, 0)
    refute MiniLean::ExprPublic.has_loose_bvar?(nested, 1)
  end

  def test_deep_and_shared_expression_walks_are_iterative
    node = ["var", 2]
    20_000.times { node = ["app", ["const", "f", []], node] }
    assert_equal 3, MiniLean::ExprPublic.loose_bvar_range(node)
    assert MiniLean::ExprPublic.has_loose_bvar?(node, 2)

    shared = ["var", 0]
    24.times { shared = ["app", shared, shared] }
    assert_equal 1, MiniLean::ExprPublic.loose_bvar_range(shared)
    assert MiniLean::ExprPublic.has_loose_bvar?(shared, 0)
  end

  def test_expression_kind_predicates_cover_every_kernel_tag
    cases = {
      bvar: ["var", 0], fvar: ["fvar", "x"], const: ["const", "Nat", []],
      mvar: ["mvar", "?m"], app: ["app", ["const", "f", []], ["nat", 1]],
      lambda: ["lam", ["const", "Nat", []], ["var", 0]], pi: ["pi", ["const", "Nat", []], ["var", 0]],
      let: ["let", ["const", "Nat", []], ["nat", 1], ["var", 0]], sort: ["sort", 0],
      lit: ["str", "text"], mdata: ["mdata", {}, ["const", "Nat", []]],
      proj: ["proj", "Pair", 0, ["const", "p", []]]
    }
    cases.each { |kind, term| assert MiniLean::ExprPublic.is_kind?(term, kind), kind.to_s }
    assert MiniLean::ExprPublic.is_binding?(cases.fetch(:lambda))
    assert MiniLean::ExprPublic.is_binding?(cases.fetch(:pi))
    refute MiniLean::ExprPublic.is_binding?(cases.fetch(:let))
  end
end
