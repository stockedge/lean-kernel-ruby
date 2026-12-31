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

  def test_cached_occurrence_predicates_separate_expression_and_universe_variables
    api = MiniLean::ExprPublic
    fvar = ["fvar", "x"]
    emvar = ["mvar", "?e"]
    umvar = ["sort", [:imax, [:mvar, "?u"], [:succ, :v]]]
    uparam = ["const", "Poly", [[:max, :u, [:succ, :v]]]]

    assert api.has_fvar?(fvar)
    refute api.has_expr_mvar?(fvar)
    refute api.has_univ_mvar?(fvar)
    refute api.has_univ_param?(fvar)
    assert api.has_expr_mvar?(emvar)
    assert api.has_mvar?(emvar)
    refute api.has_univ_mvar?(emvar)
    assert api.has_univ_mvar?(umvar)
    assert api.has_mvar?(umvar)
    refute api.has_expr_mvar?(umvar)
    assert api.has_univ_param?(umvar)
    assert api.has_univ_param?(uparam)
    refute api.has_univ_mvar?(uparam)
  end

  def test_cache_flags_reach_binders_metadata_and_projection_children
    api = MiniLean::ExprPublic
    fvar = ["fvar", "x"]
    emvar = ["mvar", "?e"]
    level_sort = ["sort", [:mvar, "?u"]]
    binder = ["pi", level_sort, ["app", ["var", 1], fvar]]
    let = ["let", level_sort, fvar, ["app", emvar, ["var", 3]], "x", false]
    metadata = ["mdata", { "tag" => true }, ["proj", "Pair", 0, binder]]

    [binder, let, metadata].each do |term|
      assert api.has_fvar?(term)
      assert api.has_univ_mvar?(term)
    end
    assert api.has_expr_mvar?(let)
    assert_equal 3, api.loose_bvar_range(let)
    assert api.has_loose_bvar?(metadata, 0)
    refute api.has_loose_bvar?(metadata, 1)
  end
end
