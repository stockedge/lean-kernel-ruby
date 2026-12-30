# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/expr_equality_probe"

class ExprEqualityTest < Minitest::Test
  def test_public_expr_equality_matches_fixed_kernel_semantics
    expected = {
      "binder-name" => [true, false], "binder-info" => [true, false], "binder-body" => [false, false],
      "let-name" => [true, false], "let-nondep" => [false, false], "let-body" => [false, false],
      "let-short-name" => [true, false], "mdata-same" => [true, true],
      "mdata-representation" => [true, true], "mdata-map-order" => [false, false],
      "mdata-value" => [false, false], "mdata-body" => [false, false],
      "projection-sname" => [false, false], "projection-index" => [false, false],
      "projection-subject" => [false, false], "level" => [false, false],
      "same-level" => [true, true], "const-level" => [false, false], "app-assoc" => [false, false]
    }
    actual = ExprEqualityProbe.pairs.transform_values do |left, right|
      [MiniLean::Terms.expr_eqv?(left, right), MiniLean::Terms.expr_equal?(left, right)]
    end
    assert_equal expected, actual
  end

  def test_comparison_cache_exposes_the_same_two_relations
    cache = MiniLean::ComparisonCache.new
    left = ["lam", ["const", "Nat", []], ["var", 0], "x", "default"]
    right = ["lam", ["const", "Nat", []], ["var", 0], "y", "implicit"]
    assert cache.expr_eqv?(left, right)
    refute cache.expr_equal?(left, right)
  end

  def test_metadata_map_order_is_semantic_but_json_object_field_order_is_not
    ordered = ["mdata", { "k" => 1, "b" => true }, ["const", "Nat", []]]
    reversed = ["mdata", { "b" => true, "k" => 1 }, ["const", "Nat", []]]
    assert MiniLean::Terms.expr_eqv?(ordered, ["mdata", [["k", 1], ["b", true]], ["const", "Nat", []]])
    refute MiniLean::Terms.expr_eqv?(ordered, reversed)
    left = ["mdata", { "k" => { "ofNat" => 1, "tag" => "v" } }, ["const", "Nat", []]]
    right = ["mdata", { "k" => { "tag" => "v", "ofNat" => 1 } }, ["const", "Nat", []]]
    assert MiniLean::Terms.expr_equal?(left, right)
    cache = MiniLean::ComparisonCache.new
    refute cache.same_syntax?(ordered, reversed)
    refute cache.expr_eqv?(ordered, reversed)
    type = ["sort", 1]
    cache.inferred_type(ordered, []) { type }
    assert_equal type, cache.cached_type(["mdata", [["k", 1], ["b", true]], ["const", "Nat", []]], [])
    assert_nil cache.cached_type(reversed, [])
  end

  def test_alpha_equivalence_is_the_type_cache_reuse_relation
    cache = MiniLean::ComparisonCache.new
    left = ["lam", ["const", "Nat", []], ["var", 0], "x", "default"]
    renamed = ["lam", ["const", "Nat", []], ["var", 0], "y", "implicit"]
    type = ["pi", ["const", "Nat", []], ["const", "Nat", []], "_", "default"]
    refute cache.expr_equal?(left, renamed)
    assert cache.expr_eqv?(left, renamed)
    cache.inferred_type(left, []) { type }
    assert_equal type, cache.cached_type(renamed, [])
  end
end
