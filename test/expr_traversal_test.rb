# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../tools/traversal_parity_probe"

class ExprTraversalTest < Minitest::Test
  include MiniLean::Terms

  def test_instantiate_ranges_follow_binder_offsets_and_both_orders
    f = const("f")
    substitutions = [const("A"), const("B"), const("C"), const("D")]
    body = app(f, var(2), var(1), var(0))

    assert_equal app(f, var(0), const("C"), const("B")), instantiate_range(body, 1, 3, substitutions)
    assert_equal app(f, var(0), const("B"), const("C")), instantiate_rev_range(body, 1, 3, substitutions)
    assert_equal app(f, const("A"), const("B"), const("C"), const("D")),
                 instantiate_rev(app(f, var(3), var(2), var(1), var(0)), substitutions)

    under_binder = lam(const("Nat"), app(f, var(2), var(1), var(0)))
    assert_equal lam(const("Nat"), app(f, const("B"), const("A"), var(0))),
                 instantiate(under_binder, [const("A"), const("B")])
  end

  def test_abstract_range_maps_fvars_and_mvars_with_last_duplicate_winning
    x = ["fvar", :x]
    y = ["fvar", :y]
    m = ["mvar", :m]
    term = app(const("f"), x, y, m)

    assert_equal app(const("f"), var(1), var(0), m), abstract_range(term, 2, [x, y, m])
    assert_equal app(const("f"), var(1), var(0)), abstract(app(const("f"), x, y), [x, y])
    assert_equal app(const("f"), var(0)), abstract(app(const("f"), x), [x, x])
  end

  def test_replace_prunes_replaced_node_and_rebuilds_only_changed_ancestors
    target = app(const("g"), const("A"))
    root = app(const("f"), target, const("B"))
    visited = []
    result = replace_expr(root) do |node|
      visited << node
      const("C") if node.equal?(target)
    end

    assert_equal app(const("f"), const("C"), const("B")), result
    refute_includes visited, const("A")
    assert_same root[2], result[2]
  end

  def test_find_and_find_ext_differ_on_partial_application_nodes
    f = const("f")
    a = const("A")
    b = const("B")
    partial = app(f, a)
    root = app(partial, b)

    assert_same partial, find_expr(root) { |node| node.equal?(partial) }
    assert_nil find_ext_expr(root) { |node| node.equal?(partial) ? :found : :visit }
    assert_nil find_ext_expr(root) { |node| node.equal?(root) ? :done : :found }
  end

  def test_for_each_reports_binding_depth_and_deduplicates_shared_subterms
    term = lam(const("Nat"), app(const("f"), var(0)))
    visits = []
    for_each_expr(term) { |node, depth| visits << [node, depth]; true }

    assert_equal [[term, 0], [term[1], 0], [term[2], 1], [term[2][1], 1], [var(0), 1]], visits

    shared = app(const("g"), const("A"))
    dag = app(shared, shared)
    count = 0
    for_each_expr(dag, with_offset: false) { |_node| count += 1; true }
    assert_equal 4, count
  end

  def test_instantiate_range_rejects_invalid_bounds
    assert_raises(ArgumentError) { instantiate_range(var(0), 2, 1, [const("A")]) }
    assert_raises(ArgumentError) { instantiate_rev_range(var(0), 0, 2, [const("A")]) }
  end

  def test_official_traversal_and_substitution_cases
    expected = %w[
      instantiateRange instantiateRevRange instantiateUnderBinder abstractRange abstractDuplicate
      replacePrunesChildren findSeesPartialApplication findExtSkipsPartialApplication findExtDonePrunes
      forEachNestedCount forEachNestedOffsets forEachSharedCount forEachSharedFVarCount
      forEachAtomicConstCount forEachScopeSensitiveCount forEachScopeSensitiveOffsets
    ].to_h { |label| [label, true] }

    assert_equal expected, TraversalParityProbe.ruby_rows
    assert_equal({
      "partialApplications" => 17_247_241_477,
      "openAtDepths" => 4_538_870_269_281_286,
      "metadataProjectionOffsets" => 69_172_725_258,
      "earlyStop" => 5
    }, TraversalParityProbe.ruby_order_rows)
  end
end
