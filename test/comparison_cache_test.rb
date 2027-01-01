# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class ComparisonCacheTest < Minitest::Test
  include MiniLean::Terms

  def test_nearest_free_index_summary_matches_the_original_walk
    cache = MiniLean::ComparisonCache.new
    terms = [
      var(-2), var(0), var(2), app(var(3), var(1)),
      lam(sort(0), var(1), name: "x"),
      pi(var(4), lam(sort(0), var(3))),
      bind(var(6), var(2), lam(var(4), var(5))),
      ["mdata", { "tag" => "example" }, lam(sort(0), var(1))],
      ["proj", "Point", 0, lam(sort(0), var(8))],
      # Shared subgraphs can occur below binders at distinct depths.
      begin
        shared = app(var(4), var(0))
        app(lam(sort(0), shared), shared)
      end,
      lam(sort(0), var(1_000_000_000)),
      app(var(0), var(1_000_000_000))
    ]

    terms.each do |term|
      expected = nearest_local_by_walk(term)
      summary = cache.instance_variable_get(:@alpha_index).nearest_free_index(term)
      actual = summary.nil? ? cache.send(:nearest_local, term) : summary
      assert_equal expected, actual, "term=#{term.inspect}"
    end
  end

  def test_common_nearest_lookup_does_not_walk_the_term_again
    cache = MiniLean::ComparisonCache.new
    term = lam(sort(0), app(var(7), app(var(4), var(2))))
    cache.instance_variable_get(:@alpha_index).id(term)
    cache.define_singleton_method(:map_vars) { |*| flunk "unexpected whole-term walk" }

    assert_equal 1, cache.send(:nearest_local, term)
  end

  def test_large_free_index_uses_exact_fallback_without_a_large_bitset
    cache = MiniLean::ComparisonCache.new
    term = lam(sort(0), var(1_000_000_000))
    index = cache.instance_variable_get(:@alpha_index)

    assert_nil index.nearest_free_index(term)
    assert_equal 999_999_999, cache.send(:nearest_local, term)
    assert_operator index.instance_variable_get(:@free_index_summaries).last.bit_length, :<=,
                    MiniLean::TermIndex::FREE_INDEX_BIT_LIMIT + 1
  end

  def test_overflow_that_can_shift_into_the_small_range_uses_fallback
    cache = MiniLean::ComparisonCache.new
    # The domain contributes free index 55. The pi binder and ten nested body
    # binders shift free index 56 down to 45, so overflow cannot be ignored.
    body = 10.times.reduce(var(56)) { |inner, _| lam(sort(0), inner) }
    term = pi(var(55), body)
    index = cache.instance_variable_get(:@alpha_index)

    assert_nil index.nearest_free_index(term)
    assert_equal 45, cache.send(:nearest_local, term)
    assert_equal nearest_local_by_walk(term), cache.send(:nearest_local, term)
  end

  def test_nested_binders_reduce_summaries_compositionally
    cache = MiniLean::ComparisonCache.new
    term = 40.times.reduce(var(40)) { |body, _| lam(sort(0), body) }
    index = cache.instance_variable_get(:@alpha_index)

    # The free index is shifted from 40 to 0 through the 40 binders.
    assert_equal 0, index.nearest_free_index(term)
    assert_equal nearest_local_by_walk(term), index.nearest_free_index(term)
  end

  def test_other_term_indexes_do_not_retain_free_index_summaries
    index = MiniLean::TermIndex.new
    index.id(lam(sort(0), var(1)))

    assert_empty index.instance_variable_get(:@free_index_summaries)
    assert_nil index.nearest_free_index(lam(sort(0), var(1)))
  end

  def nearest_local_by_walk(term)
    limit = Float::INFINITY
    map_vars(term) do |index, depth|
      return 0 if index == depth

      limit = [limit, index - depth].min if index > depth
      var(index)
    end
    limit
  end

  def test_deep_successor_chain_preserves_limits_and_returns_a_literal
    checker = MiniLean::Checker.new(lean_nat: true)
    n = const("Nat")
    checker.polymorphic("Nat", [], sort(1))
    checker.polymorphic("Nat.succ", [], pi(n, n))
    term = 2048.times.reduce(nat(0)) { |arg, _| app(const("Nat.succ"), arg) }
    assert_raises(MiniLean::DepthExceeded) do
      checker.with_limits(max_rec_depth: 10) { checker.whnf(term) }
    end
    assert_raises(MiniLean::HeartbeatExceeded) do
      checker.with_limits(max_heartbeats: 300) { checker.whnf(term) }
    end
    checker.with_limits(max_heartbeats: 20_000) do |budget|
      assert_equal nat(2048), checker.whnf(term)
      assert_equal 0, budget.depth
    end
    assert_equal nat(2048), checker.whnf(term)
  end

  def test_cyclic_head_does_not_grow_the_work_list_or_poison_the_cache
    cache = MiniLean::ComparisonCache.new
    term = app(const("recur"), nat(0))
    recur = -> { cache.reduced_head(term, []) { recur.call } }
    assert_raises(MiniLean::DepthExceeded) { recur.call }
    assert_equal nat(1), cache.reduced_head(term, []) { nat(1) }
  end

  def test_core_cycle_guard_distinguishes_cheap_reduction_modes
    cache = MiniLean::ComparisonCache.new
    term = app(const("head"), nat(0))
    modes = [[false, false], [true, false], [false, true], [true, true]]
    modes.product(modes).each do |(outer_rec, outer_proj), (inner_rec, inner_proj)|
      next if [outer_rec, outer_proj] == [inner_rec, inner_proj]

      result = cache.core_frame(term, [], cheap_rec: outer_rec, cheap_proj: outer_proj) do
        cache.core_frame(term, [], cheap_rec: inner_rec, cheap_proj: inner_proj) { nat(1) }
      end
      assert_equal nat(1), result
    end

    modes.each do |cheap_rec, cheap_proj|
      assert_raises(MiniLean::DepthExceeded) do
        cache.core_frame(term, [], cheap_rec: cheap_rec, cheap_proj: cheap_proj) do
          cache.core_frame(term, [], cheap_rec: cheap_rec, cheap_proj: cheap_proj) do
            flunk "same-mode cycle should be rejected"
          end
        end
      end
    end
  end

  def test_cached_alpha_renamed_head_does_not_count_as_reduction_progress
    checker = MiniLean::Checker.new
    head = proj("Stuck", 0, lam(sort(1), var(0), name: "x"))
    renamed_head = proj("Stuck", 0, lam(sort(1), var(0), name: "y"))
    term = app(head, nat(0))
    refute MiniLean::Terms.expr_equal?(head, renamed_head)
    assert MiniLean::Terms.expr_eqv?(head, renamed_head)

    result = checker.send(:with_comparisons) do |cache|
      cache.core_head(head, [], false) { renamed_head }
      checker.send(:core_child, term, [], false)
    end
    assert_equal term, result

    distinct_head = proj("Other", 0, lam(sort(1), var(0), name: "x"))
    changed_term = app(head, nat(0))
    changed = checker.send(:with_comparisons) do |cache|
      cache.core_head(head, [], false) { distinct_head }
      cache.core_head(distinct_head, [], false) { distinct_head }
      checker.send(:core_child, changed_term, [], false)
    end
    assert_equal app(distinct_head, nat(0)), changed
  end

  def test_first_entry_at_each_height_needs_no_variable_renumbering
    cache = MiniLean::ComparisonCache.new
    def cache.shift(*) = raise("unexpected renumbering")
    n = const("Nat")
    outer = cache.extend_context([], n)
    inner = cache.extend_context(outer, n)
    term = var(1)
    64.times do
      assert_nil cache.cached_type(term, inner)
      cache.remember_type(term, inner, n)
      assert_equal n, cache.cached_type(term, inner)
      term = app(const("Nat.succ"), term)
    end
  end

  def test_same_height_registered_during_inference_keeps_both_results
    cache = MiniLean::ComparisonCache.new
    n = const("Nat")
    ctx = cache.extend_context(cache.extend_context([], n), sort(1))
    visits = 0
    result = cache.inferred_type(var(1), ctx) do
      visits += 1
      cache.inferred_type(var(0), ctx) { sort(1) }
      n
    end
    assert_equal 1, visits
    assert_equal n, result
    assert_equal n, cache.cached_type(var(1), ctx)
    assert_equal sort(1), cache.cached_type(var(0), ctx)
  end

  def test_height_does_not_conflate_distinct_free_variables_in_a_lambda
    cache = MiniLean::ComparisonCache.new
    n = const("Nat")
    ctx = cache.extend_context(cache.extend_context([], n), n)
    outer = lam(n, var(2))
    inner = lam(n, var(1))
    cache.remember_type(outer, ctx, pi(n, n))
    assert_nil cache.cached_type(inner, ctx)
    nested = cache.extend_context(ctx, n)
    assert_equal pi(n, n), cache.cached_type(shift(outer, 1), nested)
  end

  def test_same_index_can_reach_different_parents
    cache = MiniLean::ComparisonCache.new
    n = const("Nat")
    outer = cache.extend_context([], n)
    inner = cache.extend_context(outer, n)
    # 同じ #1 でも、呼び出し側から渡された文脈には親の記録がない。
    supplied = [n, n]
    assert_equal n, cache.inferred_type(var(1), supplied) { n }
    assert_nil cache.cached_type(var(1), inner)
    assert_equal n, cache.inferred_type(var(1), inner) { n }
    assert_equal n, cache.cached_type(var(0), outer)
  end

  def test_outer_variable_and_its_dependent_type_move_together
    cache = MiniLean::ComparisonCache.new
    types = cache.extend_context([], sort(1))
    outer = cache.extend_context(types, var(0))
    inner = cache.extend_context(outer, const("Nat"))
    # A : Type, x : A, y : Nat の順。y の内側では x が #1、A が #2。
    assert_equal var(2), cache.inferred_type(var(1), inner) { var(2) }
    assert_equal var(1), cache.inferred_type(var(0), outer) { flunk }
    assert_nil cache.cached_type(var(0), inner)
    assert_equal var(1), cache.known_type(var(0), outer) { var(1) }
    assert_equal var(2), cache.known_type(var(1), inner) { flunk }
    sibling = cache.extend_context(types, var(0))
    assert_nil cache.cached_type(var(0), sibling)
  end

  def test_reduction_rebases_outer_references_without_capturing_lambda_arguments
    cache = MiniLean::ComparisonCache.new
    n = const("Nat")
    outer = cache.extend_context([], n)
    inner = cache.extend_context(cache.extend_context(outer, n), n)
    fn = lam(n, app(const("Nat.add"), var(1), var(0)))
    term = bind(n, var(0), fn)
    nested = shift(term, 2)
    expected = lam(n, app(const("Nat.add"), var(3), var(0)))

    # 先に内側で保存する場合と、外側で保存する場合を別々の表で確かめる。
    cache.reduced_head(nested, inner) { expected }
    assert_equal fn, cache.reduced_head(term, outer) { flunk }
    cache.core_head(term, outer, false) { fn }
    assert_equal expected, cache.core_head(nested, inner, true) { flunk }
  end

  def test_legacy_projection_flag_and_recursion_flags_suppress_cache_writes
    term = app(const("head"), nat(0))

    legacy = MiniLean::ComparisonCache.new
    legacy.core_head(term, [], true) { nat(1) }
    assert_equal nat(2), legacy.core_head(term, [], false) { nat(2) }

    recursor = MiniLean::ComparisonCache.new
    recursor.core_head(term, [], false, cheap_rec: true) { nat(1) }
    assert_equal nat(2), recursor.core_head(term, [], false) { nat(2) }

    projection = MiniLean::ComparisonCache.new
    projection.core_head(term, [], true, cheap_rec: false) { nat(1) }
    assert_equal nat(2), projection.core_head(term, [], false) { nat(2) }
  end

  def test_alpha_comparison_looks_through_nested_binders
    cache = MiniLean::ComparisonCache.new
    n = const("Nat")
    a = pi(n, pi(var(0), var(1), name: "x"))
    b = pi(n, pi(var(0), var(1), name: "y", info: :implicit))
    refute cache.same_syntax?(a, b)
    assert cache.alpha_equal?(a, b)
    assert cache.equivalent?(a, b, []) { flunk }
    refute cache.alpha_equal?(a, pi(n, pi(var(0), var(0))))
  end

  def test_reduction_shares_renamed_binders_only_in_the_same_scope
    cache = MiniLean::ComparisonCache.new
    n = const("Nat")
    ctx = [n]
    left = bind(n, var(0), var(0), name: "x")
    right = bind(n, var(0), var(0), name: "y")
    refute cache.same_syntax?(left, right)
    cache.core_head(left, ctx, false) { var(0) }
    assert_equal var(0), cache.core_head(right, ctx, false) { flunk }
    cache.reduced_head(left, ctx) { var(0) }
    assert_equal var(0), cache.reduced_head(right, ctx) { flunk }
    refute_equal cache.send(:term_key, left, ctx), cache.send(:term_key, right, ctx.dup)
    refute_equal cache.send(:term_key, left, ctx), cache.send(:term_key, [*right, true], ctx)
  end

  def test_let_names_share_types_without_hiding_invalid_input
    cache = MiniLean::ComparisonCache.new
    n = const("Nat")
    ordinary = bind(n, nat(1), var(0), name: "x")
    renamed = bind(n, nat(1), var(0), name: "y")
    cache.inferred_type(ordinary, []) { n }
    assert_equal n, cache.cached_type(renamed, [])
    assert_equal n, cache.cached_type(bind(n, nat(1), var(0)), [])
    assert_equal n, cache.cached_type([*ordinary, false], [])
    refute cache.same_syntax?(ordinary, renamed)
    assert_nil cache.cached_type(bind(n, nat(2), var(0)), [])
    assert_nil cache.cached_type([*ordinary.take(4), 42], [])
    assert_nil cache.cached_type([*ordinary, "false"], [])
    assert_nil cache.cached_type([*ordinary, false, :extra], [])
    assert_nil cache.cached_type([*ordinary, true], [])
    cache.inferred_type([*ordinary, true], []) { n }
    assert_equal n, cache.cached_type([*renamed, true], [])
  end

  def test_renumbering_is_reused_without_merging_sibling_scopes
    cache = MiniLean::ComparisonCache.new
    n = const("Nat")
    first = cache.extend_context([], n)
    second = cache.extend_context([], n)
    a = cache.extend_context(first, n)
    b = cache.extend_context(second, n)
    assert cache.equivalent?(var(1), nat(0), a) { true }
    def cache.shift(*) = raise("repeated renumbering")
    assert cache.known_equal?(var(1), nat(0), a)
    refute cache.known_equal?(var(1), nat(0), b)
    assert cache.known_equal?(var(0), nat(0), first)
    refute cache.known_equal?(var(0), nat(0), second)
  end

  def test_pair_reuses_only_the_bindings_referenced_on_each_side
    cache = MiniLean::ComparisonCache.new
    n = const("Nat")
    outer = cache.extend_context([], n)
    middle = cache.extend_context(outer, n)
    inner = cache.extend_context(middle, n)
    sibling = cache.extend_context(outer, n)
    # x と y の比較を記録する。z の内側でも同じ二つを逆順で参照できる。
    assert cache.equivalent?(var(1), var(0), middle) { true }
    assert cache.known_equal?(var(1), var(2), inner)
    refute cache.known_equal?(var(1), var(0), inner)
    refute cache.known_equal?(var(1), var(0), sibling)
    # 引数比較の失敗は成功記録と別の表で、同じ束縛規則に従う。
    refute cache.arguments_match?(var(2), nat(0), inner) { false }
    refute cache.arguments_match?(nat(0), var(0), outer) { flunk }
    assert cache.arguments_match?(nat(0), var(0), middle) { true }
  end

  def test_success_lookup_never_records_a_guess
    cache = MiniLean::ComparisonCache.new
    a, b = var(0), nat(0)
    context = [const("Nat")]
    refute cache.known_equal?(a, b, context)
    refute cache.equivalent?(a, b, context) { false }
    refute cache.known_equal?(a, b, context)
    assert cache.equivalent?(a, b, context) { true }
    assert cache.known_equal?(b, a, context)
    refute cache.known_equal?(b, a, context.dup)
  end

  def test_reverse_lookup_and_distinct_pairs
    cache = MiniLean::ComparisonCache.new
    assert cache.equivalent?(nat(0), const("Nat.zero"), []) { true }
    assert cache.equivalent?(const("Nat.zero"), nat(0), []) { flunk }
    refute cache.equivalent?(const("Nat.zero"), nat(1), []) { false }
  end

  def test_hash_collision
    colliding = Struct.new(:name) { def hash = 1 }
    a, b, c = %w[a b c].map { |s| ["fvar", colliding.new(s)] }
    assert_equal [a, b, []].hash, [a, c, []].hash
    refute_equal b, c
    cache = MiniLean::ComparisonCache.new
    assert cache.equivalent?(a, b, []) { true }
    refute cache.equivalent?(a, c, []) { false }
  end

  def test_failure_does_not_override_conversion
    cache = MiniLean::ComparisonCache.new
    a = app(const("discard"), nat(0))
    b = app(const("discard"), nat(1))
    refute cache.arguments_match?(a, b, []) { false }
    refute cache.arguments_match?(b, a, []) { flunk }
    assert cache.equivalent?(a, b, []) { true }
    assert cache.equivalent?(b, a, []) { flunk }
  end

  def test_bound_variables_do_not_cross_contexts
    k = MiniLean::Prelude.new
    p = k.declare("P", sort(0))
    n = const("Nat")
    selector = ->(t, i) { lam(t, lam(t, var(i))) }
    fn = ->(t) { pi(t, pi(t, t)) }
    combine = k.declare("combine", pi(fn[p], pi(fn[n], n)))
    left = app(combine, selector[p, 0], selector[n, 0])
    right = app(combine, selector[p, 1], selector[n, 1])
    assert k.check(left, n)
    assert k.check(right, n)
    assert k.equal_terms?(selector[p, 0], selector[p, 1])
    refute k.equal_terms?(left, right)
  end

  def test_exception_is_not_cached
    cache = MiniLean::ComparisonCache.new
    assert_raises(MiniLean::Error) do
      cache.equivalent?(nat(1), nat(2), []) { raise MiniLean::Error }
    end
    refute cache.equivalent?(nat(2), nat(1), []) { false }
  end

  def test_inference_depends_on_context_and_only_success_is_cached
    cache = MiniLean::ComparisonCache.new
    term = app(var(0), nat(1))
    n = const("Nat")
    b = const("Bool")
    context = [pi(n, n)]
    assert_raises(MiniLean::Error) do
      cache.inferred_type(term, context) { raise MiniLean::Error }
    end
    assert_equal n, cache.inferred_type(term, context) { n }
    assert_equal n, cache.inferred_type(term, context) { flunk }
    assert_nil cache.cached_type(term, context.dup)
    assert_equal b, cache.inferred_type(term, [pi(n, b)]) { b }
  end

  def test_derived_types_cannot_bypass_argument_checks
    cache = MiniLean::ComparisonCache.new
    term = app(const("Nat.succ"), sort(0))
    n = const("Nat")
    assert_equal n, cache.known_type(term, []) { n }
    assert_nil cache.cached_type(term, [])
    assert_raises(MiniLean::Error) do
      cache.inferred_type(term, []) { MiniLean::Prelude.new.infer(term) }
    end
    assert_nil cache.cached_type(term, [])
  end

  def test_only_variable_free_terms_share_across_contexts
    cache = MiniLean::ComparisonCache.new
    closed = app(const("Nat.succ"), nat(0))
    open_term = app(const("Nat.succ"), var(0))
    cache.reduced_head(closed, []) { nat(1) }
    assert_equal nat(1), cache.reduced_head(closed, [sort(0)]) { flunk }
    cache.reduced_head(open_term, [sort(0)]) { nat(1) }
    assert_equal nat(2), cache.reduced_head(open_term, [sort(1)]) { nat(2) }
  end
end
