# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../tools/limit_probe"

class ResourceTest < Minitest::Test
  include MiniLean::Terms

  def test_usize_conversion_precedes_kernel_depth_scaling
    results = LimitProbe.wide_limits.map { |row| row.split.last }
    assert_equal %w[ok ok depth ok timeout], results
  end

  def test_kernel_counter_wraps_as_an_unsigned_word
    counter = MiniLean::Budget::Counter.new((1 << 64) - 1)
    budget = MiniLean::Budget.new(0, 1, nil, counter: counter)
    budget.tick
    assert_equal 0, counter.total
    budget.tick
    assert_raises(MiniLean::HeartbeatExceeded) { budget.tick }
  end

  def test_alternating_metadata_and_applications
    rows = LimitProbe.application_equality_depths(tagged: true)
    assert_includes rows, "TAGAPP 1024 2 depth"
    assert_includes rows, "TAGAPP 1024 256 ok"

    n = const("Nat")
    f = @k.declare("opaqueMap", pi(n, n))
    nested = lambda do |base|
      1024.times.reduce(base) { |term, _| app(f, ["mdata", { flag: true }, term]) }
    end
    refute @k.kernel_is_def_eq?(nested.call(nat(0)), nested.call(nat(1)))
  end

  def test_application_equality_returns_to_the_next_argument
    rows = LimitProbe.application_equality_depths
    assert_includes rows, "APPEQ 1024 2 depth"
    assert_includes rows, "APPEQ 1024 256 ok"

    n = const("Nat")
    @k.polymorphic("combine", [], pi(n, pi(n, n)))
    combine = const("combine")
    nested = lambda do |base|
      1024.times.reduce(base) { |term, _| app(combine, term, nat(0)) }
    end
    left = nested.call(nat(0))
    right = nested.call(const("Nat.zero"))
    assert @k.kernel_is_def_eq?(left, right)
    refute @k.kernel_is_def_eq?(left, nested.call(nat(1)))
    refute @k.kernel_is_def_eq?(app(combine, left, nat(0)), app(combine, right, nat(1)))
  end

  def test_metadata_between_binders
    rows = LimitProbe.tagged_equality_depths
    %w[body domain].each do |side|
      assert_includes rows, "TAGEQ #{side} 1024 2 depth"
      assert_includes rows, "TAGEQ #{side} 1024 256 ok"
    end
  end

  def test_deep_domain_equality
    rows = LimitProbe.domain_equality_depths
    assert_includes rows, "DOMEQ 1024 2 depth"
    assert_includes rows, "DOMEQ 1024 256 ok"

    n = const("Nat")
    @k.definition("AliasNat", sort(1), n)
    left = pi(n, n)
    right = pi(const("AliasNat"), const("Bool"))
    1024.times do
      left = pi(left, n)
      right = pi(right, n)
    end
    refute @k.kernel_is_def_eq?(left, right)
  end

  def test_elimination_depends_on_whether_data_is_an_index
    assert_equal [
      "ELIM propHidden 0", "ELIM propHiddenPair 0", "ELIM propProof 1",
      "ELIM propIndex 1", "ELIM propMapped 0", "ELIM propOut 0"
    ], LimitProbe.elimination_levels
  end

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
  end

  def deep(count, base = nat(0))
    count.times.reduce(base) { |x, _| app(const("Nat.succ"), x) }
  end

  def test_consecutive_binders_share_one_depth_frame
    type = 512.times.reduce(@n) { |body, _| pi(@n, body) }
    value = 512.times.reduce(var(511)) { |body, _| lam(@n, body) }
    @k.with_limits(max_rec_depth: 1) do
      assert_equal sort(1), @k.infer(type)
      assert_equal type, @k.infer(value)
      refute @k.equal_terms?(value, 512.times.reduce(var(0)) { |body, _| lam(@n, body) })
    end
  end

  def test_nested_pi_depths
    expected = [7, 8, 15, 16, 31, 32, 1024].product(%w[domain body], [1, 2, 256]).map do |count, label, depth|
      frames = label == "domain" ? count : 2 * count
      "PI #{label} #{count} #{depth} #{frames < 16 * depth ? 'ok' : 'depth'}"
    end
    assert_equal expected, LimitProbe.pi_depths
  end

  def test_nested_lambdas_keep_outer_type_parameter
    body = 1024.times.reduce(var(1024)) { |term, _| lam(@n, ["mdata", {}, term]) }
    identity = lam(sort(1), lam(var(0), body))
    type = @k.kernel_check(identity)
    assert_equal sort(1), type[1]
    assert_equal var(0), type[2][1]
    result = type[2][2]
    1024.times do
      flunk "expected a Nat argument" unless result.first == "pi" && result[1] == @n
      result = result[2]
    end
    assert_equal var(1025), result
  end

  def test_nested_let_type_and_value_have_different_depth_boundaries
    expected = [14, 15, 16, 30, 31, 32, 1024].product(%w[value type], [1, 2, 256]).map do |count, label, depth|
      frames = label == "value" ? count : count + 1
      "LETNEST #{label} #{count} #{depth} #{frames < 16 * depth ? 'ok' : 'depth'}"
    end
    assert_equal expected, LimitProbe.nested_let_depths
  end

  def test_let_and_application_depths
    expected = [6, 7, 8, 14, 15, 16, 1024].product([1, 2, 256]).map do |count, depth|
      "LETSUM #{count} #{depth} #{2 * count < 16 * depth ? 'ok' : 'depth'}"
    end
    assert_equal expected, LimitProbe.let_sum_depths
  end

  def test_alternating_metadata_and_application_depths
    expected = [7, 8, 15, 16, 1024].product([1, 2, 256]).map do |count, depth|
      "TAGGED #{count} #{depth} #{2 * count < 16 * depth ? 'ok' : 'depth'}"
    end
    assert_equal expected, LimitProbe.tagged_depths
  end

  def test_mixed_projection_and_metadata_in_both_inference_modes
    box = const("ChainBox")
    @k.inductive({ "ChainBox" => [sort(1), { "ChainBox.mk" => pi(box, box) }] })
    term = @k.declare("rootBox", box)
    1024.times { term = proj("ChainBox", 0, ["mdata", {}, term]) }
    assert_equal box, @k.kernel_check(term)
    actual = @k.send(:with_comparisons) { @k.send(:known_type, term, []) }
    assert_equal box, actual
  end

  def test_left_associated_applications_use_kernel_depth
    expected = [15, 16, 31, 32, 1024].product([1, 2, 128]).map do |count, depth|
      "LEFT #{count} #{depth} #{count < 16 * depth ? 'ok' : 'depth'}"
    end
    assert_equal expected, LimitProbe.left_depths
  end

  def test_left_associated_failure_reports_first_bad_application
    invalid = app(nat(3), const("Missing"))
    term = app(invalid, *Array.new(1024, nat(0)))
    error = assert_raises(MiniLean::Error) { @k.kernel_check(term) }
    assert_equal :funExpected, error.kind
    assert_equal invalid, error.details.fetch(:application)
  end

  def test_projected_successors_distinguish_depth_from_mismatch
    expected = [true, false].flat_map do |use_fn|
      ["PROJECTED #{use_fn} 1024 12 depth", "PROJECTED #{use_fn} 1024 128 ok",
       "PROJECTED #{use_fn} 1025 12 depth", "PROJECTED #{use_fn} 1025 128 mismatch"]
    end
    assert_equal expected, LimitProbe.projected_depths
  end

  def test_offset_comparison_depth_matches_kernel_boundaries
    expected = (8..33).flat_map do |count|
      [1, 2].map do |depth|
        last_success = depth == 1 ? 13 : 29
        "OFFSET #{count} #{depth} #{count <= last_success ? 'ok' : 'depth'}"
      end
    end
    assert_equal expected, LimitProbe.offset_depths
  end

  def test_offset_loop_restores_depth_after_failure_and_success
    @k.with_limits(max_rec_depth: 1) do |budget|
      assert_raises(MiniLean::DepthExceeded) { @k.equal_terms?(deep(32), nat(32)) }
      assert_equal 0, budget.depth
      assert @k.equal_terms?(deep(4), nat(4))
      assert_equal 0, budget.depth
    end
  end

  def test_exact_depth_and_recovery
    @k.with_limits(max_rec_depth: 1) do |budget|
      assert_equal @n, @k.infer(deep(15))
      assert_raises(MiniLean::DepthExceeded) { @k.infer(deep(16)) }
      assert_equal 0, budget.depth
      assert_equal @n, @k.infer(nat(2))
    end
  end

  def test_large_depth_does_not_wrap
    @k.with_limits(max_rec_depth: 2**64 + 1) do
      assert_equal @n, @k.infer(deep(8000))
      assert_raises(MiniLean::Error) { @k.infer(deep(8000, @n)) }
    end
  end

  def test_whnf_skips_metadata_and_does_not_charge_for_cached_heads
    tagged = 100.times.reduce(@n) { |body, _| ["mdata", {}, body] }
    @k.with_limits(max_rec_depth: 1, max_heartbeats: 1) do |budget|
      @k.send(:with_comparisons) do
        assert_equal @n, @k.whnf(tagged)
        assert_equal @n, @k.whnf(@n)
        assert_equal 1, budget.steps
        assert_equal 0, budget.depth
      end
    end
  end

  def test_shared_budget
    @k.with_limits(max_heartbeats: 2) do |budget|
      @k.whnf(nat(0))
      assert_equal 0, budget.steps
      @k.whnf(@n)
      @k.infer(nat(1))
      assert_equal 2, budget.steps
      assert_raises(MiniLean::HeartbeatExceeded) { @k.equal_terms?(nat(1), nat(2)) }
    end
    assert @k.equal_terms?(nat(1), nat(1))
  end

  def test_shared_mutual_body_still_checks_each_result_type
    identity = lam(@n, var(0))
    first = { name: "firstId", type: pi(@n, @n), value: identity, safety: :unsafe }
    second = first.merge(name: "secondId", type: pi(@n, const("Bool")))
    error = assert_raises(MiniLean::Error) do
      @k.add_decl_core(:mutual, members: [first, second])
    end
    assert_equal :declTypeMismatch, error.kind
    assert_raises(MiniLean::Error) { @k.infer(const("firstId")) }
    assert_raises(MiniLean::Error) { @k.infer(const("secondId")) }
  end

  def test_cached_arguments_and_binders_match_lean_heartbeat_boundaries
    expected = { letFn: 18, betaFn: 20, nestedLetFn: 23, tagAfterBeta: 22,
                 reuseLetFn: 27, reuseBetaFn: 29, sharedDomain: 29, letDomainName: 29,
                 letInnerFirst: 38, letOuterFirst: 38, innerSubst: 38,
                 letDomainFlag: 35, betaDomainName: 31, openLetOuter: 38, openLetInner: 38,
                 openBetaOuter: 39, openBetaInner: 39, twoArgBeta: 24,
                 bareFn: 12, taggedFn: 13, doubleTaggedFn: 14,
                 lambda: 7, apply: 8, let: 10, shared: 12, nested: 18, letShared: 16,
                 body: 16, distinctLocals: 31, outerReuse: 21, renamed: 17,
                 implicitBinder: 17, renamedLet: 19, nondepLet: 26, changedLet: 26,
                 shadow: 13, dependent: 9, borrowed: 17,
                 innerFirst: 15, outerFirst: 15, sameTag: 14, twoDomains: 17, taggedType: 15,
                 opaqueId: 8, proofId: 10, taggedProof: 12,
                 paramEmpty: 16, paramLeaf: 45, paramBox: 54, paramNode: 71, paramMutual: 45,
                 propHidden: 41, propHiddenPair: 51, propProof: 41,
                 propIndex: 61, propMapped: 67, propOut: 66,
                 outField: 66, outChild: 74, outFunction: 88,
                 simpleCombine: 9, simpleNatAdd: 14, cacheNestedLet: 33,
                 cacheLetProjection: 38, cacheProjectionAlias: 32, cacheSingleProjection: 19,
                 cacheProjectionSame: 30, cacheProjectionReuse: 38,
                 cacheBetaProjection: 36, cacheReusedProjection: 41,
                 functionField: 47, functionChild: 61, binaryChild: 68,
                 indField: 42, indRec: 50,
                 indEmpty: 10, indEmptyProp: 10, indEmptyIndex: 23,
                 indUnit: 27, indTrue: 30, indBool: 44,
                 singleUnsafe: 9, sharedUnsafe: 12, sharedPartial: 15,
                 recFalse: 49, recTrue: 49, recTwice: 75, recTagged: 51,
                 natRecZero: 59, natRecCtor: 60, natRecOne: 67, natRecSucc: 73,
                 natRecThree: 83, recUnused: 38,
                 kCtor: 52, kProof: 52, kUnused: 36, boxEta: 47, boxCtor: 50,
                 projFirst: 26, projLet: 50, projTagged: 27, projNested: 35, projShared: 29,
                 pairEta: 44, pairAlias: 24, fieldAlias: 21, fieldNat: 18,
                 taggedAlias: 34, taggedMixed: 49, taggedDifferentTail: 119,
                 pairRepeat: 60, pairMixed: 55, fieldThenDirect: 43,
                 unitForward: 50, unitReverse: 49, unitSame: 22, unitBothAliases: 55,
                 deltaOne: 18, deltaTwo: 22, deltaAlias: 24, deltaConstant: 19,
                 compareArrow: 12, compareAlias: 24, compareConstant: 19,
                 namedArrow: 19, betaNamedArrow: 27,
                 sameOuter: 41, sameInner: 41, differentLocal: 52,
                 etaRight: 34, etaLeft: 31,
                 sameLevel: 3, sameAt: 6, sameLiteral: 23,
                 sameErase: 15, flippedErase: 47, differentErase: 55,
                 flippedLevel: 7, flippedAt: 25, flippedLiteral: 29,
                 sameNumeral: 40, flippedNumeral: 46 }
    rows = expected.map { |name, beats| "COST #{name} #{beats} ok" }
    negative = "arg #1 of 'BeatTree.mk' has a non positive occurrence of the datatypes being declared"
    rows << "COST negativeChild 9 #{negative}"
    rows << "COST doubleNegative 13 #{negative}"
    rejected = { taggedOther: 40, taggedDifferentHead: 104,
                 otherPair: 33, otherField: 24, unknownFieldType: 15,
                 differentLevel: 10, differentAt: 28, differentLiteral: 28, differentNumeral: 28 }
    rows.concat(rejected.map { |name, beats| "COST #{name} #{beats} mismatch" })
    assert_equal rows.sort, LimitProbe.expression_costs.sort
  end

  def test_kernel_heartbeats_belong_to_the_thread
    run = lambda do
      Thread.new do
        [1, 1, 2, 4, 0, 5, 7].map do |limit|
          @k.add_decl_core(:axiom, name: "x", type: @n, max_heartbeats: limit)
          :ok
        rescue MiniLean::HeartbeatExceeded
          :timeout
        end
      end.value
    end
    2.times { assert_equal %i[ok timeout timeout ok ok timeout ok], run.call }
  end

  def test_depth_guard_precedes_cancellation_and_heartbeat
    budget = MiniLean::Budget.new(1, 16, -> { false })
    16.times { budget.enter }
    assert_raises(MiniLean::DepthExceeded) { budget.enter }
    assert_equal 16, budget.steps
    assert_equal 16, budget.depth
  end

  def test_cancel_during_registration
    family = const("Stop")
    calls = 0
    cancel = -> { (calls += 1) > 6 }
    assert_raises(MiniLean::Interrupted) do
      @k.with_limits(cancelled: cancel) do
        @k.inductive({ "Stop" => [sort(1), { "stop" => family }] })
      end
    end
    assert_raises(MiniLean::Error) { @k.infer(family) }
    @k.inductive({ "Stop" => [sort(1), { "stop" => family }] })
    assert @k.check(const("stop"), family)
  end
end
