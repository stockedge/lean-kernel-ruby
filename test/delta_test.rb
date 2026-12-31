# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class DeltaTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new(nat_max_bytes: 1024 * 1024)
    @n = const("Nat")
    @fn = pi(@n, @n)
    body = lam(@n, app(const("Nat.pow"), nat(2), var(0)))
    @power = @k.declare("power", @fn, body, hint: 4)
    @big = nat(10_000_000)
    @call = app(@power, @big)
  end

  def test_failed_universe_comparison_is_shared_without_rejecting_the_unfolded_calls
    domain = sort(MiniLean::Levels.succ(:u))
    @k.definition("erase", pi(domain, sort(1)), lam(domain, @n), levels: [:u], hint: 1)
    left = app(const("erase", 0), @n)
    right = app(const("erase", 1), sort(1))
    @k.send(:with_comparisons) do |cache|
      assert @k.equal_terms?(left, right)
      refute cache.arguments_match?(right, left, []) { flunk "universe mismatch was not cached" }
      assert cache.arguments_match?(left, left, []) { true }
    end
    @k.send(:with_comparisons) do |cache|
      assert cache.arguments_match?(right, left, []) { true }
    end
  end

  def test_nested_regular_calls_share_limits_across_fibers
    @k.definition("keep", @fn, lam(@n, var(0)), hint: 1)
    @k.definition("discard", @fn, lam(@n, nat(0)), hint: 1)
    wrap = lambda do |name, base|
      fn = const(name)
      1024.times.reduce(base) { |term, _| app(fn, term) }
    end
    left = wrap.call("keep", nat(0))
    right = wrap.call("keep", const("Nat.zero"))
    assert_raises(MiniLean::DepthExceeded) do
      @k.with_limits(max_rec_depth: 8) { @k.kernel_is_def_eq?(left, right) }
    end
    checks = 0
    assert_raises(MiniLean::Interrupted) do
      @k.with_limits(cancelled: -> { (checks += 1) > 1000 }) { @k.kernel_is_def_eq?(left, right) }
    end
    assert @k.kernel_is_def_eq?(left, right)
    assert @k.kernel_is_def_eq?(wrap.call("discard", nat(0)), wrap.call("discard", nat(1)))
  end

  def test_stuck_left_projection_defers_right_string_expansion
    text = const("String")
    @k.polymorphic("unknownText", [], text)
    @k.definition("knownText", text, string("abc"), hint: 1)
    expansions = []
    @k.define_singleton_method(:expand_string) do |literal|
      expansions << literal
      super(literal)
    end

    left = proj("String", 0, const("unknownText"))
    right = proj("String", 0, const("knownText"))
    refute @k.kernel_is_def_eq?(left, right)
    assert_equal ["abc"], expansions
  end

  def test_nested_projections_share_limits_across_fibers
    box = const("Wrap")
    @k.inductive({ "Wrap" => [sort(1), { "Wrap.mk" => pi(@n, box) }] })
    tower = lambda do |name, base|
      @k.definition(name, pi(@n, box), lam(@n, app(const("Wrap.mk"), var(0))), hint: 1)
      fn = const(name)
      2048.times.reduce(base) { |term, _| proj("Wrap", 0, app(fn, term)) }
    end
    left = tower.call("boxA", nat(0))
    right = tower.call("boxB", const("Nat.zero"))
    assert_raises(MiniLean::DepthExceeded) do
      @k.with_limits(max_rec_depth: 8) { @k.kernel_is_def_eq?(left, right) }
    end
    checks = 0
    assert_raises(MiniLean::Interrupted) do
      @k.with_limits(cancelled: -> { (checks += 1) > 1000 }) { @k.kernel_is_def_eq?(left, right) }
    end
    assert @k.kernel_is_def_eq?(left, right)
  end

  def test_exposed_function_types_compare_both_domain_and_result
    name = @k.declare("NumberAlias", sort(1), @n)
    bool = const("Bool")
    identity = lam(sort(1), var(0))
    [pi(name, name), pi(bool, name), pi(name, bool)].each_with_index do |type, i|
      alias_type = @k.declare("Arrow#{i}", sort(1), type)
      [alias_type, app(identity, type)].each do |term|
        assert_equal i.zero?, @k.equal_terms?(@fn, term)
        assert_equal i.zero?, @k.equal_terms?(term, @fn)
      end
    end
  end

  def test_height_and_abbreviation
    assert_raises(MiniLean::Error) { @k.whnf(@call) }
    [:abbrev, 5].each do |hint|
      f = @k.declare("alias#{hint}", @fn, @power, hint: hint)
      term = app(f, app(const("Nat.add"), @big, nat(0)))
      assert @k.check(term, @n)
      assert @k.equal_terms?(term, @call)
      assert @k.equal_terms?(@call, term)
    end
  end

  def test_alternating_projection_and_successor_tracks_kernel_depth
    box = const("WrappedFn")
    @k.inductive({ "WrappedFn" => [sort(1), { "wrap" => pi(@fn, box) }] })
    succ = proj("WrappedFn", 0, app(const("wrap"), const("Nat.succ")))
    term = 1024.times.reduce(nat(0)) { |arg, _| app(succ, arg) }
    @k.with_limits(max_rec_depth: 12, max_heartbeats: 100_000) do
      assert_raises(MiniLean::DepthExceeded) { @k.equal_terms?(term, nat(1024)) }
    end
    @k.with_limits(max_rec_depth: 128, max_heartbeats: 100_000) do
      assert @k.equal_terms?(term, nat(1024))
      refute @k.equal_terms?(term, nat(1025))
    end
  end

  def test_metadata_on_projection_subjects
    pair = const("TwoNats")
    @k.inductive({ "TwoNats" => [sort(1), { "two" => pi(@n, pi(@n, pair)) }] })
    first = lambda do |x, y|
      subject = app(const("two"), nat(x), nat(y))
      proj("TwoNats", 0, ["mdata", { flag: true }, subject])
    end
    assert @k.kernel_is_def_eq?(first.call(1, 2), first.call(1, 3))
    refute @k.kernel_is_def_eq?(first.call(1, 2), first.call(3, 2))

    # 中身が未知のペアでは、コンストラクタから直接フィールドを取り出せない。
    x = @k.declare("unknownPair", pair)
    y = @k.declare("otherPair", pair)
    field = ->(t, flag) { proj("TwoNats", 0, ["mdata", { flag: flag }, t]) }
    assert @k.kernel_is_def_eq?(field.call(x, true), field.call(x, false))
    refute @k.kernel_is_def_eq?(field.call(x, true), field.call(y, true))
  end

  def test_projection_on_checked_data_does_not_recheck_every_inner_constructor
    box = const("WrappedNat")
    @k.inductive({ "WrappedNat" => [sort(1), { "wrap" => pi(@n, box) }] })
    term = 1024.times.reduce(nat(0)) do |arg, _|
      proj("WrappedNat", 0, app(const("wrap"), app(const("Nat.succ"), arg)))
    end
    @k.with_limits(max_rec_depth: 12, max_heartbeats: 100_000) do
      assert_raises(MiniLean::DepthExceeded) { @k.equal_terms?(term, nat(1024)) }
    end
    @k.with_limits(max_rec_depth: 128, max_heartbeats: 100_000) do
      assert @k.equal_terms?(term, nat(1024))
      refute @k.equal_terms?(term, nat(1025))
    end
    bad = proj("WrappedNat", 0, app(const("wrap"), @n))
    assert_equal :appTypeMismatch, assert_raises(MiniLean::Error) { @k.infer(bad) }.kind
  end

  def test_projection_before_unfolding
    box = const("Box")
    @k.inductive({ "Box" => [sort(1), { "box" => pi(@fn, box) }] })
    field = proj("Box", 0, app(const("box"), @power))
    term = app(field, @big)
    assert @k.check(term, @n)
    assert @k.equal_terms?(@call, term)
    assert @k.equal_terms?(term, @call)
  end

  def test_lazy_delta_compares_alias_and_constructor_projections_in_both_directions
    box = const("LazyDeltaBox")
    @k.inductive({ "LazyDeltaBox" => [sort(1), { "LazyDeltaBox.mk" => pi(@n, box) }] })
    value = app(const("LazyDeltaBox.mk"), app(const("Nat.succ"), const("Nat.zero")))
    @k.definition("lazyDeltaBoxA", box, value, hint: 1)
    @k.definition("lazyDeltaBoxB", box, value, hint: 2)
    from_a = proj("LazyDeltaBox", 0, const("lazyDeltaBoxA"))
    from_b = proj("LazyDeltaBox", 0, const("lazyDeltaBoxB"))
    direct = proj("LazyDeltaBox", 0, value)
    field = app(const("Nat.succ"), const("Nat.zero"))

    [[from_a, field], [field, from_a], [from_a, direct], [direct, from_b], [from_a, from_b]].each do |left, right|
      assert @k.kernel_is_def_eq?(left, right), "alias/constructor projection comparison"
    end
    refute @k.kernel_is_def_eq?(from_a, const("Nat.zero"))
  end

  def test_failed_argument_comparison_is_not_inequality
    ignore = @k.declare("ignore", @fn, lam(@n, nat(7)))
    assert @k.equal_terms?(app(ignore, nat(2)), app(ignore, nat(3)))
    refute @k.equal_terms?(app(@power, nat(2)), app(@power, nat(3)))
  end

  def test_opaque_hint_and_opaque_declaration
    slow = @k.declare("slow", @n, nat(1), hint: :opaque)
    hidden = @k.declare("hidden", @n, nat(1), opaque: true)
    assert @k.equal_terms?(slow, nat(1))
    refute @k.equal_terms?(hidden, nat(1))
    assert_raises(MiniLean::Error) { @k.declare("bad", @n, nat(1), hint: -1) }
    assert_raises(MiniLean::Error) { @k.infer(const("bad")) }
  end
end
