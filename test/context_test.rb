# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class ContextTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
  end

  def test_nested_let_value_sees_only_previously_checked_definitions
    n = const("Nat")
    failing = bind(n, sort(0), var(0), name: "inside")
    term = bind(n, nat(7), bind(n, failing, var(0), name: "pending"), name: "ready")
    error = assert_raises(MiniLean::Error) { @k.kernel_check(term) }
    assert_equal :letTypeMismatch, error.kind
    assert_equal "inside", error.details.fetch(:name)
    assert_equal ["ready"], error.scope.entries.map(&:name)
  end

  def test_let_in_function_position_restores_outer_binding_for_argument
    n = const("Nat")
    fn = bind(sort(1), n, const("Nat.succ"), name: "inner")
    call = app(fn, var(0))
    assert_equal n, @k.kernel_check(bind(n, nat(0), call, name: "outer"))

    error = assert_raises(MiniLean::Error) do
      @k.kernel_check(bind(sort(1), n, call, name: "outer"))
    end
    assert_equal :appTypeMismatch, error.kind
    assert_equal ["outer"], error.scope.entries.map(&:name)
  end

  def test_error_inside_let_body_retains_both_bindings
    n = const("Nat")
    bad = app(const("Nat.succ"), var(0))
    inner = bind(sort(1), n, bad, name: "inner")
    outer = bind(n, nat(0), app(const("Nat.succ"), inner), name: "outer")
    error = assert_raises(MiniLean::Error) { @k.kernel_check(outer) }
    assert_equal :appTypeMismatch, error.kind
    assert_equal %w[outer inner], error.scope.entries.map(&:name)
  end

  def test_metadata_is_not_a_binding_or_a_reference
    annotation = [var(5), ["fvar", :marker]]
    term = ["mdata", annotation, nat(1)]
    assert_equal const("Nat"), @k.kernel_check(term)
    index = MiniLean::TermIndex.new
    refute index.has_local?(term)
    refute_equal index.id(term), index.id(["mdata", [], nat(1)])
    assert_raises(MiniLean::Error) { @k.kernel_check(["mdata", annotation, var(0)]) }
  end

  def test_alpha_comparison_preserves_names_in_metadata
    x, y = %w[x y].map { |name| lam(sort(1), var(0), name: name) }
    tagged = ->(data, body) { ["mdata", data, body] }
    left = tagged.call(x, x)
    renamed_body = tagged.call(x.dup, y)
    renamed_data = tagged.call(y, x)
    cache = MiniLean::ComparisonCache.new

    assert cache.alpha_equal?(left, renamed_body)
    refute cache.alpha_equal?(left, renamed_data)
    assert_equal MiniLean::Terms.structure(left), MiniLean::Terms.structure(renamed_body)
    refute_equal MiniLean::Terms.structure(left), MiniLean::Terms.structure(renamed_data)
    assert @k.equal_terms?(left, renamed_data)
  end

  def test_scoped_locals
    escaped = @k.assuming(sort(1)) do |a|
      @k.assuming(a) do |x|
        assert_equal a, @k.infer(x)
        assert_raises(MiniLean::Error) { @k.declare("leak", a, x) }
        x
      end
    end
    assert_raises(MiniLean::Error) { @k.infer(escaped) }
    @k.assuming(const("Nat"), nat(5)) do |x|
      assert_equal nat(5), @k.whnf(["mdata", "source", x])
    end
    assert_raises(MiniLean::Error) { @k.infer(["mvar", 0]) }
  end

  def test_unit_like
    one = const("One")
    @k.inductive({ "One" => [sort(1), { "unit" => one }] })
    x = @k.declare("x", one)
    y = @k.declare("y", one)
    assert @k.equal_terms?(x, y)
    refute @k.equal_terms?(x, nat(0))

    # 引数の比較に失敗しても、適用式の結果は同じ単元型に属する。
    f = @k.declare("toOne", pi(const("Nat"), one))
    assert @k.equal_terms?(app(f, nat(0)), app(f, nat(1)))
  end

  def test_recursor_level_count_in_both_reduction_paths
    n = const("Nat")
    step = lam(n, lam(n, var(0)))
    [false, true].each do |lean_nat|
      k = MiniLean::Checker.new(lean_nat: lean_nat)
      k.inductive({ "Nat" => [sort(1), { "Nat.zero" => n, "Nat.succ" => pi(n, n) }] })
      [[], [1], [1, 0]].each do |levels|
        rec = app(const("Nat.rec", *levels), lam(n, n), nat(9), step)
        term = app(rec, nat(0))
        assert_equal levels.size == 1 ? nat(9) : term, k.kernel_whnf(term)
      end
    end
  end

  def test_nat_recursor_exposes_one_constructor_and_keeps_the_recursive_call_lazy
    n = const("Nat")
    huge = 2**4096
    [false, true].each do |lean_nat|
      k = MiniLean::Checker.new(lean_nat: lean_nat)
      k.inductive({ "Nat" => [sort(1), { "Nat.zero" => n, "Nat.succ" => pi(n, n) }] })
      pred = app(const("Nat.rec", 1), lam(n, n), nat(0), lam(n, lam(n, var(1))))
      k.with_limits(max_heartbeats: 50) do
        assert_equal nat(huge - 1), k.whnf(app(pred, nat(huge)))
      end
      neutral = app(pred, var(0))
      assert_equal neutral, k.whnf(neutral, [n])
    end
  end

  def test_deep_metadata_preserves_limits_and_meaning
    left = 5000.times.reduce(nat(7)) { |body, _| ["mdata", "left", body] }
    right = 5000.times.reduce(nat(7)) { |body, _| ["mdata", "right", body] }
    assert_equal const("Nat"), @k.kernel_check(left)
    assert_equal nat(7), @k.kernel_whnf(left)
    assert @k.kernel_is_def_eq?(left, right)
    assert @k.kernel_is_def_eq?(left, nat(7))
    refute @k.kernel_is_def_eq?(left, nat(8))
    @k.with_limits(max_rec_depth: 1) do |budget|
      assert_raises(MiniLean::DepthExceeded) { @k.infer(left) }
      assert_equal 0, budget.depth
      assert_equal const("Nat"), @k.infer(nat(7))
    end
  end

  def test_deep_projection_chain
    loop_type = const("Loop")
    @k.inductive({ "Loop" => [sort(1), { "Loop.mk" => pi(loop_type, loop_type) }] })
    x = @k.declare("x", loop_type)
    chain = 5000.times.reduce(x) { |term, _| proj("Loop", 0, term) }
    assert_equal loop_type, @k.infer(chain)
    assert_same chain, @k.kernel_whnf(chain)
    invalid = proj("Loop", 1, chain)
    error = assert_raises(MiniLean::Error) { @k.infer(invalid) }
    assert_equal :invalidProj, error.kind
    assert_same chain, error.details[:term]
  end

  def test_proof_structure_eta
    truth = @k.declare("Truth", sort(0))
    box = const("ProofBox")
    @k.inductive({ "ProofBox" => [sort(0), { "box" => pi(truth, box) }] })
    proof = @k.declare("proof", box)
    n = const("Nat")
    term = app(const("ProofBox.rec", 1), lam(box, n), lam(truth, nat(9)), proof)
    assert @k.check(term, n)
    assert_equal nat(9), @k.kernel_whnf(term)
  end

  def test_k_rule
    p = const("OnlyZero")
    @k.inductive({ "OnlyZero" => [pi(const("Nat"), sort(0)), { "base" => app(p, nat(0)) }] })
    motive = lambda_of(const("Nat")) { |n| lam(app(p, n), const("Nat")) }
    rec = app(const("OnlyZero.rec", 1), motive, nat(9))
    h = @k.declare("h", app(p, nat(0)))
    assert @k.check(app(rec, nat(0), h), const("Nat"))
    assert_equal nat(9), @k.whnf(app(rec, nat(0), h))
    impossible = @k.declare("impossible", app(p, nat(1)))
    stuck = app(rec, nat(1), impossible)
    assert_equal stuck, @k.whnf(stuck)
    # 弱頭簡約だけを呼ぶ場合、型が合わない入力でも証明側の添字を使う。
    assert_equal nat(9), @k.kernel_whnf(app(rec, nat(1), h))
    mismatch = app(rec, nat(0), impossible)
    assert_equal mismatch, @k.kernel_whnf(mismatch)
    assert_raises(MiniLean::Error) { @k.infer(mismatch) }
  end
end
