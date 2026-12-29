# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../tools/regular_probe"

class CheckerTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = MiniLean::Prelude.new
    @n = const("Nat")
    @id = lam(sort(1), lam(var(0), var(0)))
  end

  def rejects(&block)
    assert_raises(MiniLean::Error, &block)
  end

  def test_universes
    assert_equal sort(3), @k.infer(sort(2))
    assert_equal sort(3), @k.infer(pi(sort(2), @n))
    # ∀ P : Prop, P 自身も命題
    assert_equal sort(0), @k.infer(pi(sort(0), var(0)))
    rejects { @k.check(sort(0), sort(2)) }
  end

  def test_dependent_identity
    assert_equal pi(sort(1), pi(var(0), var(1))), @k.infer(@id)
    call = app(@id, @n, nat(7))
    assert_equal @n, @k.infer(call)
    assert_equal nat(7), @k.whnf(call)
    rejects { @k.infer(app(@id, @n, @n)) }
  end

  def test_capture_avoidance
    # (λ x. λ y. x) z → λ y. z
    assert_equal lam(@n, var(1)), substitute(lam(@n, var(1)), var(0))
    assert_equal var(0), substitute(var(1), nat(3))
    assert_equal @id, shift(@id, 2)
  end

  def test_let_and_unfolding
    body = bind(sort(1), @n, lam(var(0), var(0)))
    key = @k.declare("idNat", pi(@n, @n), body)
    assert_equal nat(8), @k.whnf(app(key, nat(8)))
    rejects { @k.declare("idNat", @n, nat(3)) }
    rejects { @k.infer(bind(@n, @n, nat(1))) }
  end

  def test_invalid_terms_and_atomic_registration
    [var(-1), var(0), sort(-1), nat(-1), const("missing"), app(nat(0), nat(2)),
     lam(nat(1), var(0)), pi(@n, nat(3)), ["unknown"]].each do |term|
      rejects { @k.infer(term) }
    end
    rejects { @k.declare("broken", @n, @n) }
    rejects { @k.infer(const("broken")) }
    rejects { @k.declare("cycle", @n, const("cycle")) }
  end

  def test_proof_irrelevance
    p = @k.declare("P", sort(0))
    q = @k.declare("Q", sort(0))
    h = @k.declare("h", p)
    assert @k.equal_terms?(h, @k.declare("other", p))
    refute @k.equal_terms?(h, @k.declare("unrelated", q))
    refute @k.equal_terms?(p, q)
    rejects { @k.check(h, q) }
  end

  def test_eta
    f = @k.declare("f", pi(@n, @n))
    expanded = lam(@n, app(f, var(0)))
    assert @k.equal_terms?(expanded, f)
    assert @k.equal_terms?(f, expanded)
    refute @k.equal_terms?(f, lam(@n, app(f, nat(0))))
  end

  def test_record_eta_compares_deeply_dependent_parameters
    assert_equal %w[type forward reverse].map { |label| "TAGCHAIN 1024 #{label} true" },
                 RegularProbe.tag_cases([1024])
  end

  def test_proof_irrelevance_follows_deep_dependent_propositions
    assert_equal [
      "PROOFCHAIN 1024 type true",
      "PROOFCHAIN 1024 forward true",
      "PROOFCHAIN 1024 reverse true",
      "PROOFCHAIN 1024 same 64 depth",
      "PROOFCHAIN 1024 same 65 ok",
      "PROOFCHAIN 1024 other 64 depth",
      "PROOFCHAIN 1024 other 65 mismatch"
    ], RegularProbe.proof_cases([1024])
  end

  def test_alternating_application_and_lambda_do_not_exhaust_the_ruby_stack
    observe = @k.declare("observe", pi(pi(@n, @n), @n))
    wrap = ->(leaf) { 1024.times.reduce(leaf) { |body, _| app(observe, lam(@n, body)) } }
    left = wrap.call(nat(0))
    assert @k.kernel_is_def_eq?(left, wrap.call(const("Nat.zero")))
    refute @k.kernel_is_def_eq?(left, wrap.call(nat(1)))
  end

  def test_eta_expansion_shares_limits_across_fibers
    count = 64
    fn = @k.declare("etaFn", count.times.reduce(@n) { |type, _| pi(@n, type) })
    args = count.times.map { |i| var(count - i - 1) }
    expanded = count.times.reduce(app(fn, *args)) { |body, _| lam(@n, body) }
    assert_raises(MiniLean::DepthExceeded) do
      @k.with_limits(max_rec_depth: 3) { @k.kernel_is_def_eq?(fn, expanded) }
    end
    @k.with_limits(max_rec_depth: 32) do |budget|
      assert @k.kernel_is_def_eq?(fn, expanded)
      assert_equal 0, budget.depth
      assert_operator budget.steps, :>, count
    end
  end

  def test_record_eta_resumes_at_the_second_field_after_deep_comparisons
    # Layer α は中身 α と番号 Nat を持つ。外側の番号は最後に比較される。
    layer = const("Layer")
    ctor = pi(sort(1), pi(var(0), pi(@n, app(layer, var(2)))))
    @k.inductive({ "Layer" => [pi(sort(1), sort(1)), { "Layer.mk" => ctor }] }, parameters: 1)
    types = [@n]
    512.times { types << app(layer, types.last) }
    original = @k.declare("layers", types.pop)
    inner = original
    numbers = types.map do
      number = proj("Layer", 1, inner)
      inner = proj("Layer", 0, inner)
      number
    end
    rebuilt = types.reduce(inner) { |value, type| app(const("Layer.mk"), type, value, numbers.pop) }
    assert @k.kernel_is_def_eq?(original, rebuilt)
    wrong_number = app(rebuilt[1], nat(0))
    refute @k.kernel_is_def_eq?(original, wrong_number)
  end

  def test_eta_keeps_the_outer_function_under_dependent_binders
    # f : {A : Type} → A → A。内側の x を導入した後は f が #2 になる。
    type = pi(sort(1), pi(var(0), var(1)), name: "A", info: :implicit)
    expanded = lam(sort(1), lam(var(0), app(var(2), var(1), var(0))))
    assert @k.equal_terms?(var(0), expanded, [type])
    assert @k.equal_terms?(expanded, var(0), [type])
    refute @k.equal_terms?(var(0), @id, [type])
  end

  def test_nat_recursion
    # double 3 = 6
    step = lam(@n, lam(@n, app(const("Nat.add"), var(0), nat(2))))
    double = app(const("Nat.rec", 1), lam(@n, @n), nat(0), step)
    assert @k.check(double, pi(@n, @n))
    assert_equal nat(0), @k.whnf(app(double, nat(0)))
    assert_equal nat(6), @k.whnf(app(double, nat(3)))
    rejects { @k.infer(app(double, @n)) }
  end

  def test_false_equality
    refl = app(const("Eq.refl", 1), @n, nat(2))
    goal = app(const("Eq", 1), @n, nat(2), nat(3))
    rejects { @k.declare("falseProof", goal, refl) }
  end
end
