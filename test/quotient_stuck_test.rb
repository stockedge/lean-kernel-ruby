# frozen_string_literal: true

require "minitest/autorun"
require_relative "../tools/quotient_probe"

class QuotientStuckTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @k = QuotientProbe.prepare("valid")
    @k.install_quotient(include_sound: false)
    @n = const("Nat")
    @z = nat(0)
    @mk = app(const("Quot.mk", 1), @n, const("Eq"), @z)
    @lift = app(const("Quot.lift", 1, 1), @n, const("Eq"), @n, lam(@n, var(0)), @z)
    @ind = app(const("Quot.ind", 1), @n, const("Eq"), lam(@n, var(0)), lam(@n, var(0)))
  end

  def test_lift_and_ind_pass_whnf_major_to_callback_and_forward_its_result
    sentinel = const("Probe.sentinel")
    [app(@lift, @mk), app(@ind, @mk)].each do |term|
      seen = []
      result = @k.quot_is_stuck(term, is_stuck: ->(major) { seen << major; sentinel }) do
        flunk "keyword callback has precedence over the block"
      end
      assert_equal [@mk], seen
      assert_equal sentinel, result
    end
  end

  def test_missing_major_and_non_recursor_do_not_call_whnf_or_callback
    called = false
    spy_whnf = ->(_major) { called = true; raise "should not WHNF" }
    callback = ->(_major) { called = true; raise "should not invoke callback" }
    assert_nil @k.quotient_is_stuck(@lift, whnf: spy_whnf, is_stuck: callback)
    assert_nil @k.quotient_is_stuck(app(const("Nat.succ"), @z), whnf: spy_whnf, is_stuck: callback)
    refute called
  end

  def test_explicit_whnf_callback_gets_only_the_major_argument
    received = []
    @k.quotient_is_stuck(
      app(@lift, @mk), ["ctx"],
      whnf: ->(major) { received << major; major },
      is_stuck: ->(major) { major }
    )
    assert_equal [@mk], received
  end

  def test_callback_must_be_callable
    assert_raises(ArgumentError) { @k.quotient_is_stuck(app(@lift, @mk), is_stuck: Object.new) }
  end

  def test_kernel_whnf_reduces_lift_and_ind_and_preserves_extra_arguments
    assert_equal @z, @k.kernel_whnf(app(@lift, @mk))
    assert_equal app(@z, @z), @k.kernel_whnf(app(@lift, @mk, @z))
    assert_equal @z, @k.kernel_whnf(app(@ind, @mk))
    assert_equal app(@z, @z), @k.kernel_whnf(app(@ind, @mk, @z))
  end

  def test_kernel_whnf_does_not_reduce_partial_or_overapplied_mk
    partial = app(const("Quot.mk", 1), @n)
    over = app(@mk, @z)
    assert_equal partial, @k.kernel_whnf(partial)
    assert_equal over, @k.kernel_whnf(over)
  end

  def test_imported_alias_major_is_unfolded_before_quotient_reduction
    k = QuotientProbe.prepare("valid")
    k.install_quotient(include_sound: false)
    relation = lam(@n, lam(@n, const("True")))
    quotient_type = app(const("Quot", 1), @n, relation)
    mk = app(const("Quot.mk", 1), @n, relation, @z)
    k = k.add_decl_without_checking(
      :definition, name: "QuotStuckAlias", type: quotient_type, value: mk, hint: 1
    )
    lift = app(const("Quot.lift", 1, 1), @n, relation, @n, lam(@n, var(0)), @z)

    assert_equal @z, k.kernel_whnf(app(lift, const("QuotStuckAlias")))
  end
end
