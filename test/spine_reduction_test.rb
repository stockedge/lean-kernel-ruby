# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../tools/bare_nat_probe"

class SpineReductionTest < Minitest::Test
  include MiniLean::Terms

  def test_literal_projection_checks_index_and_name_before_declaration
    assert_equal ["BAREPROJ nat missing Nat", "BAREPROJ str missing String",
                  "BAREPROJ other invalidProj", "BAREPROJ max missing Nat",
                  "BAREPROJ large invalidProj"], BareNatProbe.projection_rows
    error = assert_raises(MiniLean::Error) { @kernel.kernel_check(proj("Nat", 0, nat(0))) }
    assert_equal :invalidProj, error.kind
  end

  def setup
    @kernel = MiniLean::Checker.new(lean_nat: true)
    @nat = const("Nat")
    @kernel.polymorphic("Nat", [], sort(1))
    @kernel.polymorphic("Nat.succ", [], pi(@nat, @nat))
    @binary = pi(@nat, pi(@nat, @nat))
    @kernel.polymorphic("Nat.add", [], @binary)
  end

  def test_distinct_recursors_share_a_branch_but_only_identical_calls_reuse_whnf
    bit = const("Bit")
    on = const("on")
    @kernel.inductive({ "Bit" => [sort(1), { "off" => bit, "on" => bit }] })
    @kernel.definition("aliasOn", bit, on)
    @kernel.definition("inner", pi(@nat, @nat), lam(@nat, var(0)))
    branch = app(const("inner"), nat(3))
    choose = app(const("Bit.rec", 1), lam(bit, @nat), nat(0), branch)

    @kernel.enable_diagnostics
    @kernel.send(:collect_unfolds) do
      @kernel.send(:with_comparisons) do
        [on, const("aliasOn"), on].each do |major|
          assert_equal nat(3), @kernel.whnf(app(choose, major))
        end
      end
    end
    assert_equal({ "Bit.rec" => 2, "inner" => 2, "aliasOn" => 1 }, @kernel.unfold_counts)
  end

  def test_cheap_projection_cannot_hide_a_field_from_full_reduction
    box = const("Box")
    @kernel.inductive({ "Box" => [sort(1), { "Box.mk" => pi(@nat, box) }] })
    value = app(const("Box.mk"), nat(7))
    @kernel.definition("seven", box, value)
    hidden = proj("Box", 0, const("seven"))
    visible = proj("Box", 0, value)

    @kernel.send(:with_comparisons) do
      assert_equal nat(7), @kernel.send(:core_child, visible, [], true)
      assert_equal hidden, @kernel.send(:core_child, hidden, [], true)
      assert_equal nat(7), @kernel.whnf(hidden)
      assert_equal nat(7), @kernel.send(:core_child, hidden, [], true)
    end
  end

  def test_builtin_arithmetic_does_not_require_a_declaration
    rows = BareNatProbe.bare_rows
    assert_includes rows, "HEAD Nat.mul 0 12"
    assert_equal 15, rows.count { |row| row.end_with?(" 1 stuck") }
    bare = MiniLean::Checker.new(lean_nat: true)
    error = assert_raises(MiniLean::Error) { bare.infer(app(const("Nat.mul"), nat(6), nat(2))) }
    assert_equal :unknownConstant, error.kind
  end

  def test_default_checker_rejects_proofs_using_an_undeclared_addition_rule
    assert_equal ["CLAIM openZero mismatch", "CLAIM openSucc mismatch",
                  "CLAIM closed ok", "CLAIM wrong mismatch"], BareNatProbe.claim_rows
  end

  def test_opaque_addition_cannot_use_the_textbook_recursion_rule
    assert_equal ["AXIOM x stuck", "AXIOM 6 8", "AXIOM equal false"], BareNatProbe.axiom_rows
    assert_equal ["NATREC literal stuck", "NATREC explicit 7", "NATREC ctor 7"], BareNatProbe.recursor_rows
  end

  def test_large_offset_on_an_open_term
    # この再帰規則は教材用 Prelude が提供する。
    kernel = MiniLean::Prelude.new
    amount = 2**32 + 32
    kernel.assuming(@nat) do |x|
      sum = app(const("Nat.add"), x, nat(amount))
      expected = app(const("Nat.succ"), app(const("Nat.add"), x, nat(amount - 1)))
      kernel.with_limits(max_heartbeats: 100) do
        assert_equal expected, kernel.whnf(sum)
        assert kernel.check(sum, @nat)
      end
    end
  end

  def test_deep_successors_do_not_restart_parent_reductions
    [11, 12, 13, 64, 65, 128, 1024].each do |size|
      term = size.times.reduce(nat(0)) { |arg, _| app(const("Nat.succ"), arg) }
      @kernel.with_limits(max_heartbeats: 2 * size) do |budget|
        assert_equal nat(size), @kernel.whnf(term)
        assert_equal 2 * size, budget.steps
        assert_equal 0, budget.depth
      end
    end
  end

  def test_nested_reduction_preserves_limits_and_unwinds_after_failure
    term = 65.times.reduce(nat(0)) { |arg, _| app(const("Nat.succ"), arg) }
    @kernel.with_limits(max_rec_depth: 4) do |budget|
      assert_raises(MiniLean::DepthExceeded) { @kernel.whnf(term) }
      assert_equal 0, budget.depth
    end
    @kernel.with_limits(max_heartbeats: 129) do |budget|
      assert_raises(MiniLean::HeartbeatExceeded) { @kernel.whnf(term) }
      assert_equal 0, budget.depth
    end
    assert_equal nat(65), @kernel.whnf(term)
  end

  def test_function_projection_keeps_both_arguments
    record = const("Operation")
    @kernel.inductive({ "Operation" => [sort(1), { "Operation.mk" => pi(@binary, record) }] })
    value = app(const("Operation.mk"), const("Nat.add"))
    call = app(proj("Operation", 0, value), nat(2**32), nat(32))
    assert_equal @nat, @kernel.infer(call)
    assert_equal nat(2**32 + 32), @kernel.whnf(call)
  end

  def test_recursive_projection_stops_when_the_same_field_returns
    cell = const("Cell")
    @kernel.inductive({ "Cell" => [sort(1), { "Cell.mk" => pi(@nat, cell) }] })
    field = proj("Cell", 0, const("loopCell"))
    @kernel.definition("loopCell", cell, app(const("Cell.mk"), field), safety: :unsafe)
    @kernel.with_limits(max_heartbeats: 100) do
      assert_raises(MiniLean::DepthExceeded) { @kernel.kernel_whnf(field) }
    end
  end

  def test_nested_recursor_rules_share_the_reduction_stack
    bit = const("Bit")
    off, on = const("off"), const("on")
    @kernel.inductive({ "Bit" => [sort(1), { "off" => bit, "on" => bit }] })
    flip = app(const("Bit.rec", 1), lam(bit, bit), on, off)
    nested = 257.times.reduce(off) { |arg, _| app(flip, arg) }
    assert_equal on, @kernel.whnf(nested)
  end

  def test_public_inference_still_rejects_an_invalid_argument
    invalid = app(const("Nat.add"), nat(1), sort(0))
    error = assert_raises(MiniLean::Error) { @kernel.check(invalid, @nat) }
    assert_equal :appTypeMismatch, error.kind
  end

  def test_reduction_cache_separates_local_definitions
    cache = MiniLean::ComparisonCache.new
    call = app(const("Nat.succ"), var(0))
    one = MiniLean::Context::LocalDefinition.new(@nat, nat(1))
    two = MiniLean::Context::LocalDefinition.new(@nat, nat(2))
    context = [one]
    assert_equal nat(2), cache.reduced_head(call, context) { nat(2) }
    assert_equal nat(2), cache.reduced_head(call, context) { flunk }
    called = false
    cache.reduced_head(call, context.dup) { called = true; nat(2) }
    assert called
    assert_equal nat(3), cache.reduced_head(call, [two]) { nat(3) }
  end
end
