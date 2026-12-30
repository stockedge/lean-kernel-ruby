# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class DeltaHeartbeatTest < Minitest::Test
  include MiniLean::Terms

  def add(env, member, max_heartbeats: 500)
    Thread.new do
      Thread.current.report_on_exception = false
      env.add_decl_core(:mutual, max_heartbeats: max_heartbeats, members: [member])
    end.value
  end

  def partial_loop
    add(MiniLean::Prelude.new,
        { name: "Loop", safety: :partial, type: sort(1), value: const("Loop") })
  end

  def test_explicit_heartbeat_turns_cycle_detection_into_timeout
    env = partial_loop
    error = assert_raises(MiniLean::HeartbeatExceeded) do
      add(env, { name: "UseLoop", safety: :partial,
                 type: const("Loop"), value: const("Nat.zero") })
    end
    assert_equal :deterministicTimeout, error.kind
  end

  def test_unlimited_reduction_keeps_early_cycle_detection
    env = partial_loop
    error = assert_raises(MiniLean::DepthExceeded) { env.kernel_whnf(const("Loop")) }
    assert_equal :deepRecursion, error.kind
  end

  def test_finite_alias_still_checks_successfully
    env = add(MiniLean::Prelude.new,
              { name: "Alias", safety: :partial, type: sort(1), value: const("Nat") })
    env = add(env, { name: "UseAlias", safety: :partial,
                     type: const("Alias"), value: const("Nat.zero") })
    assert_equal const("Nat.zero"), env.kernel_whnf(const("UseAlias"))
  end

  def test_usize_max_is_not_a_terminating_heartbeat_budget
    assert MiniLean::Budget.new(0, MiniLean::Budget::USIZE_MAX - 1, nil).heartbeat_limited?
    refute MiniLean::Budget.new(0, MiniLean::Budget::USIZE_MAX, nil).heartbeat_limited?
    env = partial_loop
    error = assert_raises(MiniLean::DepthExceeded) do
      env.with_limits(max_heartbeats: MiniLean::Budget::USIZE_MAX) do
        env.kernel_whnf(const("Loop"))
      end
    end
    assert_equal :deepRecursion, error.kind
  end
end
