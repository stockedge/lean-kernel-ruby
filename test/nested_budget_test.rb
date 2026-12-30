# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class NestedBudgetTest < Minitest::Test
  def test_nested_heartbeat_threshold_shares_cumulative_counter
    checker = MiniLean::Prelude.new

    checker.with_limits(max_heartbeats: 3) do |outer|
      outer.tick
      assert_equal 1, outer.counter.total

      assert_raises(MiniLean::HeartbeatExceeded) do
        checker.with_limits(max_heartbeats: 1) do |inner|
          assert_same outer.counter, inner.counter
          inner.tick
        end
      end

      assert_equal 2, outer.counter.total
      outer.tick
      assert_equal 3, outer.counter.total
      assert_raises(MiniLean::HeartbeatExceeded) { outer.tick }
      assert_equal 4, outer.counter.total
    end
  end

  def test_nested_depth_scope_resets_depth_but_preserves_heartbeat_count
    checker = MiniLean::Prelude.new
    checker.with_limits(max_rec_depth: 1, max_heartbeats: 10) do |outer|
      outer.enter
      checker.with_limits(max_rec_depth: 1, max_heartbeats: 10) do |inner|
        assert_same outer.counter, inner.counter
        assert_equal 0, inner.depth
        inner.enter
      end

      assert_equal 1, outer.depth
      assert_equal 2, outer.counter.total
      outer.restore(0)
    end
  end
end
