# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class LevelBudgetTest < Minitest::Test
  include MiniLean::Terms

  def setup
    @kernel = MiniLean::Checker.new
    @kernel.polymorphic("Budgeted", [:u], sort([:succ, :u]))
  end

  def test_sort_defeq_charges_only_the_outer_kernel_system_check
    counter = MiniLean::Budget::Counter.new(0)
    result = @kernel.with_limits(max_heartbeats: 1, counter: counter) do
      @kernel.kernel_is_def_eq?(sort([:max, :u, 0]), sort(:u))
    end

    assert result
    assert_equal 1, counter.total
  end

  def test_constant_universe_defeq_has_no_extra_level_heartbeat_charge
    counter = MiniLean::Budget::Counter.new(0)
    result = @kernel.with_limits(max_heartbeats: 5, counter: counter) do
      @kernel.kernel_is_def_eq?(const("Budgeted", [:max, :u, 0]), const("Budgeted", :u))
    end

    assert result
    assert_equal 5, counter.total
  end

  def test_a_second_level_defeq_exhausts_the_outer_kernel_heartbeat
    @kernel.with_limits(max_heartbeats: 1) do
      assert @kernel.kernel_is_def_eq?(sort([:max, :u, 0]), sort(:u))
      assert_raises(MiniLean::HeartbeatExceeded) do
        @kernel.kernel_is_def_eq?(const("Budgeted", [:max, :u, 0]), const("Budgeted", :u))
      end
    end
  end

  def test_level_equivalence_still_runs_check_system_memory_check
    memory_counter = MiniLean::Budget::MemoryCounter.new(199)
    error = assert_raises(MiniLean::ExcessiveMemory) do
      @kernel.with_limits(max_memory: 1, memory_counter: memory_counter,
                          memory_usage: -> { [1, 1] }) do |budget|
        MiniLean::Levels.equal?([:max, :u, 0], :u, budget: budget)
      end
    end

    assert_equal "excessive memory consumption detected", error.message
    assert_equal 0, memory_counter.checks
  end

  def test_level_equivalence_does_not_check_heartbeat_or_cancellation
    counter = MiniLean::Budget::Counter.new(5)
    budget = MiniLean::Budget.new(0, 1, -> { true }, counter: counter)

    assert MiniLean::Levels.equal?(:u, :u, budget: budget)
    assert_equal 5, counter.total
    assert_equal 0, budget.steps
  end
end
