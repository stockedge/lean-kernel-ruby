# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class ResourceMemoryTest < Minitest::Test
  def test_memory_is_sampled_every_200_system_checks
    samples = 0
    checks = MiniLean::Budget::MemoryCounter.new(198)
    budget = MiniLean::Budget.new(0, 0, nil, max_memory: 100,
                                  memory_usage: -> { samples += 1; [50, 50] },
                                  memory_counter: checks)
    budget.tick
    assert_equal 0, samples
    budget.tick
    assert_equal 1, samples
    assert_equal 0, checks.checks
  end

  def test_memory_check_precedes_cancellation_and_heartbeat
    samples = 0
    cancels = 0
    checks = MiniLean::Budget::MemoryCounter.new(199)
    heartbeat = MiniLean::Budget::Counter.new(0)
    budget = MiniLean::Budget.new(0, 1, -> { cancels += 1; true }, counter: heartbeat,
                                  max_memory: 100,
                                  memory_usage: -> { samples += 1; [100, 100] },
                                  memory_counter: checks)

    error = assert_raises(MiniLean::ExcessiveMemory) { budget.tick }
    assert_equal :excessiveMemory, error.kind
    assert_equal 1, samples
    assert_equal 0, cancels
    assert_equal 0, heartbeat.total
    assert_equal 0, budget.steps
    assert_equal 0, checks.checks
  end

  def test_cancellation_precedes_heartbeat_increment
    heartbeat = MiniLean::Budget::Counter.new(0)
    budget = MiniLean::Budget.new(0, 1, -> { true }, counter: heartbeat)
    assert_raises(MiniLean::Interrupted) { budget.tick }
    assert_equal 0, heartbeat.total
    assert_equal 0, budget.steps
  end

  def test_peak_and_current_rss_follow_kernel_boundary
    samples = [[99, 100], [100, 99], [0, 0], [100, 100]]
    budget_counter = MiniLean::Budget::MemoryCounter.new(199)
    usage = -> { samples.shift }
    budget = MiniLean::Budget.new(0, 0, nil, max_memory: 100,
                                  memory_usage: usage, memory_counter: budget_counter)
    3.times do
      budget.tick
      budget_counter.checks = 199
    end
    assert_raises(MiniLean::ExcessiveMemory) { budget.tick }
  end

  def test_zero_and_usize_wrapped_memory_limits_are_unlimited
    samples = 0
    [0, MiniLean::Budget::USIZE_MAX + 1].each do |limit|
      budget = MiniLean::Budget.new(0, 0, nil, max_memory: limit,
                                    memory_usage: -> { samples += 1; [100, 100] },
                                    memory_counter: MiniLean::Budget::MemoryCounter.new(199))
      budget.tick
    end
    assert_equal 0, samples
  end

  def test_default_memory_sampler_reads_process_rss
    peak, current = MiniLean::ProcessMemory.sample
    assert_operator peak, :>, 0
    assert_operator current, :>, 0
    assert_operator peak, :>=, current
  end

  def test_declaration_entry_passes_memory_budget_into_kernel_check
    checker = MiniLean::Checker.new
    error = assert_raises(MiniLean::ExcessiveMemory) do
      checker.add_decl_core(:axiom, name: "MemoryDecl", type: ["sort", 0], max_memory: 1,
                            memory_usage: -> { [1, 1] },
                            memory_counter: MiniLean::Budget::MemoryCounter.new(199))
    end
    assert_equal :excessiveMemory, error.kind
  end

  def test_diagnostic_query_keeps_outer_memory_budget
    checker = MiniLean::Checker.new
    checker.declare("MemoryType", ["sort", 1])
    error = assert_raises(MiniLean::ExcessiveMemory) do
      checker.with_limits(max_memory: 1, memory_usage: -> { [1, 1] },
                          memory_counter: MiniLean::Budget::MemoryCounter.new(199)) do
        checker.kernel_check(["const", "MemoryType", []])
      end
    end
    assert_equal :excessiveMemory, error.kind
  end
end
