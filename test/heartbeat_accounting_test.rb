# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"
require_relative "../lib/budgeted_expr_equality"

class HeartbeatAccountingTest < Minitest::Test
  def test_budgeted_equality_flushes_consumed_units_even_when_unequal
    counter = MiniLean::Budget::Counter.new(9)
    left = ["lam", ["sort", 0], ["var", 0], "x", "default"]
    right = ["lam", ["sort", 0], ["var", 0], "y", "default"]

    result = MiniLean::BudgetedExprEquality.new(1, compare_binder_info: true,
                                                 heartbeat_counter: counter).compare(left, right)

    assert_equal :false, result
    assert_equal 10, counter.total
  end

  def test_hash_mismatch_and_unconsumed_exhaustion_do_not_add_heartbeats
    counter = MiniLean::Budget::Counter.new(4)
    left = ["app", ["const", "f", []], ["const", "A", []]]
    right = ["app", ["const", "f", []], ["const", "B", []]]

    assert_equal :false, MiniLean::BudgetedExprEquality.new(0, compare_binder_info: true,
                                                             heartbeat_counter: counter).compare(left, right)
    assert_equal :exhausted, MiniLean::BudgetedExprEquality.new(0, compare_binder_info: true,
                                                                 heartbeat_counter: counter).compare(
                                                                   ["lam", ["sort", 0], ["var", 0]],
                                                                   ["lam", ["sort", 0], ["var", 0]]
                                                                 )
    assert_equal 4, counter.total
  end

  def test_expr_heartbeat_counter_is_independent_from_check_heartbeat_counter
    expr_counter = MiniLean::Budget::Counter.new(0)
    kernel_counter = MiniLean::Budget::Counter.new(0)
    left = ["lam", ["sort", 0], ["var", 0], "x", "default"]
    right = ["lam", ["sort", 0], ["var", 0], "y", "default"]
    MiniLean::BudgetedExprEquality.new(1, compare_binder_info: true,
                                       heartbeat_counter: expr_counter).compare(left, right)

    assert_equal 1, expr_counter.total
    budget = MiniLean::Budget.new(0, 1, nil, counter: kernel_counter)
    budget.tick
    assert_equal 1, kernel_counter.total
    assert_equal 1, expr_counter.total
  end

  def test_public_budgeted_equality_updates_the_thread_counter
    count = Thread.new do
      left = ["lam", ["sort", 0], ["var", 0], "x", "default"]
      right = ["lam", ["sort", 0], ["var", 0], "y", "default"]
      before = MiniLean::Budget.explicit_counter.total
      MiniLean::Terms.expr_equal_budgeted(left, right, 1)
      MiniLean::Budget.explicit_counter.total - before
    end.value

    assert_equal 1, count
  end

  def test_public_structural_equality_charges_only_visited_composite_pairs
    observed = Thread.new do
      left = ["lam", ["sort", 0], ["var", 0], "x", "default"]
      right = ["lam", ["sort", 0], ["var", 0], "y", "default"]
      before = MiniLean::Budget.explicit_counter.total
      refute MiniLean::Terms.expr_equal?(left, right)
      strict_charge = MiniLean::Budget.explicit_counter.total - before

      before = MiniLean::Budget.explicit_counter.total
      assert MiniLean::Terms.expr_eqv?(left, right)
      alpha_charge = MiniLean::Budget.explicit_counter.total - before

      before = MiniLean::Budget.explicit_counter.total
      refute MiniLean::Terms.expr_equal?(["const", "A", []], ["const", "B", []])
      hash_mismatch_charge = MiniLean::Budget.explicit_counter.total - before
      [strict_charge, alpha_charge, hash_mismatch_charge]
    end.value

    assert_equal [1, 1, 0], observed
  end

  def test_public_structural_equality_uses_syntax_struct_eq_in_metadata
    syntax = ->(info) { { "ofSyntax" => { "v" => { "atom" => { "info" => info, "val" => "x" } } } } }
    left = ["mdata", [["syntax", syntax.call("none")]], ["sort", 0]]
    right = ["mdata", [["syntax", syntax.call(
      { "synthetic" => { "canonical" => true, "pos" => { "byteIdx" => 3 }, "endPos" => { "byteIdx" => 4 } } })]],
      ["sort", 0]]

    before = MiniLean::Budget.explicit_counter.total
    assert MiniLean::Terms.expr_equal?(left, right)
    assert_equal 1, MiniLean::Budget.explicit_counter.total - before
  end

  def test_structural_charge_count_is_iterative_for_deep_terms
    depth = 2_000
    leaf = ["const", "f", []]
    left = right = leaf
    depth.times do
      left = ["app", leaf, left]
      right = ["app", leaf, right]
    end
    charge = Thread.new do
      before = MiniLean::Budget.explicit_counter.total
      assert MiniLean::Terms.expr_equal?(left, right)
      MiniLean::Budget.explicit_counter.total - before
    end.value

    assert_equal depth, charge
  end
end
