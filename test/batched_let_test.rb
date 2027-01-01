# frozen_string_literal: true

require "minitest/autorun"
require_relative "../lib/prelude"

class BatchedLetTest < Minitest::Test
  include MiniLean::Terms

  class ReferenceChecker < MiniLean::Checker
    private

    # The pre-batching implementation, retained here as a differential oracle.
    def core_lets(term, ctx, cheap_rec, cheap_proj)
      depth = @budget&.depth
      pending = []
      while term.first == "let"
        cached = @comparisons.core_head(term, ctx, cheap_proj, cheap_rec: cheap_rec)
        break if cached

        pending << term unless cheap_rec || cheap_proj
        @budget&.enter
        term = substitute(term[3], term[2])
      end
      result = cached || core_step(term, ctx, cheap_rec: cheap_rec, cheap_proj: cheap_proj)
      pending.reverse_each { |entry| @comparisons.core_head(entry, ctx, false) { result } }
      result
    ensure
      @budget.restore(depth) if depth
    end
  end

  class WalkCountingChecker < MiniLean::Checker
    attr_reader :substitution_walk_estimate

    def initialize(**options)
      @substitution_walk_estimate = 0
      super
    end

    private

    def map_vars(root, *args, &block)
      @substitution_walk_estimate += node_count(root)
      super
    end

    def node_count(root)
      count = 0
      stack = [root]
      until stack.empty?
        item = stack.pop
        count += 1
        stack.concat(item) if item.is_a?(Array)
      end
      count
    end
  end

  class StepwiseWalkCountingChecker < WalkCountingChecker
    private

    def core_lets(term, ctx, cheap_rec, cheap_proj)
      depth = @budget&.depth
      pending = []
      while term.first == "let"
        cached = @comparisons.core_head(term, ctx, cheap_proj, cheap_rec: cheap_rec)
        break if cached

        pending << term unless cheap_rec || cheap_proj
        @budget&.enter
        term = substitute(term[3], term[2])
      end
      result = cached || core_step(term, ctx, cheap_rec: cheap_rec, cheap_proj: cheap_proj)
      pending.reverse_each { |entry| @comparisons.core_head(entry, ctx, false) { result } }
      result
    ensure
      @budget.restore(depth) if depth
    end
  end

  def test_long_chain_matches_stepwise_reduction_and_small_chain_path
    [1, 2, 4, 5, 9].each do |length|
      term = chain_values(Array.new(length) { |index| nat(index + 1) }, var(0))
      expected = ReferenceChecker.new(lean_nat: false).kernel_whnf_core(term)
      actual = MiniLean::Checker.new(lean_nat: false).kernel_whnf_core(term)
      assert_equal expected, actual, "chain length #{length}"
    end
  end

  def test_batching_reduces_substitution_walks_for_large_body
    body = app(const("opaque"), *Array.new(180) { |index| app(const("arg#{index}"), nat(index)) })
    term = chain_values(Array.new(12) { |index| nat(index + 1) }, body)
    reference = StepwiseWalkCountingChecker.new
    batched = WalkCountingChecker.new

    expected = reference.kernel_whnf_core(term)
    actual = batched.kernel_whnf_core(term)

    assert_equal expected, actual
    assert_operator batched.substitution_walk_estimate, :<, reference.substitution_walk_estimate
    puts "batched let substitution walk estimate: #{batched.substitution_walk_estimate}; stepwise: #{reference.substitution_walk_estimate}"
  end

  def test_invalid_let_value_type_is_still_rejected
    checker = prelude
    invalid = chain(8, sort(0), type: sort(0), value: sort(0))
    error = assert_raises(MiniLean::Error) { checker.infer(invalid) }
    assert_equal :letTypeMismatch, error.kind
  end

  def test_dependent_values_outer_variables_and_shadowing_reduce
    # Within the lambda, the first let uses its parameter; the second value
    # refers past the first let to that same parameter.
    term = ["lam", const("Nat"),
            ["let", const("Nat"), var(0),
             ["let", const("Nat"), var(1), var(0)]]]
    checker = prelude
    assert_equal ["pi", const("Nat"), const("Nat")], checker.infer(term)

    shadowed = ["let", const("Nat"), nat(3),
                ["let", const("Nat"), nat(8), var(0)]]
    assert_equal nat(8), checker.whnf(shadowed)
  end

  def test_batched_cheap_modes_match_stepwise_and_keep_their_distinct_results
    checker = configure_cheap_checker(MiniLean::Checker.new(lean_nat: false))
    reference = configure_cheap_checker(ReferenceChecker.new(lean_nat: false))
    nat_type = const("Nat")
    bit = const("Bit")
    motive = lam(bit, nat_type)
    recursor = app(app(const("Bit.rec", 1), motive, nat(0), nat(1)), const("aliasOn"))
    projection = proj("Box", 0, const("aliasBox"))

    [[recursor, :cheap_rec], [projection, :cheap_proj]].each do |inner, mode|
      [5, 6].each do |length|
        term = chain_values(Array.new(length) { nat(0) }, inner)
        flag = { mode => true }
        expected = reference.kernel_whnf_core(term, **flag)
        actual = checker.kernel_whnf_core(term, **flag)
        assert_equal inner, expected
        assert_equal expected, actual
        assert_equal inner, checker.kernel_whnf_core(inner, **flag)
        refute_equal checker.kernel_whnf_core(inner), inner
      end
    end
  end

  def test_budget_restores_depth_after_a_long_chain_exceeds_limit
    checker = MiniLean::Checker.new(lean_nat: false)
    checker.with_limits(max_rec_depth: 1) do
      assert_raises(MiniLean::DepthExceeded) do
        checker.kernel_whnf_core(chain_values(Array.new(17) { nat(1) }, var(0)))
      end
      assert_raises(MiniLean::DepthExceeded) do
        checker.kernel_whnf_core(chain_values(Array.new(17) { nat(1) }, var(0)), cheap_rec: true)
      end
      assert_equal nat(1), checker.kernel_whnf_core(nat(1))
    end
  end

  def test_substituted_let_values_are_consumed_iteratively
    nested_value = chain_values(Array.new(600) { nat(2) }, var(0))
    term = chain_values(Array.new(8) { nested_value }, var(0))
    expected = ReferenceChecker.new(lean_nat: false).kernel_whnf_core(term)
    actual = MiniLean::Checker.new(lean_nat: false).kernel_whnf_core(term)
    assert_equal nat(2), actual
    assert_equal expected, actual
  end

  private

  def chain(length, body, type: sort(0), value: sort(0))
    length.times.reduce(body) { |inner, _| ["let", type, value, inner] }
  end

  def chain_values(values, body, type: const("Nat"))
    values.reverse_each.reduce(body) { |inner, value| ["let", type, value, inner] }
  end

  def prelude
    @prelude ||= MiniLean::Prelude.new
  end

  def configure_cheap_checker(checker)
    checker.polymorphic("Nat", [], sort(1))
    nat_type = const("Nat")
    bit = const("Bit")
    checker.inductive({ "Bit" => [sort(1), { "off" => bit, "on" => bit }] })
    checker.definition("aliasOn", bit, const("on"))
    checker.inductive({ "Box" => [sort(1), { "Box.mk" => pi(nat_type, const("Box")) }] })
    checker.definition("aliasBox", const("Box"), app(const("Box.mk"), nat(5)))
    checker
  end
end
