# frozen_string_literal: true

module MiniLean
  class Interrupted < Error
    def kind = :interrupted
  end
  class DepthExceeded < Error
    def kind = :deepRecursion
  end
  class HeartbeatExceeded < Error
    def kind = :deterministicTimeout
  end

  # 異なる別名をたどるだけでは再帰にならない。明示的な上限は全展開に適用する。
  class UnfoldBudget
    def initialize(limit = nil)
      @remaining = limit || 10_000
      @seen = {} unless limit
    end

    def unfold(name)
      if @seen && !@seen.key?(name)
        @seen[name] = true
        return
      end
      raise Error, "recursive unfolding limit reached" if @remaining.zero?
      @remaining -= 1
    end
  end

  class Budget
    attr_reader :depth, :steps

    # 公式の g_heartbeat はスレッドごとに一つ。環境の分岐や例外で巻き戻さない。
    def self.kernel_counter
      thread = Thread.current
      thread.thread_variable_get(:mini_lean_heartbeats) ||
        thread.thread_variable_set(:mini_lean_heartbeats, Counter.new(0))
    end

    Counter = Struct.new(:total)

    def initialize(max_depth, max_steps, cancelled, counter: nil)
      unless [max_depth, max_steps].all? { |n| n.is_a?(Integer) && n >= 0 }
        raise Error, "limits must be natural numbers"
      end
      @max_depth = 16 * max_depth
      @max_steps = max_steps
      @cancelled = cancelled
      @counter = counter
      @depth = @steps = 0
    end

    def tick
      raise Interrupted, "interrupted" if @cancelled&.call
      @steps += 1
      @counter.total += 1 if @counter
      total = @counter ? @counter.total : @steps
      raise HeartbeatExceeded, "deterministic timeout" if @max_steps.positive? && total > @max_steps
    end

    def enter
      raise DepthExceeded, "deep recursion detected" if @max_depth.positive? && @depth >= @max_depth
      tick
      @depth += 1
    end

    def restore(depth)
      @depth = depth
    end

    def frame
      before = depth
      enter
      yield
    ensure
      restore(before)
    end
  end

  # 型推論・弱頭簡約・等価性判定は同じ予算を共有する。
  module Resources
    def with_limits(max_rec_depth: 0, max_heartbeats: 0, cancelled: nil, counter: nil)
      previous = @budget
      @budget = Budget.new(max_rec_depth, max_heartbeats, cancelled, counter: counter)
      yield @budget
    rescue SystemStackError
      raise DepthExceeded, "Ruby stack exhausted"
    ensure
      @budget = previous
    end

    def infer(...)
      return super unless @budget
      @budget.frame { super }
    end

    def whnf(...)
      return super unless @budget
      @budget.frame { super }
    end

    def equal_terms?(...)
      return super unless @budget
      @budget.frame { super }
    end

    # 検査済みの式でも infer_type_core に入る深さと回数は同じ。
    private def known_type(...)
      return super unless @budget
      @budget.frame { super }
    end
  end
end
