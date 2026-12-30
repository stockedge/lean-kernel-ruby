# frozen_string_literal: true

require "rbconfig"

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
  class ExcessiveMemory < Error
    def kind = :excessiveMemory
  end

  module ProcessMemory
    module_function

    def sample
      host = RbConfig::CONFIG.fetch("host_os", "")
      return windows_sample if host.match?(/mswin|mingw|cygwin/i)
      return proc_sample if File.file?("/proc/self/status")
      return ps_sample if host.match?(/darwin/i)

      [0, 0]
    rescue StandardError, LoadError
      [0, 0]
    end

    def proc_sample
      status = File.read("/proc/self/status")
      [status[/^VmHWM:\s+(\d+)\s+kB$/i, 1].to_i * 1024,
       status[/^VmRSS:\s+(\d+)\s+kB$/i, 1].to_i * 1024]
    end

    def ps_sample
      rss = IO.popen(["ps", "-o", "rss=", "-p", Process.pid.to_s], &:read).to_i * 1024
      [rss, rss]
    end

    def windows_sample
      require "fiddle"
      api = (@windows_api ||= begin
        kernel32 = Fiddle::Handle.new("kernel32.dll")
        psapi = Fiddle::Handle.new("psapi.dll")
        {
          kernel32: kernel32,
          psapi: psapi,
          current_process: Fiddle::Function.new(kernel32["GetCurrentProcess"], [], Fiddle::TYPE_VOIDP),
          get_info: Fiddle::Function.new(psapi["GetProcessMemoryInfo"],
                                         [Fiddle::TYPE_VOIDP, Fiddle::TYPE_VOIDP, Fiddle::TYPE_INT],
                                         Fiddle::TYPE_INT)
        }
      end)
      size = Fiddle::SIZEOF_VOIDP == 8 ? 72 : 40
      counters = Fiddle::Pointer.malloc(size, Fiddle::RUBY_FREE)
      counters[0, size] = "\0" * size
      counters[0, 4] = [size].pack("L<")
      return [0, 0] if api.fetch(:get_info).call(api.fetch(:current_process).call, counters, size).zero?

      counters[8, Fiddle::SIZEOF_VOIDP * 2].unpack(Fiddle::SIZEOF_VOIDP == 8 ? "Q<Q<" : "L<L<")
    end

    class << self
      private :windows_sample, :proc_sample, :ps_sample
    end
  end

  class Budget
    USIZE_MAX = (1 << 64) - 1
    DEPTH_FACTOR = 16
    MEMORY_CHECK_INTERVAL = 200

    attr_reader :depth, :steps, :counter

    # USize の最大値はカウンター周回により到達判定できないため、有限とは扱わない。
    def heartbeat_limited? = @max_steps.positive? && @max_steps < USIZE_MAX

    # 公式の g_heartbeat はスレッドごとに一つ。環境の分岐や例外で巻き戻さない。
    def self.kernel_counter
      thread = Thread.current
      thread.thread_variable_get(:mini_lean_heartbeats) ||
        thread.thread_variable_set(:mini_lean_heartbeats, Counter.new(0))
    end

    # Expr comparison charges Lean's alloc.cpp TLS counter, separate from interrupt.cpp g_heartbeat.
    def self.explicit_counter
      thread = Thread.current
      thread.thread_variable_get(:mini_lean_explicit_heartbeats) ||
        thread.thread_variable_set(:mini_lean_explicit_heartbeats, Counter.new(0))
    end

    def self.kernel_memory_counter
      thread = Thread.current
      thread.thread_variable_get(:mini_lean_memory_checks) ||
        thread.thread_variable_set(:mini_lean_memory_checks, MemoryCounter.new(0))
    end

    # Expr 等価性の C++ 実装は比較終了時に add_heartbeats を呼ぶ。
    # これは check_heartbeat と違い、その場では上限検査を行わない。
    def self.add_heartbeats(count, counter: nil)
      return if count <= 0

      target = counter || explicit_counter
      target.total = (target.total + count) & USIZE_MAX
    end

    Counter = Struct.new(:total)
    MemoryCounter = Struct.new(:checks)

    def initialize(max_depth, max_steps, cancelled, counter: nil, max_memory: 0,
                   memory_usage: nil, memory_counter: nil)
      unless [max_depth, max_steps, max_memory].all? { |n| n.is_a?(Integer) && n >= 0 }
        raise Error, "limits must be natural numbers"
      end
      @max_steps = max_steps
      # kernel_rec_depth_limit は積が収まらないとき、無制限を表す 0 を返す。
      @max_depth = max_depth > USIZE_MAX / DEPTH_FACTOR ? 0 : max_depth * DEPTH_FACTOR
      @cancelled = cancelled
      # ネストした with_limits が閾値だけを替え、累積値を共有できるようにする。
      @counter = counter || Counter.new(0)
      @max_memory = max_memory & USIZE_MAX
      @memory_usage = memory_usage
      @memory_counter = memory_counter ||
        (@max_memory.zero? ? MemoryCounter.new(0) : self.class.kernel_memory_counter)
      @depth = @steps = 0
    end

    def tick
      check_memory
      raise Interrupted, "interrupted" if @cancelled&.call
      @steps = (@steps + 1) & USIZE_MAX
      @counter.total = (@counter.total + 1) & USIZE_MAX
      total = @counter.total
      raise HeartbeatExceeded, "deterministic timeout" if @max_steps.positive? && total > @max_steps
    end

    # Some Lean check_system sites request stack/memory checks without checking
    # cancellation or heartbeat. Level equivalence uses this memory-only path.
    def check_memory_only
      check_memory
    end

    def enter
      raise DepthExceeded, "deep recursion detected" if @max_depth.positive? && @depth >= @max_depth
      tick
      @depth += 1
    end

    def restore(depth)
      @depth = depth
    end

    private

    # check_system の順にメモリ、キャンセル、heartbeat を処理する。
    def check_memory
      return if @max_memory.zero?

      @memory_counter.checks += 1
      return if @memory_counter.checks < MEMORY_CHECK_INTERVAL

      @memory_counter.checks = 0
      peak, current = (@memory_usage || -> { ProcessMemory.sample }).call
      return if peak.positive? && peak < @max_memory
      return if current.zero? || current < @max_memory

      raise ExcessiveMemory, "excessive memory consumption detected"
    end

    public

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
    def with_limits(max_rec_depth: 0, max_heartbeats: 0, max_memory: 0, cancelled: nil,
                    counter: nil, memory_usage: nil, memory_counter: nil)
      previous = @budget
      # Lean の scope_max_heartbeat は閾値だけを替え、g_heartbeat は累積する。
      counter ||= previous&.counter
      @budget = Budget.new(max_rec_depth, max_heartbeats, cancelled, counter: counter,
                           max_memory: max_memory, memory_usage: memory_usage,
                           memory_counter: memory_counter)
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

    private def whnf_core(...)
      return super unless @budget
      @budget.frame { super }
    end

    def equal_terms?(...)
      return super unless @budget
      @budget.frame { super }
    end

    private def compare_projection_parts(...)
      return super unless @budget
      @budget.frame { super }
    end

    # 検査済みの式でも infer_type_core に入る深さと回数は同じ。
    private def known_type(term, ctx, ...)
      return super unless @budget
      # Lean infer_type_core は loose bvar を調べてから scope_rec_depth / check_system に入る。
      # 先に拒否される項ではheartbeatもcancel tokenも観測しない。
      if @comparisons && term.is_a?(Array) && @comparisons.loose_variable?(term, ctx.size)
        return super
      end
      @budget.frame { super }
    end
  end
end
