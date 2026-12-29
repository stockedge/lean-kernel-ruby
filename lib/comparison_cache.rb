# frozen_string_literal: true

require_relative "term_index"

module MiniLean
  class ComparisonCache
    def initialize
      @index = TermIndex.new
      @types = {}
      @known = {}
      @heads = {}
      @unfolded = {}
      @head_depth = 0
      @defer_head = Object.new
      @success = {}
      @failed_arguments = {}
    end

    # 同じ項でも var(0) の意味は束縛ごとに変わる。成功した推論だけを保存する。
    def inferred_type(term, context)
      @types[term_key(term, context)] ||= yield
    end

    def cached_type(term, context, infer_only: false)
      cache = infer_only ? @known : @types
      cache[term_key(term, context)]
    end

    def closed_at?(term, depth) = @index.closed_at?(term, depth)
    def remember_closed(term, depth) = @index.remember_closed(term, depth)
    def loose_variable?(term, depth) = @index.loose_variable?(term, depth)
    def has_local?(term) = @index.has_local?(term)

    def known_type(term, context)
      @known[term_key(term, context)] ||= yield
    end

    # 定数には局所変数がない。定数名と宇宙引数の組で展開結果が決まる。
    def unfolded_body(constant)
      @unfolded[@index.id(constant)] ||= yield
    end

    # 深い再帰では未計算の子を先に解く。親を再実行するとき、子は表から読める。
    HEAD_BATCH = 64
    HeadTask = Data.define(:key, :compute, :depth)

    def reduced_head(term, context, budget = nil)
      key = term_key(term, context)
      return @heads[key] if @heads.key?(key)
      if @head_depth >= HEAD_BATCH
        throw @defer_head, HeadTask.new(key, proc { yield }, budget&.depth)
      end
      return solve_heads(HeadTask.new(key, proc { yield }, budget&.depth), budget) if @head_depth.zero?

      begin
        @head_depth += 1
        @heads[key] = yield
      ensure
        @head_depth -= 1
      end
    end

    # 別々に構築した共有グラフでも、同じ形なら根の番号が一致する。
    def syntax_id(term) = @index.id(term)

    def same_syntax?(left, right)
      left.equal?(right) || @index.id(left) == @index.id(right)
    end

    def equivalent?(left, right, context)
      return true if same_syntax?(left, right)
      key = pair(left, right, context)
      return true if @success[key]
      return false unless yield

      @success[key] = true
    end

    def arguments_match?(left, right, context)
      key = pair(left, right, context)
      return false if @failed_arguments[key]
      return true if yield

      @failed_arguments[key] = true
      false
    end

    private

    def solve_heads(root, budget)
      pending = [root]
      active = { root.key => true }
      @head_depth = 1
      until pending.empty?
        task = pending.last
        budget&.restore(task.depth)
        child = catch(@defer_head) do
          @heads[task.key] = task.compute.call
          active.delete(task.key)
          pending.pop
          nil
        end
        next unless child

        raise DepthExceeded, "cyclic head reduction" if active.key?(child.key)
        active[child.key] = true
        pending << child
      end
      @heads.fetch(root.key)
    ensure
      @head_depth = 0
      budget&.restore(root.depth)
    end

    def term_key(term, context)
      id = @index.id(term)
      [id, @index.context_id(context, id)]
    end

    def pair(left, right, context)
      a, b = [@index.id(left), @index.id(right)].minmax
      [a, b, @index.context_id(context, a, b)]
    end
  end
end
