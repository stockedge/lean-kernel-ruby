# frozen_string_literal: true

require_relative "term_index"

module MiniLean
  class ComparisonCache
    def initialize
      @index = TermIndex.new
      @types = {}
      @known = {}
      @heads = {}
      @success = {}
      @failed_arguments = {}
    end

    # 同じ項でも var(0) の意味は束縛ごとに変わる。成功した推論だけを保存する。
    def inferred_type(term, context)
      @types[term_key(term, context)] ||= yield
    end

    def cached_type(term, context)
      @types[term_key(term, context)]
    end

    def closed_at?(term, depth) = @index.closed_at?(term, depth)
    def has_local?(term) = @index.has_local?(term)

    def known_type(term, context)
      key = term_key(term, context)
      @types[key] || (@known[key] ||= yield)
    end

    def reduced_head(term, context)
      @heads[term_key(term, context)] ||= yield
    end

    # 別々に構築した共有グラフでも、同じ形なら根の番号が一致する。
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
