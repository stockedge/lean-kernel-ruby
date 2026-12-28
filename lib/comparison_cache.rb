# frozen_string_literal: true

require_relative "term_index"

module MiniLean
  class ComparisonCache
    def initialize
      @index = TermIndex.new
      @types = {}
      @heads = {}
      @success = {}
      @failed_arguments = {}
    end

    # 同じ項でも var(0) の意味は束縛ごとに変わる。成功した推論だけを保存する。
    def inferred_type(term, context)
      @types[[@index.id(term), @index.id(context)]] ||= yield
    end

    def reduced_head(term, context)
      @heads[[@index.id(term), @index.id(context)]] ||= yield
    end

    def equivalent?(left, right, context)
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

    def pair(left, right, context)
      a, b = [@index.id(left), @index.id(right)].minmax
      [a, b, @index.id(context)]
    end
  end
end
