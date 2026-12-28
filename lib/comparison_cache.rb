# frozen_string_literal: true

module MiniLean
  # 項を丸ごとキーにする。ハッシュ値が一致しても等しいとは限らない。
  class ComparisonCache
    def initialize
      @types = {}
      @heads = {}
      @heights = {}.compare_by_identity
      @success = {}
      @failed_arguments = {}
    end

    # 同じ項でも var(0) の意味は束縛ごとに変わる。成功した推論だけを保存する。
    def inferred_type(term, context)
      # Array#hash は深い項でネイティブスタックを消費する。巨大な入力は
      # キーを作らず、infer_application の反復処理にそのまま渡す。
      return yield unless compact_key?(term, context)
      @types[[term, context]] ||= yield
    end

    def reduced_head(term, context)
      return yield unless compact_key?(term, context)
      @heads[[term, context]] ||= yield
    end

    def equivalent?(left, right, context)
      return true if seen?(@success, left, right, context)
      return false unless yield

      @success[[left, right, context]] = true
    end

    def arguments_match?(left, right, context)
      return false if seen?(@failed_arguments, left, right, context)
      return true if yield

      @failed_arguments[[left, right, context]] = true
      false
    end

    private

    # 横に広い項もキーに使えるよう、節点数ではなく入れ子の深さを見る。
    # 上限に達したらそれ以上再帰しない。共有部分の高さは一度だけ求める。
    def compact_key?(term, context)
      height(term, 128) && height(context, 128)
    end

    def height(node, remaining)
      return 0 unless node.is_a?(Array) || node.is_a?(Struct)
      return if remaining.zero?
      cached = @heights[node]
      return cached <= remaining ? cached : nil if cached

      maximum = 0
      node.each do |child|
        size = height(child, remaining - 1)
        return unless size
        maximum = size if size > maximum
      end
      @heights[node] = maximum + 1
    end

    def seen?(table, left, right, context)
      table.key?([left, right, context]) || table.key?([right, left, context])
    end
  end
end
