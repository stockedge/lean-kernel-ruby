# frozen_string_literal: true

module MiniLean
  # 項を丸ごとキーにする。ハッシュ値が一致しても等しいとは限らない。
  class ComparisonCache
    def initialize
      @types = {}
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

    def compact_key?(term, context)
      stack = [term, context]
      512.times do
        return true if stack.empty?
        node = stack.pop
        case node
        when Array
          return false if node.size > 512
          stack.concat(node)
        when Struct
          stack.concat(node.to_a)
        end
      end
      false
    end

    def seen?(table, left, right, context)
      table.key?([left, right, context]) || table.key?([right, left, context])
    end
  end
end
