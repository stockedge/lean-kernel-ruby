# frozen_string_literal: true

module MiniLean
  # 項を丸ごとキーにする。ハッシュ値が一致しても等しいとは限らない。
  class ComparisonCache
    def initialize
      @success = {}
      @failed_arguments = {}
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

    def seen?(table, left, right, context)
      table.key?([left, right, context]) || table.key?([right, left, context])
    end
  end
end
