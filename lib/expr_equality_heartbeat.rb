# frozen_string_literal: true

require_relative "expr_hash"
require_relative "metadata_syntax"

module MiniLean
  # C++ expr_eq_fn のノード比較数を、公開構文比較API用に反復処理で数える。
  class ExprEqualityHeartbeat
    def self.count(left, right, compare_binder_info:)
      new(compare_binder_info).count(left, right)
    end

    def initialize(compare_binder_info)
      @compare_binder_info = compare_binder_info
      @pairs = {}.compare_by_identity
      @hashes = {}.compare_by_identity
    end

    def count(left, right)
      charged = 0
      stack = [[:pair, left, right, true]]
      until stack.empty?
        kind, a, b, root = stack.pop
        if kind == :check
          return charged unless a
          next
        end
        next if a.equal?(b)
        return charged unless expression_hash(a) == expression_hash(b)
        return charged unless a.is_a?(Array) && b.is_a?(Array) && a.first == b.first

        tag = a.first
        if %w[var nat str fvar mvar sort].include?(tag)
          return charged unless a == b
          next
        end
        if !root && (seen = @pairs[a]) && seen.key?(b)
          next
        end
        (@pairs[a] ||= {}.compare_by_identity)[b] = true unless root
        charged += 1

        children, post_check = comparison_parts(tag, a, b)
        stack << [:check, post_check, nil, nil] unless post_check.nil?
        children.reverse_each { |child_a, child_b| stack << [:pair, child_a, child_b, false] }
      end
      charged
    end

    private

    def comparison_parts(tag, left, right)
      case tag
      when "const"
        [[], left[1] == right[1] && left[2] == right[2]]
      when "proj"
        [[ [left[3], right[3]] ], left[1] == right[1] && left[2] == right[2]]
      when "mdata"
        [[ [left[2], right[2]] ], MetadataSyntax.canonical_metadata_map(left[1]) == MetadataSyntax.canonical_metadata_map(right[1])]
      when "lam", "pi"
        left_parts = Terms.strict_parts(left)
        right_parts = Terms.strict_parts(right)
        same_binder = !@compare_binder_info || left_parts[3..4] == right_parts[3..4]
        [[[left[1], right[1]], [left[2], right[2]]], same_binder]
      when "let"
        left_parts = Terms.strict_parts(left)
        right_parts = Terms.strict_parts(right)
        [[[left[1], right[1]], [left[2], right[2]], [left[3], right[3]]],
         left_parts[5] == right_parts[5] && (!@compare_binder_info || left_parts[4] == right_parts[4])]
      when "app"
        children = [[left[2], right[2]]]
        left_fn = left[1]
        right_fn = right[1]
        while left_fn.is_a?(Array) && left_fn.first == "app"
          return [children, false] unless right_fn.is_a?(Array) && right_fn.first == "app"
          children << [left_fn[2], right_fn[2]]
          left_fn = left_fn[1]
          right_fn = right_fn[1]
        end
        [children << [left_fn, right_fn], true]
      else
        [left.drop(1).zip(right.drop(1)), left.drop(1).length == right.drop(1).length]
      end
    end

    def expression_hash(term)
      return @hashes[term] if @hashes.key?(term)
      ExprHash.compute(term, @hashes)
    end
  end
end
