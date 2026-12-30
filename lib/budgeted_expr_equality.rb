# frozen_string_literal: true

require_relative "expr_hash"

module MiniLean
  # Resource-bounded counterpart of Lean's kernel expr_eq_fn. Terms are the
  # compact arrays used by this educational kernel (see Terms constructors).
  class BudgetedExprEquality
    def initialize(budget, compare_binder_info:)
      raise ArgumentError, "budget must be a nonnegative Integer" unless budget.is_a?(Integer) && budget >= 0

      @remaining = budget
      @compare_binder_info = compare_binder_info
      @pairs = {}.compare_by_identity
      @hashes = {}.compare_by_identity
      @exhausted = false
    end

    def compare(left, right)
      equal = apply(left, right, root: true)
      return :true if equal
      @exhausted ? :exhausted : :false
    end

    private

    def expression_hash(term)
      return @hashes[term] if @hashes.key?(term)
      ExprHash.compute(term, @hashes)
    end

    def consume(amount = 1)
      if amount > @remaining
        @exhausted = true
        return false
      end
      @remaining -= amount
      true
    end

    def apply(a, b, root: false)
      return true if a.equal?(b)
      # Lean checks the cached Expr hash before the kind and before charging.
      # ExprHash mirrors that 32-bit field; equality of hashes is only a hint.
      return false if expression_hash(a) != expression_hash(b)
      return false unless a.is_a?(Array) && b.is_a?(Array)
      return false unless a.first == b.first

      tag = a.first
      # Lean's simple leaf cases are compared before the node budget is charged.
      case tag
      when "var" then return a[1] == b[1]
      when "nat" then return a[1] == b[1]
      when "str" then return string_literal_equal?(a[1], b[1])
      when "fvar", "mvar" then return a[1] == b[1]
      when "sort" then return a[1] == b[1]
      end
      return false if !%w[lam pi let].include?(tag) && a.size != b.size

      unless root
        if (right_ids = @pairs[a]) && right_ids.key?(b)
          return true
        end
        (@pairs[a] ||= {}.compare_by_identity)[b] = true
      end
      return false unless consume

      case tag
      when "const"
        # Lean compares universe level lists with ordinary equality; they do
        # not consume expression-comparison budget.
        a[1] == b[1] && a[2] == b[2]
      when "app"
        return false unless apply(a[2], b[2])
        left_fn = a[1]
        right_fn = b[1]
        while left_fn.is_a?(Array) && left_fn.first == "app"
          return false unless right_fn.is_a?(Array) && right_fn.first == "app"
          return false unless consume
          return false unless apply(left_fn[2], right_fn[2])
          left_fn = left_fn[1]
          right_fn = right_fn[1]
        end
        apply(left_fn, right_fn)
      when "lam", "pi"
        return false unless apply(a[1], b[1]) && apply(a[2], b[2])
        !@compare_binder_info || ((a[3] || "_") == (b[3] || "_") && (a[4] || "default") == (b[4] || "default"))
      when "let"
        return false unless apply(a[1], b[1]) && apply(a[2], b[2]) && apply(a[3], b[3])
        return false if !!a[5] != !!b[5]
        !@compare_binder_info || (a[4] || "_") == (b[4] || "_")
      when "mdata"
        apply(a[2], b[2]) && metadata_equal(a[1], b[1])
      when "proj"
        apply(a[3], b[3]) && a[1] == b[1] && a[2] == b[2]
      else
        # Unknown composite forms are compared structurally but remain bounded.
        list_equal(a.drop(1), b.drop(1))
      end
    end

    def list_equal(a, b)
      return false unless a.is_a?(Array) && b.is_a?(Array) && a.length == b.length
      a.each_index.all? { |i| apply(a[i], b[i]) }
    end

    # Expr literals are checked before the expression-node charge. Lean charges
    # only string bytes after the pointer and byte-length fast paths.
    def string_literal_equal?(a, b)
      return true if a.equal?(b)
      return false unless a.is_a?(String) && b.is_a?(String)
      return false unless a.bytesize == b.bytesize
      consume(a.bytesize) && a == b
    end

    def metadata_equal(a, b)
      return true if a.equal?(b)
      left = metadata_entries(a)
      right = metadata_entries(b)
      if left && right
        left.zip(right).each do |entry_left, entry_right|
          # Lean's linked KVMap walk charges only entries actually visited.
          break unless entry_left && entry_right
          return false unless consume
          return false unless entry_left[0] == entry_right[0]
          return false unless data_value_equal(entry_left[1], entry_right[1])
        end
        left.length == right.length
      else
        data_value_equal(a, b)
      end
    end

    def metadata_entries(value)
      return value.to_a if value.is_a?(Hash)
      return value if value.is_a?(Array) && value.all? { |entry| entry.is_a?(Array) && entry.length == 2 }
      nil
    end

    def data_value_equal(a, b)
      return true if a.equal?(b)
      if a.is_a?(String) && b.is_a?(String)
        return false unless a.bytesize == b.bytesize
        return consume(a.bytesize) && a == b
      end
      if syntax_payload?(a) || syntax_payload?(b)
        return false unless syntax_payload?(a) && syntax_payload?(b)
        return false unless charge_payload(a) && charge_payload(b)
      end
      a == b
    end

    def syntax_payload?(value)
      value.is_a?(Array) || value.is_a?(Hash) || value.is_a?(String)
    end

    def charge_payload(value)
      case value
      when String then consume(value.bytesize)
      when Array
        return false unless consume(value.length)
        value.all? { |child| charge_payload(child) }
      when Hash
        return false unless consume(value.length * 2)
        value.all? { |key, child| charge_payload(key) && charge_payload(child) }
      else true
      end
    end
  end
end
