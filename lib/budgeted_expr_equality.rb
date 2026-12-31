# frozen_string_literal: true

require_relative "expr_hash"
require_relative "metadata_syntax"

module MiniLean
  # Resource-bounded counterpart of Lean's kernel expr_eq_fn. Terms are the
  # compact arrays used by this educational kernel (see Terms constructors).
  class BudgetedExprEquality
    def initialize(budget, compare_binder_info:, heartbeat_counter: nil)
      raise ArgumentError, "budget must be a nonnegative Integer" unless budget.is_a?(Integer) && budget >= 0

      @remaining = budget
      @initial_budget = budget
      @charged_heartbeats = 0
      @heartbeat_counter = heartbeat_counter || Budget.explicit_counter
      @compare_binder_info = compare_binder_info
      @pairs = {}.compare_by_identity
      @hashes = {}.compare_by_identity
      @exhausted = false
    end

    def compare(left, right)
      equal = apply(left, right, root: true)
      return :true if equal
      @exhausted ? :exhausted : :false
    ensure
      consumed = @initial_budget - @remaining
      Budget.add_heartbeats(consumed - @charged_heartbeats, counter: @heartbeat_counter)
      @charged_heartbeats = consumed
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
      # Explicit frames preserve Lean's left-to-right short circuit while
      # avoiding Ruby stack growth on deep expressions.
      stack = [[:pair, a, b, root]]
      until stack.empty?
        frame = stack.pop
        case frame[0]
        when :pair
          _, left, right, is_root = frame
          next if left.equal?(right)
          return false if expression_hash(left) != expression_hash(right)
          return false unless left.is_a?(Array) && right.is_a?(Array) && left.first == right.first

          tag = left.first
          case tag
          when "var", "nat", "fvar", "mvar", "sort"
            return false unless left[1] == right[1]
            next
          when "str"
            return false unless string_literal_equal?(left[1], right[1])
            next
          end
          return false if !%w[lam pi let].include?(tag) && left.size != right.size

          unless is_root
            next if (right_ids = @pairs[left]) && right_ids.key?(right)
            (@pairs[left] ||= {}.compare_by_identity)[right] = true
          end
          return false unless consume

          case tag
          when "const"
            return false unless left[1] == right[1] && left[2] == right[2]
          when "app"
            stack << [:app_spine, left[1], right[1]]
            stack << [:pair, left[2], right[2], false]
          when "lam", "pi"
            stack << [:binder, tag, left, right]
            stack << [:pair, left[2], right[2], false]
            stack << [:pair, left[1], right[1], false]
          when "let"
            stack << [:let_binder, left, right]
            stack << [:pair, left[3], right[3], false]
            stack << [:pair, left[2], right[2], false]
            stack << [:pair, left[1], right[1], false]
          when "mdata"
            stack << [:metadata, left[1], right[1]]
            stack << [:pair, left[2], right[2], false]
          when "proj"
            stack << [:proj, left, right]
            stack << [:pair, left[3], right[3], false]
          else
            litems = left.drop(1)
            ritems = right.drop(1)
            return false unless litems.length == ritems.length
            (ritems.length - 1).downto(0) do |i|
              stack << [:pair, litems[i], ritems[i], false]
            end
          end
        when :app_spine
          left_fn, right_fn = frame[1], frame[2]
          if left_fn.is_a?(Array) && left_fn.first == "app"
            return false unless right_fn.is_a?(Array) && right_fn.first == "app"
            return false unless consume
            stack << [:app_spine, left_fn[1], right_fn[1]]
            stack << [:pair, left_fn[2], right_fn[2], false]
          else
            stack << [:pair, left_fn, right_fn, false]
          end
        when :binder
          _, tag, left, right = frame
          next unless @compare_binder_info
          left_parts = Terms.strict_parts(left)
          right_parts = Terms.strict_parts(right)
          same = left_parts[3] == right_parts[3]
          same &&= left_parts[4] == right_parts[4]
          return false unless same
        when :let_binder
          _, left, right = frame
          left_parts = Terms.strict_parts(left)
          right_parts = Terms.strict_parts(right)
          return false if left_parts[5] != right_parts[5]
          return false if @compare_binder_info && left_parts[4] != right_parts[4]
        when :metadata
          return false unless metadata_equal(frame[1], frame[2])
        when :proj
          return false unless frame[1][1] == frame[2][1] && frame[1][2] == frame[2][2]
        end
      end
      true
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
      kind_a, value_a = decode_data_value(a)
      kind_b, value_b = decode_data_value(b)
      return false unless kind_a == kind_b

      case kind_a
      when :string
        string_literal_equal?(value_a, value_b)
      when :syntax
        return false unless charge_data_value_syntax(value_a) && charge_data_value_syntax(value_b)
        MetadataSyntax.syntax_equal?(value_a, value_b)
      else
        # Bool, Name, Nat, and Int use ordinary DataValue equality. Lean does
        # not include their object payload sizes in this comparison budget.
        value_a == value_b
      end
    end

    def decode_data_value(value)
      return [:string, value] if value.is_a?(String)
      return [:raw, value] unless value.is_a?(Hash) && value.length == 1

      tag, fields = value.first
      kind = { "ofString" => :string, "ofSyntax" => :syntax, "ofBool" => :bool,
               "ofName" => :name, "ofNat" => :nat, "ofInt" => :int }[tag]
      return [:raw, value] unless kind && fields.is_a?(Hash) && fields.key?("v")
      [kind, fields.fetch("v")]
    end

    # Export.lean serializes DataValue and Syntax as tagged constructor objects.
    # This walker counts Lean runtime object fields and array elements, rather
    # than JSON object properties.
    def charge_data_value_syntax(syntax)
      # Syntax.missing が即値でも、DataValue.ofSyntax のフィールドは一つ数える。
      consume(1) && charge_syntax(syntax)
    end

    def syntax_object?(syntax)
      syntax != "missing" && syntax.is_a?(Hash)
    end

    def charge_syntax(syntax)
      stack = [syntax]
      until stack.empty?
        current = stack.pop
        next if current == "missing"
        return false unless current.is_a?(Hash) && current.length == 1
        tag, fields = current.first
        next if tag == "missing"
        return false unless fields.is_a?(Hash)

        case tag
        when "atom"
          info = fields["info"]
          value = fields["val"]
          return false unless value.is_a?(String)
          count = 1 + (source_info_object?(info) ? 1 : 0)
          return false unless consume(count) && (!source_info_object?(info) || charge_source_info(info)) && consume(value.bytesize + 1)
        when "node"
          info = fields["info"]
          kind = fields["kind"]
          args = fields["args"]
          return false unless args.is_a?(Array)
          count = 1 + (source_info_object?(info) ? 1 : 0) + (name_object?(kind) ? 1 : 0)
          return false unless consume(count)
          return false if source_info_object?(info) && !charge_source_info(info)
          return false if name_object?(kind) && !charge_name(kind)
          return false unless consume(args.length)
          args.reverse_each { |child| stack << child }
        when "ident"
          info = fields["info"]
          raw = fields["rawVal"]
          name = fields["val"]
          resolved = fields["preresolved"]
          return false unless raw.is_a?(Hash) && resolved.is_a?(Array)
          count = 1 + (source_info_object?(info) ? 1 : 0) + (name_object?(name) ? 1 : 0) + 1
          return false unless consume(count)
          return false if source_info_object?(info) && !charge_source_info(info)
          return false unless charge_substring(raw)
          return false if name_object?(name) && !charge_name(name)
          return false unless charge_preresolved_list(resolved)
        else
          return unrepresentable_payload
        end
      end
      true
    end

    def source_info_object?(info)
      info == "none" || (info.is_a?(Hash) && info.length == 1 && %w[original synthetic].include?(info.keys.first))
    end

    def charge_source_info(info)
      return true if info == "none"
      return false unless info.is_a?(Hash) && info.length == 1
      tag, fields = info.first
      return false unless fields.is_a?(Hash)

      case tag
      when "synthetic"
        positions = [fields.fetch("pos"), fields.fetch("endPos")]
        # canonical は scalar Bool で、pointer field の走査対象外。
        consume(2) && positions.all? { |pos| charge_position(pos) }
      when "original"
        leading = fields.fetch("leading")
        trailing = fields.fetch("trailing")
        positions = [fields.fetch("pos"), fields.fetch("endPos")]
        consume(4) && charge_substring(leading) && charge_position(positions[0]) &&
          charge_substring(trailing) && charge_position(positions[1])
      else
        unrepresentable_payload
      end
    rescue KeyError
      false
    end

    def charge_substring(value)
      return false unless value.is_a?(Hash)
      string = value["str"]
      start_pos = value["startPos"]
      stop_pos = value["stopPos"]
      return false unless string.is_a?(String)
      consume(3) && consume(string.bytesize + 1) && charge_position(start_pos) && charge_position(stop_pos)
    end

    def charge_position(value)
      number = position_value(value)
      charge_nat(number)
    end

    def position_value(value)
      value.is_a?(Hash) ? value["byteIdx"] : nil
    end

    def large_nat?(value)
      value.is_a?(Integer) && value > ((1 << 63) - 1)
    end

    def charge_nat(value)
      return false unless value.is_a?(Integer) && value >= 0
      return true unless large_nat?(value)
      consume(((value.bit_length + 63) / 64) * 8)
    end

    def name_object?(name)
      name == "anonymous" || (name.is_a?(Hash) && name.length == 1 && %w[str num].include?(name.keys.first))
    end

    def charge_name(name)
      stack = [[:name, name]]
      until stack.empty?
        action, value = stack.pop
        case action
        when :string
          return false unless consume(value.bytesize + 1)
        when :nat
          return false unless charge_nat(value)
        else
          next if value == "anonymous"
          return false unless name_object?(value)
          tag, fields = value.first
          return false unless fields.is_a?(Hash) && fields.key?("pre")
          parent = fields.fetch("pre")
          parent_object = name_object?(parent)
          if tag == "str"
            text = fields["str"]
            return false unless text.is_a?(String) && consume(2)
            stack << [:string, text]
          else
            number = fields["i"]
            return false unless number.is_a?(Integer) && number >= 0
            return false unless consume(2)
            stack << [:nat, number]
          end
          stack << [:name, parent] if parent_object
        end
      end
      true
    end

    def charge_preresolved_list(entries)
      entries.each_with_index do |entry, index|
        return unrepresentable_payload unless entry.is_a?(Hash) && entry.length == 1
        tag, fields = entry.first
        return unrepresentable_payload unless fields.is_a?(Hash)
        name = tag == "namespace" ? fields["ns"] : fields["n"]
        return unrepresentable_payload unless %w[namespace decl].include?(tag)
        extras = tag == "decl" ? fields["fields"] : []
        return unrepresentable_payload unless extras.is_a?(Array) && extras.all? { |text| text.is_a?(String) }
        return false unless consume(2)
        count = (name_object?(name) ? 1 : 0) + (tag == "decl" && !extras.empty? ? 1 : 0)
        return false unless consume(count) && (!name_object?(name) || charge_name(name))
        next unless tag == "decl"
        extras.each do |text|
          return false unless consume(2) && consume(text.bytesize + 1)
        end
      end
      true
    end

    def unrepresentable_payload
      @exhausted = true
      false
    end
  end
end
