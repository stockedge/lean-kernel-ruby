# frozen_string_literal: true

module MiniLean
  # Semantic normalization and equality for Lean's serialized DataValue/Syntax
  # metadata. Lean.Syntax.structEq deliberately discards SourceInfo.
  module MetadataSyntax
    module_function

    CanonicalDataValue = Data.define(:tag, :payload)
    SyntaxShape = Data.define(:tokens)
    DATA_VALUE_TAGS = %w[ofString ofBool ofName ofNat ofInt ofSyntax].freeze

    def canonical_data_value(value)
      return value unless value.is_a?(Hash) && value.length == 1
      tag, fields = value.first
      return value unless DATA_VALUE_TAGS.include?(tag) && fields.is_a?(Hash) && fields.key?("v")
      payload = fields.fetch("v")
      payload = canonical_syntax(payload) if tag == "ofSyntax"
      CanonicalDataValue.new(tag, payload)
    end

    def canonical_metadata_map(value)
      entries = if value.is_a?(Hash)
                  value.to_a
                elsif value.is_a?(Array) && value.all? { |entry| entry.is_a?(Array) && entry.size == 2 }
                  value
                end
      entries ? entries.map { |key, entry| [key, canonical_data_value(entry)] } : value
    end

    def syntax_equal?(left, right)
      stack = [[left, right]]
      until stack.empty?
        a, b = stack.pop
        next if a.equal?(b)
        if a == "missing" || b == "missing"
          return false unless a == "missing" && b == "missing"
          next
        end
        return false unless a.is_a?(Hash) && b.is_a?(Hash) && a.length == 1 && b.length == 1
        tag_a, fields_a = a.first
        tag_b, fields_b = b.first
        return false unless tag_a == tag_b && fields_a.is_a?(Hash) && fields_b.is_a?(Hash)

        case tag_a
        when "atom"
          return false unless fields_a["val"] == fields_b["val"]
        when "node"
          args_a = fields_a["args"]
          args_b = fields_b["args"]
          return false unless fields_a["kind"] == fields_b["kind"] && args_a.is_a?(Array) && args_b.is_a?(Array) && args_a.length == args_b.length
          (args_a.length - 1).downto(0) { |index| stack << [args_a[index], args_b[index]] }
        when "ident"
          raw_a = substring_text(fields_a["rawVal"])
          raw_b = substring_text(fields_b["rawVal"])
          return false if raw_a.nil? || raw_b.nil?
          return false unless raw_a == raw_b && fields_a["val"] == fields_b["val"] && fields_a["preresolved"] == fields_b["preresolved"]
        else
          return false unless a == b
        end
      end
      true
    end

    def canonical_syntax(syntax)
      tokens = []
      stack = [[:visit, syntax]]
      until stack.empty?
        action, node = stack.pop
        if action == :token
          tokens << node
          next
        end
        if node == "missing"
          tokens << [:missing]
          next
        end
        unless node.is_a?(Hash) && node.length == 1
          tokens << [:raw, node]
          next
        end
        tag, fields = node.first
        unless fields.is_a?(Hash)
          tokens << [:raw, node]
          next
        end
        case tag
        when "atom"
          tokens << [:atom, fields["val"]]
        when "node"
          args = fields["args"]
          unless args.is_a?(Array)
            tokens << [:raw, node]
            next
          end
          tokens << [:node, fields["kind"]]
          stack << [:token, [:end_node]]
          args.reverse_each { |child| stack << [:visit, child] }
        when "ident"
          raw = substring_text(fields["rawVal"])
          if raw.nil?
            tokens << [:raw, node]
          else
            tokens << [:ident, raw, fields["val"], fields["preresolved"]]
          end
        else
          tokens << [:raw, node]
        end
      end
      SyntaxShape.new(tokens)
    end

    def syntax_children(syntax)
      return [] unless syntax.is_a?(Hash) && syntax.length == 1
      tag, fields = syntax.first
      tag == "node" && fields.is_a?(Hash) && fields["args"].is_a?(Array) ? fields["args"] : []
    end

    def substring_text(value)
      return unless value.is_a?(Hash)
      text = value["str"]
      start = position_value(value["startPos"])
      stop = position_value(value["stopPos"])
      return unless text.is_a?(String) && start.is_a?(Integer) && stop.is_a?(Integer)
      text.b.byteslice(start...stop)
    end

    def position_value(value)
      value.is_a?(Hash) ? value["byteIdx"] : nil
    end
  end
end
