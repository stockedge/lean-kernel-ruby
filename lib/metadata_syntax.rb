# frozen_string_literal: true

module MiniLean
  # Semantic normalization and equality for Lean's serialized DataValue/Syntax
  # metadata. Lean.Syntax.structEq deliberately discards SourceInfo.
  module MetadataSyntax
    module_function

    CanonicalDataValue = Data.define(:tag, :payload)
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
      canonical_syntax(left) == canonical_syntax(right)
    end

    def canonical_syntax(syntax)
      return [:missing] if syntax == "missing"
      return syntax unless syntax.is_a?(Hash) && syntax.length == 1
      tag, fields = syntax.first
      return syntax unless fields.is_a?(Hash)

      case tag
      when "atom"
        [:atom, fields["val"]]
      when "node"
        args = fields["args"]
        return syntax unless args.is_a?(Array)
        [:node, fields["kind"], args.map { |child| canonical_syntax(child) }]
      when "ident"
        raw_text = substring_text(fields["rawVal"])
        return syntax if raw_text.nil?
        [:ident, raw_text, fields["val"], fields["preresolved"]]
      else
        syntax
      end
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
