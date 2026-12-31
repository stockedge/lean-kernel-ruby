# frozen_string_literal: true

require "json"
require "open3"
require "tempfile"
require_relative "terms"

module MiniLean
  # Cross-checks a completed tagged term through a JSON-only Lean 4.37.1 bridge.
  class OfficialLeanVerifier
    Result = Struct.new(:status, :message, keyword_init: true)

    def initialize(lean_command: "lean", script_path: File.expand_path("../tools/verify_elaboration.lean", __dir__))
      @lean_command = lean_command
      @script_path = script_path
    end

    def verify(term:, type:)
      verify_many([{ term: term, type: type }]).first
    end

    def verify_many(cases)
      return [rejected("batch must be an array")] unless cases.is_a?(Array)
      return [] if cases.empty?

      prepared = cases.each_with_index.map do |entry, index|
        begin
          term, type = read_case(entry)
          [{ "id" => index, "term" => encode_term(term), "type" => encode_term(type) }, nil]
        rescue ArgumentError, TypeError => error
          [nil, rejected("malformed case #{index}: #{error.message}")]
        end
      end
      valid = prepared.filter_map(&:first)
      return prepared.map { |_, error| error } if valid.empty?

      version, version_status = Open3.capture2e(@lean_command, "--version")
      unavailable = ->(message) { Array.new(valid.length) { Result.new(status: :unavailable, message: message) } }
      if !version_status.success?
        return merge_results(prepared, unavailable.call("Lean executable was not found"))
      end
      unless version.match?(/Lean \(version 4\.37\.1(?:[, )])/)
        return merge_results(prepared, unavailable.call("Lean 4.37.1 is required"))
      end

      payload = JSON.generate(cases: valid)
      Tempfile.create(["mini-lean-verify-", ".json"]) do |file|
        file.write(payload)
        file.flush
        output, status = Open3.capture2e(@lean_command, "--run", @script_path, file.path)
        unless status.success?
          return merge_results(prepared, unavailable.call("Lean verifier process failed"))
        end
        line = output.lines.reverse.find { |candidate| candidate.lstrip.start_with?("{") }
        return merge_results(prepared, unavailable.call("Lean verifier returned no structured result")) unless line
        response = JSON.parse(line)
        results = response.fetch("results")
        unless results.is_a?(Array) && results.length == valid.length
          return merge_results(prepared, unavailable.call("Lean verifier returned the wrong result count"))
        end
        by_id = {}
        results.each do |row|
          raise KeyError, "invalid result row" unless row.is_a?(Hash) && row.keys.sort == %w[id message ok]
          id = row.fetch("id")
          raise KeyError, "invalid result id" unless id.is_a?(Integer) && !by_id.key?(id)
          raise KeyError, "invalid result status" unless [true, false].include?(row.fetch("ok"))
          raise KeyError, "invalid result message" unless row.fetch("message").is_a?(String)
          by_id[id] = Result.new(status: row.fetch("ok") ? :accepted : :rejected, message: row.fetch("message"))
        end
        expected_ids = valid.map { |entry| entry.fetch("id") }
        unless by_id.keys.sort == expected_ids.sort
          return merge_results(prepared, unavailable.call("Lean verifier returned mismatched case IDs"))
        end
        merge_results(prepared, expected_ids.map { |id| by_id.fetch(id) })
      rescue JSON::ParserError, KeyError, TypeError
        merge_results(prepared, unavailable.call("Lean verifier returned malformed JSON"))
      end
    rescue Errno::ENOENT
      if prepared
        merge_results(prepared, Array.new(prepared.count { |term, _error| term }) do
          Result.new(status: :unavailable, message: "Lean executable was not found")
        end)
      else
        [Result.new(status: :unavailable, message: "Lean executable was not found")]
      end
    end

    private

    def read_case(entry)
      unless entry.is_a?(Hash) && (entry.keys.sort_by(&:to_s) == %i[term type].sort_by(&:to_s) ||
                                   entry.keys.sort == %w[term type])
        raise ArgumentError, "expected exactly term and type fields"
      end
      [entry.key?(:term) ? entry.fetch(:term) : entry.fetch("term"),
       entry.key?(:type) ? entry.fetch(:type) : entry.fetch("type")]
    end

    def encode_term(term, depth = 0, bound_depth = 0)
      raise ArgumentError, "term nesting exceeds 512" if depth > 512
      raise ArgumentError, "term must be an array" unless term.is_a?(Array)
      tag = term.first
      case tag
      when "sort", "nat", "var"
        exact_arity!(term, 2, tag)
        natural!(term[1], "#{tag} value")
        raise ArgumentError, "loose variable index #{term[1]} at binder depth #{bound_depth}" if tag == "var" && term[1] >= bound_depth
        [tag, term[1]]
      when "const"
        exact_arity!(term, 3, tag)
        levels = term[2]
        raise ArgumentError, "constant levels must be an array" unless levels.is_a?(Array)
        levels.each { |level| natural!(level, "universe level") }
        [tag, encode_name(term[1]), levels]
      when "app"
        exact_arity!(term, 3, tag)
        [tag, encode_term(term[1], depth + 1, bound_depth), encode_term(term[2], depth + 1, bound_depth)]
      when "lam", "pi"
        unless term.length == 3 || term.length == 5
          raise ArgumentError, "#{tag} expects 3 or 5 fields"
        end
        base = [tag, encode_term(term[1], depth + 1, bound_depth), encode_term(term[2], depth + 1, bound_depth + 1)]
        if term.length == 3
          base
        else
          info = term[4]
          raise ArgumentError, "invalid binder info" unless Terms::BINDER_INFO.include?(info)
          [*base, encode_name(term[3]), info]
        end
      when "let"
        unless (4..6).cover?(term.length)
          raise ArgumentError, "let expects 4, 5, or 6 fields"
        end
        name = term.length >= 5 ? term[4] : Names::StructuredName.anonymous
        nondep = term.length == 6 ? term[5] : false
        raise ArgumentError, "let nondep flag must be Boolean" unless nondep == true || nondep == false
        [tag, encode_term(term[1], depth + 1, bound_depth),
         encode_term(term[2], depth + 1, bound_depth),
         encode_term(term[3], depth + 1, bound_depth + 1), encode_name(name), nondep]
      else
        raise ArgumentError, "unsupported expression tag #{tag.inspect}"
      end
    end

    def encode_name(name)
      components = if name.is_a?(Names::StructuredName)
        name.components
      elsif name.is_a?(String)
        canonical_string_name(name)
      else
        raise ArgumentError, "name must be a String or StructuredName"
      end
      wire = components.map do |kind, value|
        case kind
        when :str
          raise ArgumentError, "name string component must be valid UTF-8" unless value.is_a?(String) && value.encoding == Encoding::UTF_8 && value.valid_encoding?
          ["str", value]
        when :num
          natural!(value, "name numeric component")
          ["num", value]
        else
          raise ArgumentError, "invalid name component kind"
        end
      end
      { "components" => wire }
    rescue NoMethodError
      raise ArgumentError, "malformed StructuredName"
    end

    def canonical_string_name(name)
      raise ArgumentError, "name must be valid UTF-8" unless name.encoding == Encoding::UTF_8 && name.valid_encoding?
      return [] if name == "[anonymous]"

      parts = Names.components(name).map { |part| [part.is_a?(Integer) ? :num : :str, part] }
      structured = Names::StructuredName.from_components(parts)
      structured.to_s == name ? parts : [[:str, name]]
    end

    def exact_arity!(term, arity, tag)
      raise ArgumentError, "#{tag} expects exactly #{arity} fields" unless term.length == arity
    end

    def natural!(value, label)
      raise ArgumentError, "#{label} must be a nonnegative Integer" unless value.is_a?(Integer) && value >= 0
    end

    def rejected(message) = Result.new(status: :rejected, message: message)

    def merge_results(prepared, valid_results)
      iterator = valid_results.each
      prepared.map { |_, error| error || iterator.next }
    end
  end
end
