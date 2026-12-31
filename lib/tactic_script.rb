# frozen_string_literal: true

require_relative "tactics"

module MiniLean
  module Tactics
    # Parses a small, closed tactic language. Script words are data passed to
    # the supplied registry; they are never evaluated as Ruby source.
    class Script
      IDENTIFIER = /\A[A-Za-z_][A-Za-z0-9_'.]*\z/

      def initialize(registry)
        raise ArgumentError, "expected a tactic registry" unless registry.is_a?(Registry)

        @registry = registry
      end

      def run(proof, source)
        raise ArgumentError, "expected a tactic proof" unless proof.is_a?(Proof)

        commands = parse(source)
        executor = ->(state, name, arguments) { execute(state, name, arguments) }
        proof.run do
          commands.each { |name, arguments| executor.call(proof, name, arguments) }
        end
      end

      private

      def parse(source)
        raise Error, "tactic script must be a String" unless source.is_a?(String)
        source = source.encode(Encoding::UTF_8)
        text = source.strip
        raise Error, "tactic script is empty" if text.empty?
        raise Error, "tactic script cannot end with a semicolon" if text.end_with?(";")

        text.split(";", -1).map.with_index do |chunk, index|
          words = chunk.strip.split(/\s+/)
          raise Error, "empty tactic command at position #{index + 1}" if words.empty?
          words.each do |word|
            raise Error, "invalid tactic token #{word.inspect}" unless IDENTIFIER.match?(word)
          end
          [words.first.to_sym, words.drop(1)]
        end
      rescue EncodingError
        raise Error, "tactic script must be valid UTF-8"
      end

      def execute(proof, name, arguments)
        case name
        when :intro
          if arguments.empty?
            invoke(name, proof)
          else
            arguments.each { |binder| invoke(name, proof, binder) }
          end
        when :assumption
          raise Error, "assumption accepts at most one hypothesis name" if arguments.length > 1
          invoke(name, proof, *arguments)
        when :exact
          raise Error, "exact expects exactly one hypothesis name" unless arguments.length == 1
          invoke(name, proof, arguments.first)
        when :user
          raise Error, "user tactic requires a Ruby callable and is unavailable in text scripts"
        else
          raise Error, "unknown tactic: #{name}" unless @registry.registered?(name)
          invoke(name, proof, *arguments)
        end
      end

      def invoke(name, proof, *arguments)
        raise Error, "unknown tactic: #{name}" unless @registry.registered?(name)

        @registry.invoke(name, proof, *arguments)
      end
    end
  end
end
