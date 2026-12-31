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

      def run(proof, source, &observer)
        raise ArgumentError, "expected a tactic proof" unless proof.is_a?(Proof)

        commands = parse(source)
        identity_map = {}.compare_by_identity
        executor = ->(state, name, arguments) { execute(state, name, arguments, observer, identity_map) }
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

      def execute(proof, name, arguments, observer, identity_map)
        case name
        when :intro
          if arguments.empty?
            invoke_observed(proof, "intro", observer, identity_map) { invoke(name, proof) }
          else
            arguments.each do |binder|
              invoke_observed(proof, "intro #{binder}", observer, identity_map) { invoke(name, proof, binder) }
            end
          end
        when :assumption
          command = ( [name, *arguments].join(" ") )
          invoke_observed(proof, command, observer, identity_map) do
            raise Error, "assumption accepts at most one hypothesis name" if arguments.length > 1
            invoke(name, proof, *arguments)
          end
        when :exact
          command = ([name, *arguments].join(" "))
          invoke_observed(proof, command, observer, identity_map) do
            raise Error, "exact expects exactly one hypothesis name" unless arguments.length == 1
            invoke(name, proof, arguments.first)
          end
        when :user
          invoke_observed(proof, ([name, *arguments].join(" ")), observer, identity_map) do
            raise Error, "user tactic requires a Ruby callable and is unavailable in text scripts"
          end
        else
          invoke_observed(proof, ([name, *arguments].join(" ")), observer, identity_map) do
            raise Error, "unknown tactic: #{name}" unless @registry.registered?(name)
            invoke(name, proof, *arguments)
          end
        end
      end

      def invoke_observed(proof, command, observer, identity_map)
        before = observer && proof.trace_goal(identity_map: identity_map)
        begin
          result = yield
          after = observer && proof.trace_goal(identity_map: identity_map)
        rescue StandardError => error
          notify(observer, command, before, nil, error.message) if observer
          raise
        end
        notify(observer, command, before, after)
        result
      end

      def notify(observer, command, before, after, error = nil)
        return unless observer

        event = { command: command.dup.freeze, before: before, after: after }
        event[:error] = error.to_s.dup.freeze unless error.nil?
        observer.call(event.freeze)
      end

      def invoke(name, proof, *arguments)
        raise Error, "unknown tactic: #{name}" unless @registry.registered?(name)

        @registry.invoke(name, proof, *arguments)
      end
    end
  end
end
