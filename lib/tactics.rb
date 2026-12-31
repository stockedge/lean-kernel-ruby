# frozen_string_literal: true

require_relative "checker"
require_relative "official_lean_verifier"

module MiniLean
  module Tactics
    class Error < StandardError; end

    Hypothesis = Data.define(:name, :type, :term)

    class Goal
      attr_reader :type, :hypotheses

      def initialize(type, hypotheses, identity_map: nil)
        @type = freeze_copy(type, identity_map)
        @hypotheses = hypotheses.map do |hypothesis|
          Hypothesis.new(freeze_copy(hypothesis.name, identity_map), freeze_copy(hypothesis.type, identity_map),
                         freeze_copy(hypothesis.term, identity_map))
        end.freeze
        freeze
      end

      def hypothesis(name)
        key = name.to_s
        hypotheses.find { |hypothesis| hypothesis.name == key }&.term ||
          raise(Error, "no hypothesis named #{key.inspect}")
      end

      private

      def freeze_copy(value, identity_map)
        case value
        when Array then value.map { |item| freeze_copy(item, identity_map) }.freeze
        when Hash then value.to_h { |key, item| [freeze_copy(key, identity_map), freeze_copy(item, identity_map)] }.freeze
        when String then value.dup.freeze
        else
          return value if value.nil? || value.equal?(true) || value.equal?(false) || value.is_a?(Numeric) || value.is_a?(Symbol)
          return value unless identity_map

          identity_map.fetch(value) do
            copy = value.dup.freeze
            identity_map[value] = copy
          rescue TypeError
            value
          end
        end
      end
    end

    # Tactics only build expressions. Proof#run closes introduced binders and
    # asks the kernel checker to verify the complete term before returning it.
    class Proof
      include Terms

      attr_reader :term

      def initialize(checker, goal, tactics: Registry.default)
        raise ArgumentError, "expected a MiniLean::Checker" unless checker.is_a?(Checker)
        raise ArgumentError, "expected a tactic registry" unless tactics.is_a?(Registry)

        @checker = checker
        @target = goal
        @goal_type = goal
        @registry = tactics
        @introduced = []
        @hypotheses = []
        @solution = nil
        @ran = false
      end

      def run(&script)
        raise Error, "proof script has already run" if @ran
        raise ArgumentError, "expected a proof script block" unless script

        instance_exec(&script)
        raise Error, "proof script left a goal unsolved" unless @solution

        candidate = close(@introduced, @solution, "lam")
        @checker.check(candidate, @target)
        @term = candidate
        @ran = true
        candidate
      end

      # Optional cross-check of the completed proof. The local checker is
      # always run first, including again here in case the returned term was
      # mutated after #run. The verifier result keeps its explicit status:
      # :accepted, :rejected, or :unavailable.
      def verify(verifier: OfficialLeanVerifier.new)
        raise Error, "run the proof locally before official verification" unless @term
        raise ArgumentError, "expected an official Lean verifier" unless verifier.respond_to?(:verify)

        @checker.check(@term, @target)
        result = verifier.verify(term: @term, type: @target)
        statuses = %i[accepted rejected unavailable]
        unless result.respond_to?(:status) && statuses.include?(result.status)
          raise Error, "verifier returned an invalid status"
        end
        result
      end

      def intro(name = nil)
        apply(:intro, name)
      end

      def assumption(name = nil)
        apply(:assumption, name)
      end

      def exact(name)
        apply(:exact, name)
      end

      def user(tactic = nil, &block)
        apply(:user, tactic || block)
      end

      def apply(name, *arguments, &block)
        ensure_open!
        @registry.invoke(name, self, *arguments, &block)
      end

      # Registry extensions use this read-only view and return a term from the
      # current local context. That term remains untrusted until #run checks it.
      def goal
        ensure_open!
        Goal.new(@goal_type, @hypotheses)
      end

      # Read-only trace snapshot. The shared map keeps local identity tokens
      # stable across snapshots without exposing or freezing live tokens.
      def trace_goal(identity_map: {}.compare_by_identity)
        return nil if @solution

        Goal.new(@goal_type, @hypotheses, identity_map: identity_map)
      end

      def introduce!(name = nil)
        ensure_open!
        unless @goal_type.is_a?(Array) && @goal_type.first == "pi"
          raise Error, "intro needs a function (Pi) goal"
        end

        domain, body = @goal_type[1], @goal_type[2]
        binder_name = name || (@goal_type[3] unless @goal_type.size < 5)
        binder_name = binder_name.to_s unless binder_name.nil?
        binder_info = @goal_type.size >= 5 ? @goal_type[4] : :default
        local = ["local", Object.new]
        @introduced << [local, domain, binder_name, binder_info]
        @hypotheses.unshift(Hypothesis.new(binder_name || "x#{@introduced.size - 1}", domain, local))
        @goal_type = substitute(body, local)
        self
      end

      def assume!(name = nil)
        ensure_open!
        hypothesis = if name.nil?
          @hypotheses.find { |candidate| types_definitionally_equal?(candidate.type, @goal_type) }
        else
          selected = @hypotheses.find { |candidate| candidate.name == name.to_s }
          raise Error, "no hypothesis named #{name.to_s.inspect}" unless selected
          unless types_definitionally_equal?(selected.type, @goal_type)
            raise Error, "hypothesis #{name.to_s.inspect} does not have the goal type"
          end
          selected
        end
        raise Error, "no hypothesis has the goal type" unless hypothesis

        solve!(hypothesis.term)
      end

      def exact!(name)
        ensure_open!
        raise Error, "exact expects a hypothesis name" if name.nil?

        hypothesis = @hypotheses.find { |candidate| candidate.name == name.to_s }
        raise Error, "no hypothesis named #{name.to_s.inspect}" unless hypothesis
        unless types_definitionally_equal?(hypothesis.type, @goal_type)
          raise Error, "hypothesis #{name.to_s.inspect} does not have the goal type"
        end

        solve!(hypothesis.term)
      end

      def solve!(candidate)
        ensure_open!
        raise Error, "tactic must return an expression array" unless candidate.is_a?(Array)

        @solution = candidate
        self
      end

      private

      def types_definitionally_equal?(left, right)
        left_closed = close(@introduced, left, "pi")
        right_closed = close(@introduced, right, "pi")
        @checker.kernel_is_def_eq_guarded?(left_closed, right_closed)
      end

      def ensure_open!
        raise Error, "proof is already solved" if @solution
      end
    end

    class Registry
      def initialize
        @tactics = {}
      end

      def register(name, &implementation)
        raise ArgumentError, "expected a tactic implementation block" unless implementation

        key = name.to_sym
        raise ArgumentError, "tactic already registered: #{key}" if @tactics.key?(key)

        @tactics[key] = implementation
        self
      end

      def invoke(name, state, *arguments, &block)
        implementation = @tactics[name.to_sym]
        raise Error, "unknown tactic: #{name}" unless implementation

        implementation.call(state, *arguments, &block)
      rescue ArgumentError => error
        raise Error, "tactic #{name} argument error: #{error.message}"
      end

      def registered?(name) = @tactics.key?(name.to_sym)

      def self.default
        new
          .register(:intro) { |state, name = nil| state.introduce!(name) }
          .register(:assumption) { |state, name = nil| state.assume!(name) }
          .register(:exact) { |state, name| state.exact!(name) }
          .register(:user) do |state, tactic|
            raise Error, "user tactic needs a callable" unless tactic.respond_to?(:call)

            state.solve!(tactic.call(state.goal))
          end
      end
    end
  end
end
