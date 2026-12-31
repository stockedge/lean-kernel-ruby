# frozen_string_literal: true

require_relative "lean_syntax_parser"
require_relative "elaboration"
require_relative "prelude"
require_relative "official_lean_verifier"
require_relative "tactics"
require_relative "tactic_script"

module MiniLean
  class LearningRepl
    def initialize(checker: Prelude.new, output: $stdout, verifier: OfficialLeanVerifier.new,
                   tactics: Tactics::Registry.default)
      @checker = checker
      @elaborator = Elaborator.new(checker)
      @parser = LeanSyntaxParser.new
      @macros = SurfaceMacros.new
      @verifier = verifier
      @tactics = tactics
      @output = output
    end

    attr_reader :checker, :macros

    def register_macro(name, arity:, &block) = macros.register(name, arity: arity, &block)
    def register_tactic(name, &implementation) = @tactics.register(name, &implementation)

    # Returns the line result for embedding; errors are rendered and the session continues.
    def process_line(line)
      source = line.strip
      return nil if source.empty? || source.start_with?("--")

      case source
      when /\A#check\s+(.+)\z/m
        surface = macros.expand(@parser.parse(Regexp.last_match(1)))
        term, type = @elaborator.elaborate(surface)
        emit("#{term.inspect} : #{type.inspect}")
        [:check, term, type]
      when /\A#reduce\s+(.+)\z/m
        surface = macros.expand(@parser.parse(Regexp.last_match(1)))
        term, = @elaborator.elaborate(surface)
        reduced = normalize(term)
        emit("normal form: #{reduced.inspect}")
        [:reduce, reduced]
      when /\A#whnf\s+(.+)\z/m
        surface = macros.expand(@parser.parse(Regexp.last_match(1)))
        term, = @elaborator.elaborate(surface)
        reduced = checker.whnf(term)
        emit("whnf: #{reduced.inspect}")
        [:whnf, reduced]
      when /\A#trace\s+(.+)\z/m
        surface = macros.expand(@parser.parse(Regexp.last_match(1)))
        result = nil
        checker.with_learning_trace do |trace|
          term, type = @elaborator.elaborate(surface)
          reduced = checker.whnf(term)
          result = { term: term, type: type, whnf: reduced, events: trace.events.dup.freeze }.freeze
          emit("項: #{term.inspect}")
          emit("型: #{type.inspect}")
          emit("弱頭簡約結果: #{reduced.inspect}")
          emit(trace.render_japanese)
        end
        [:trace, result]
      when /\A#prove\s+(.+)\s+:=\s+by\s+(.+)\z/m
        surface = macros.expand(@parser.parse(Regexp.last_match(1)))
        goal, = @elaborator.elaborate(surface)
        checker.universe(goal)
        proof = Tactics::Proof.new(checker, goal, tactics: @tactics)
        term = Tactics::Script.new(@tactics).run(proof, Regexp.last_match(2))
        verification = proof.verify(verifier: @verifier)
        emit("証明項: #{term.inspect}")
        emit_verification(verification)
        [:prove, { goal: goal, term: term, verification_status: verification.status,
                   verification_message: verification.message }.freeze]
      when /\A#verify\s+(.+)\z/m
        surface = macros.expand(@parser.parse(Regexp.last_match(1)))
        term, type = @elaborator.elaborate(surface)
        result = @verifier.verify(term: term, type: type)
        emit("official Lean verification: #{result.status} (#{result.message})")
        [:verify, result.status, result.message]
      else
        raise LeanSyntaxParser::ParseError, "expected #check, #reduce, #whnf, #trace, #prove, or #verify command"
      end
    rescue Error, Tactics::Error, LeanSyntaxParser::ParseError, ArgumentError => error
      emit("error: #{error.message}")
      [:error, error.message]
    end

    def run(input: $stdin, prompt: true)
      loop do
        if prompt
          @output.print("lean> ")
          @output.flush
        end
        line = input.gets
        break unless line
        process_line(line)
      end
    end

    private

    def emit_verification(result)
      label = { accepted: "受理", rejected: "拒否", unavailable: "利用不可" }.fetch(result.status)
      emit("公式 Lean 検証: #{label} (#{result.message})")
    end

    def normalize(term, context = [])
      loop do
        head = checker.whnf(term, context)
        case head
        in ["lam" | "pi", domain, body, *metadata]
          return [head[0], normalize(domain, context), normalize(body, [domain, *context]), *metadata]
        in ["app", function, argument]
          function = normalize(function, context)
          argument = normalize(argument, context)
          rebuilt = ["app", function, argument]
          reduced = checker.whnf(rebuilt, context)
          return rebuilt if reduced == rebuilt
          term = reduced
        else
          return head
        end
      end
    end

    def emit(text) = @output.puts(text)
  end
end
