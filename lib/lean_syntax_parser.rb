# frozen_string_literal: true

module MiniLean
  # Small recursive-descent parser for the teaching surface syntax.
  class LeanSyntaxParser
    class ParseError < StandardError; end

    Token = Struct.new(:kind, :text, :offset)

    def parse(source)
      @tokens = tokenize(source)
      @position = 0
      expression = if peek("@")
        parse_macro_call
      else
        parse_arrow
      end
      fail_at("unexpected token #{current.text.inspect}") unless current.kind == :eof
      expression
    end

    private

    def tokenize(source)
      tokens = []
      offset = 0
      while offset < source.length
        if (match = /\A\s+/.match(source[offset..]))
          offset += match[0].length
        elsif (match = /\A(?:->|=>)/.match(source[offset..]))
          tokens << Token.new(:symbol, match[0], offset)
          offset += match[0].length
        elsif (match = /\A[0-9]+/.match(source[offset..]))
          tokens << Token.new(:number, match[0], offset)
          offset += match[0].length
        elsif (match = /\A[A-Za-z_][A-Za-z0-9_'.]*/.match(source[offset..]))
          tokens << Token.new(:name, match[0], offset)
          offset += match[0].length
        elsif "() :,.@".include?(source[offset])
          tokens << Token.new(:symbol, source[offset], offset)
          offset += 1
        else
          raise ParseError, "unexpected character #{source[offset].inspect} at column #{offset + 1}"
        end
      end
      tokens << Token.new(:eof, "<end>", source.length)
      tokens
    end

    def parse_arrow
      left = parse_application
      return left unless consume("->")

      right = parse_arrow
      [:pi, "_", left, right]
    end

    def parse_application
      expression = parse_atom
      args = []
      while atom_start?
        args << parse_atom
      end
      args.empty? ? expression : [:app, expression, *args]
    end

    def parse_atom
      if consume("(")
        expression = parse_arrow
        expect(")")
        expression
      elsif peek("fun")
        advance
        name, domain = parse_binder
        expect("=>")
        [:lam, name, domain, parse_arrow]
      elsif peek("forall")
        advance
        name, domain = parse_binder
        expect(",")
        [:pi, name, domain, parse_arrow]
      elsif current.kind == :number
        [:nat, advance.text.to_i]
      elsif current.kind == :name
        name = advance.text
        name == "Type" ? [:sort, 1] : (name == "Prop" ? [:sort, 0] : [:name, name])
      else
        fail_at("expected an expression")
      end
    end

    def parse_binder
      expect("(")
      name = expect_kind(:name).text
      expect(":")
      domain = parse_arrow
      expect(")")
      [name, domain]
    end

    def parse_macro_call
      expect("@")
      name = expect_kind(:name).text
      expect("(")
      args = []
      unless peek(")")
        args << parse_arrow
        args << parse_arrow while consume(",")
      end
      expect(")")
      [:macro, name, *args]
    end

    def atom_start?
      current.kind == :number || current.kind == :name || peek("(")
    end

    def current = @tokens.fetch(@position)
    def advance = @tokens.fetch(@position).tap { @position += 1 }
    def peek(text) = current.text == text
    def consume(text) = peek(text) ? (advance; true) : false

    def expect(text)
      return current if consume(text)
      fail_at("expected #{text.inspect}, found #{current.text.inspect}")
    end

    def expect_kind(kind)
      return advance if current.kind == kind
      fail_at("expected #{kind}, found #{current.text.inspect}")
    end

    def fail_at(message)
      raise ParseError, "#{message} at column #{current.offset + 1}"
    end
  end

  # Macros run only when the complete top-level input is one @name(...) form.
  # The Ruby callback is a trusted extension point and must return surface AST.
  class SurfaceMacros
    Macro = Struct.new(:arity, :transform)

    def initialize
      @macros = {}
    end

    def register(name, arity:, &transform)
      raise ArgumentError, "macro needs a block" unless transform
      raise ArgumentError, "macro arity must be a nonnegative integer" unless arity.is_a?(Integer) && arity >= 0
      raise ArgumentError, "macro already registered: #{name}" if @macros.key?(name)
      @macros[name] = Macro.new(arity, transform)
      self
    end

    def expand(surface)
      return surface unless surface.is_a?(Array) && surface.first == :macro
      name, *args = surface.drop(1)
      macro = @macros.fetch(name) { raise LeanSyntaxParser::ParseError, "unknown macro @#{name}" }
      unless args.length == macro.arity
        raise LeanSyntaxParser::ParseError, "@#{name} expects #{macro.arity} argument(s), got #{args.length}"
      end
      result = macro.transform.call(*args)
      unless valid_surface?(result)
        raise LeanSyntaxParser::ParseError, "@#{name} returned invalid surface syntax"
      end
      result
    end

    private

    def valid_surface?(node)
      return false unless node.is_a?(Array)
      case node.first
      when :name then node.length == 2 && node[1].is_a?(String)
      when :sort then node.length == 2 && node[1].is_a?(Integer) && node[1] >= 0
      when :nat then node.length == 2 && node[1].is_a?(Integer) && node[1] >= 0
      when :app then node.length >= 3 && node.drop(1).all? { |child| valid_surface?(child) }
      when :lam, :pi then node.length == 4 && node[1].is_a?(String) && valid_surface?(node[2]) && valid_surface?(node[3])
      else false
      end
    end
  end
end
