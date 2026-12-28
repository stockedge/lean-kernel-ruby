# frozen_string_literal: true

require_relative "terms"
require_relative "context"
require_relative "binders"
require_relative "levels"
require_relative "environment"
require_relative "inductive"
require_relative "recursor"
require_relative "nested"
require_relative "quotient"
require_relative "primitives"
require_relative "reduction"

module MiniLean
  class Checker
    include Terms
    include Context
    include Environment
    include Inductive
    include Quotient
    include Primitives
    include Reduction

    def initialize
      @restrictions = {}
      @safety = :safe
      @locals = {}
      @schemes = {}
      @params = []
      @recursors = {}
      @records = {}
      @containers = {}
      @types = {}
      @values = {}
      @priorities = {}
    end

    # 型と本体の検査が両方済むまで、名前を環境に加えない。
    def declare(name, type, value = nil, levels: [], opaque: false, hint: 0)
      closed_declaration!
      levels.each { |u| validate_level(u) }
      key = const(name, *levels)
      raise Error, "duplicate: #{name}" if @types.key?(key) || @schemes.key?(name)
      universe(type)
      check(value, type) unless value.nil?
      register_hint(name, hint) if value && !opaque
      @types[key] = type
      @values[key] = value if value && !opaque
      key
    end

    def check(term, expected, context = [])
      with_comparisons do
        actual = infer(term, context)
        return true if equal_terms?(actual, expected, context)

        raise Error, "expected #{expected.inspect}, inferred #{actual.inspect}"
      end
    end

    def universe(type, context = [])
      case whnf(infer(type, context), context)
      in ["sort", u] then u
      else raise Error, "expected a type: #{type.inspect}"
      end
    end

    # context[0] は直近の束縛。各型はその束縛を追加する直前の文脈で保存する。
    def infer(term, context = [])
      case term
      in ["fvar", _] then local_entry(term).first
      in ["mdata", _, body] then infer(body, context)
      in ["sort", u]
        validate_level(u)
        sort(Levels.succ(u))
      in ["proj", name, index, value]
        projection_type(name, index, value, context)
      in ["str", String]
        lookup(const("String"))
        const("String")
      in ["nat", Integer => n] if n >= 0
        @types.fetch(const("Nat")) { raise Error, "Nat missing" }
        const("Nat")
      in ["const", String, Array]
        lookup(term)
      in ["var", Integer => i] if i >= 0 && i < context.size
        shift(context[i], i + 1)
      in ["pi", domain, body]
        u = universe(domain, context)
        v = universe(body, [domain, *context])
        sort(Levels.imax(u, v)) # imax u v
      in ["lam", domain, body]
        universe(domain, context)
        pi(domain, infer(body, [domain, *context]))
      in ["app", fn, arg]
        apply_type(whnf(infer(fn, context), context), arg, context)
      in ["let", type, value, body]
        universe(type, context)
        check(value, type, context)
        infer(substitute(body, value), context)
      else
        raise Error, "invalid term: #{term.inspect}"
      end
    end

    private

    def apply_type(fn_type, arg, context)
      case fn_type
      in ["pi", domain, result]
        check(arg, domain, context)
        substitute(result, arg)
      else
        raise Error, "expected a function"
      end
    end
  end
end
