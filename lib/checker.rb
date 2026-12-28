# frozen_string_literal: true

require_relative "terms"
require_relative "reduction"

module MiniLean
  class Checker
    include Terms
    include Reduction

    def initialize
      @types = {}
      @values = {}
    end

    # 型と本体の検査が両方済むまで、名前を環境に加えない。
    def declare(name, type, value = nil, levels: [])
      key = const(name, *levels)
      raise Error, "duplicate: #{name}" if @types.key?(key)
      universe(type)
      check(value, type) unless value.nil?
      @types[key] = type
      @values[key] = value if value
      key
    end

    def check(term, expected, context = [])
      actual = infer(term, context)
      return true if equal_terms?(actual, expected, context)

      raise Error, "expected #{expected.inspect}, inferred #{actual.inspect}"
    end

    def universe(type, context = [])
      case whnf(infer(type, context))
      in ["sort", u] then u
      else raise Error, "expected a type: #{type.inspect}"
      end
    end

    # context[0] は直近の束縛。各型はその束縛を追加する直前の文脈で保存する。
    def infer(term, context = [])
      case term
      in ["sort", Integer => u] if u >= 0
        sort(u + 1)
      in ["nat", Integer => n] if n >= 0
        @types.fetch(const("Nat")) { raise Error, "Nat missing" }
        const("Nat")
      in ["const", name, _]
        @types.fetch(term) { raise Error, "unknown: #{name}" }
      in ["var", Integer => i] if i >= 0 && i < context.size
        shift(context[i], i + 1)
      in ["pi", domain, body]
        u = universe(domain, context)
        v = universe(body, [domain, *context])
        sort(v.zero? ? 0 : [u, v].max) # imax u v
      in ["lam", domain, body]
        universe(domain, context)
        pi(domain, infer(body, [domain, *context]))
      in ["app", fn, arg]
        apply_type(whnf(infer(fn, context)), arg, context)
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
