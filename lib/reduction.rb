# frozen_string_literal: true

require_relative "nat_reduction"
require_relative "delta"
require_relative "comparison_cache"

module MiniLean
  module Reduction
    include NatReduction
    include Delta

    # 弱頭正規形。λ の内側には入らず、関数の形が見えたら止まる。
    def whnf(term, ctx = [])
      case term
      in ["mdata", _, body] then whnf(body, ctx)
      in ["var", i] if ctx[i].is_a?(Context::LocalDefinition)
        whnf(shift(ctx[i].value, i + 1), ctx)
      in ["fvar", _]
        value = local_entry(term).last
        value ? whnf(value, ctx) : term
      in ["const", "Nat.zero", []] if @recursors.key?("Nat.rec") then nat(0)
      in ["const", _, _]
        value = lookup(term, body: true)
        value ? whnf(value, ctx) : term
      in ["proj", name, i, value]
        field = reduce_projection(name, i, value, ctx)
        field ? whnf(field, ctx) : term
      in ["let", _, value, body]
        whnf(substitute(body, value), ctx) # ζ
      in ["app", fn, arg]
        if @lean_nat && fn.first == "app"
          result = literal_call(fn[1], [fn[2], arg], ctx)
          return result if result
        end
        reduce_call(whnf(fn, ctx), arg, ctx)
      else term
      end
    end

    # 検査済みの項を比較する。型の整合性も必要な入口は check。
    def equal_terms?(left, right, ctx = [])
      return true if left == right
      with_comparisons do |cache|
        cache.equivalent?(left, right, ctx) { compare_terms(left, right, ctx) }
      end
    end

    private

    # 外側の検査だけがキャッシュを作る。例外で抜けても次の検査には残さない。
    def with_comparisons
      outermost = @comparisons.nil?
      @comparisons ||= ComparisonCache.new
      yield @comparisons
    ensure
      @comparisons = nil if outermost
    end

    def compare_terms(left, right, ctx)
      left, right = lazy_delta(left, right, ctx)
      return true if left == right
      a = whnf(left, ctx)
      b = whnf(right, ctx)
      return true if a == b
      offset = compare_offsets(a, b, ctx)
      return offset unless offset.nil?
      return true if same_proposition?(a, b, ctx)

      return true if unit_like?(a, b, ctx)
      return true if record_eta?(a, b, ctx) || record_eta?(b, a, ctx)
      case [a, b]
      in [["sort", u], ["sort", v]]
        Levels.equal?(u, v)
      in [["const", n, us], ["const", ^n, vs]]
        us.size == vs.size && us.zip(vs).all? { |u, v| Levels.equal?(u, v) }
      in [["proj", n, i, x], ["proj", ^n, ^i, y]]
        equal_terms?(x, y, ctx)
      in [["app", f, x], ["app", g, y]]
        equal_terms?(f, g, ctx) && equal_terms?(x, y, ctx)
      in [[tag, d, x], [^tag, e, y]] if %w[lam pi].include?(tag)
        equal_terms?(d, e, ctx) && equal_terms?(x, y, [d, *ctx])
      in [["lam", d, x], _]
        eta_equal?(d, x, b, ctx)
      in [_, ["lam", d, y]]
        eta_equal?(d, y, a, ctx)
      else false
      end
    end

    def reduce_call(fn, arg, ctx)
      case fn
      in ["lam", _, body]
        whnf(substitute(body, arg), ctx) # β
      in ["app", ["const", "Nat.add", []], x]
        reduce_add(x, arg, ctx)
      in ["app", ["app", ["app", ["const", "Nat.rec", _], _], zero], step]
        recurse_nat(fn, zero, step, whnf(arg, ctx), ctx)
      else
        term = app(fn, arg)
        head, args = spine(term)
        return term unless head.first == "const"
        name = head[1]
        result = if @recursors.key?(name)
                   reduce_recursor(head, args, ctx)
                 elsif %w[Quot.lift Quot.ind].include?(name)
                   reduce_quotient(name, args, ctx)
                 else
                   primitive(name, args, ctx)
                 end
        result ? whnf(result, ctx) : term
      end
    end

    def unit_like?(a, b, ctx)
      type = whnf(infer(a, ctx), ctx)
      head, = spine(type)
      return false unless head.first == "const" && @records[head[1]]&.last == 0
      equal_terms?(type, infer(b, ctx), ctx)
    end

    def record_eta?(a, b, ctx)
      head, args = spine(a)
      return false unless head.first == "const"
      @records.any? do |name, (count, ctor, size)|
        next false unless head[1] == ctor && args.size == count + size
        next false unless equal_terms?(infer(a, ctx), infer(b, ctx), ctx)
        size.times.all? { |i| equal_terms?(args[count + i], proj(name, i, b), ctx) }
      end
    end

    # ι：自然数の再帰子に、初期値と一段分の関数を渡す。
    def recurse_nat(fn, zero, step, n, ctx)
      case n
      in ["nat", 0] then whnf(zero, ctx)
      in ["app", ["const", "Nat.succ", []], prev]
        whnf(app(step, prev, app(fn, prev)), ctx)
      in ["nat", k]
        prev = nat(k - 1)
        whnf(app(step, prev, app(fn, prev)), ctx)
      else app(fn, n)
      end
    end

    def eta_equal?(domain, body, fn, ctx)
      case whnf(infer(fn, ctx), ctx)
      in ["pi", other_domain, _]
        equal_terms?(domain, other_domain, ctx) &&
          equal_terms?(body, app(shift(fn, 1), var(0)), [domain, *ctx])
      else false
      end
    end

    # h₁ : P と h₂ : P は、P : Prop のとき等しい。
    def same_proposition?(a, b, ctx)
      type = infer(a, ctx)
      kind = whnf(infer(type, ctx), ctx)
      return false unless kind.first == "sort" && Levels.equal?(kind.last, 0)

      equal_terms?(type, infer(b, ctx), ctx)
    end
  end
end
