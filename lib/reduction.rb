# frozen_string_literal: true

module MiniLean
  module Reduction
    # 弱頭正規形。λ の内側には入らず、関数の形が見えたら止まる。
    def whnf(term)
      case term
      in ["const", _, _] if @values.key?(term)
        whnf(@values.fetch(term)) # δ
      in ["let", _, value, body]
        whnf(substitute(body, value)) # ζ
      in ["app", fn, arg]
        reduce_call(whnf(fn), arg)
      else term
      end
    end

    # 検査済みの項を比較する。型の整合性も必要な入口は check。
    def equal_terms?(left, right, ctx = [])
      a = whnf(left)
      b = whnf(right)
      return true if a == b
      return true if same_proposition?(a, b, ctx)

      case [a, b]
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

    private

    def reduce_call(fn, arg)
      case fn
      in ["lam", _, body]
        whnf(substitute(body, arg)) # β
      in ["app", ["const", "Nat.add", []], x]
        case [whnf(x), whnf(arg)]
        in [["nat", m], ["nat", n]] then nat(m + n)
        in [a, ["nat", 0]] then a
        else app(fn, arg)
        end
      in ["app", ["app", ["app", ["const", "Nat.rec", []], _], zero], step]
        recurse_nat(fn, zero, step, whnf(arg))
      else app(fn, arg)
      end
    end

    # ι：自然数の再帰子に、初期値と一段分の関数を渡す。
    def recurse_nat(fn, zero, step, n)
      case n
      in ["nat", 0] then whnf(zero)
      in ["nat", k]
        prev = nat(k - 1)
        whnf(app(step, prev, app(fn, prev)))
      else app(fn, n)
      end
    end

    def eta_equal?(domain, body, fn, ctx)
      case whnf(infer(fn, ctx))
      in ["pi", other_domain, _]
        equal_terms?(domain, other_domain, ctx) &&
          equal_terms?(body, app(shift(fn, 1), var(0)), [domain, *ctx])
      else false
      end
    end

    # h₁ : P と h₂ : P は、P : Prop のとき等しい。
    def same_proposition?(a, b, ctx)
      type = infer(a, ctx)
      return false unless whnf(infer(type, ctx)) == sort(0)

      equal_terms?(type, infer(b, ctx), ctx)
    end
  end
end
