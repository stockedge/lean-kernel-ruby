# frozen_string_literal: true

require_relative "terms"
require_relative "binders"

module MiniLean
  # Init.Prelude の宣言を使い、開いた変数 n のまま範囲の証明を作る。
  module CharTerms
    extend Terms
    module_function

    def lt(x, y) = app(const("Nat.lt"), x, y)
    def low(n) = lt(n, nat(0xd800))
    def above_gap(n) = lt(nat(0xdfff), n)
    def below_limit(n) = lt(n, nat(0x110000))
    def high(n) = app(const("And"), above_gap(n), below_limit(n))
    def valid(n) = app(const("Or"), low(n), high(n))

    # 閉じた不等式だけを計算で証明する。偽なら refl の型検査に失敗する。
    def prove_lt(x, y)
      decision = app(const("Nat.decLt"), x, y)
      refl = app(const("Eq.refl", 1), const("Bool"), const("Bool.true"))
      app(const("of_decide_eq_true"), lt(x, y), decision, refl)
    end

    def widen(n, limit, proof)
      size = nat(2**32)
      app(const("Nat.lt_trans"), n, limit, size, proof, prove_lt(limit, size))
    end

    def fits_uint32(n, h)
      left = lambda_of(low(n)) { |p| widen(n, nat(0xd800), p) }
      right = lambda_of(high(n)) do |pair|
        upper = app(const("And.right"), above_gap(n), below_limit(n), pair)
        widen(n, nat(0x110000), upper)
      end
      app(const("Or.elim"), low(n), high(n), lt(n, nat(2**32)), h, left, right)
    end

    def pack(n, h)
      bits = app(const("BitVec.ofNatLT"), nat(32), n, fits_uint32(n, h))
      app(const("Char.mk"), app(const("UInt32.ofBitVec"), bits), h)
    end

    def decision(n)
      upper = app(const("instDecidableAnd"), above_gap(n), below_limit(n),
                  app(const("Nat.decLt"), nat(0xdfff), n),
                  app(const("Nat.decLt"), n, nat(0x110000)))
      app(const("instDecidableOr"), low(n), high(n),
          app(const("Nat.decLt"), n, nat(0xd800)), upper)
    end

    def of_nat(constructor)
      zero = nat(0)
      witness = app(const("Or.inl"), low(zero), high(zero), prove_lt(zero, nat(0xd800)))
      fallback = pack(zero, witness)
      lambda_of(const("Nat")) do |n|
        yes = lambda_of(valid(n)) { |h| app(constructor, n, h) }
        no = lam(app(const("Not"), valid(n)), fallback)
        app(const("dite", 1), const("Char"), valid(n), decision(n), yes, no)
      end
    end
  end
end
