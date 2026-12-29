# frozen_string_literal: true

require_relative "terms"
require_relative "binders"

module MiniLean
  # 二つの環境で同じ型と構築子を使う。証明に必要な補題は公式環境にある。
  module BitVecTerms
    extend Terms
    module_function

    def capacity(width) = app(const("Nat.pow"), nat(2), width)

    def bound
      n = const("Nat")
      forall(n) do |w|
        forall(n) { |x| app(const("Nat.lt"), app(const("Nat.mod"), x, capacity(w)), capacity(w)) }
      end
    end

    def proof
      n = const("Nat")
      lambda_of(n) do |w|
        two_positive = app(const("Nat.zero_lt_succ"), nat(1))
        positive = app(const("Nat.pow_pos"), nat(2), w, two_positive)
        lambda_of(n) { |x| app(const("Nat.mod_lt"), x, capacity(w), positive) }
      end
    end

    def of_nat(lemma)
      n = const("Nat")
      lambda_of(n) do |w|
        lambda_of(n) do |x|
          remainder = app(const("Nat.mod"), x, capacity(w))
          f = app(const("Fin.mk"), capacity(w), remainder, app(lemma, w, x))
          app(const("BitVec.ofFin"), w, f)
        end
      end
    end
  end
end
