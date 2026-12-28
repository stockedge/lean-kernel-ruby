# frozen_string_literal: true

require_relative "checker"

module MiniLean
  # 信頼する定数の型も declare を通す。等式は必要な具体レベルごとに登録する。
  class Prelude < Checker
    def initialize
      super
      n = declare("Nat", sort(1))
      declare("Nat.add", pi(n, pi(n, n)))
      install_recursion(n)
      (0..2).each { |u| install_equality(u) }
      [1, 2].each { |u| install_subtype(u) }
    end

    private

    # C : Nat → Type, z : C 0, s : (i : Nat) → C i → C (i+1)
    def install_recursion(n)
      motive = pi(n, sort(1))
      zero = app(var(0), nat(0))
      successor = app(const("Nat.add"), var(1), nat(1))
      step = pi(n, pi(app(var(2), var(0)), app(var(3), successor)))
      result = pi(n, app(var(3), var(0)))
      declare("Nat.rec", pi(motive, pi(zero, pi(step, result))))
    end

    def install_equality(u)
      # (A : Sort u) → A → A → Prop
      eq = declare("Eq", pi(sort(u), pi(var(0), pi(var(1), sort(0)))), levels: [u])
      # (A : Sort u) → (x : A) → Eq A x x
      refl = pi(sort(u), pi(var(0), app(eq, var(1), var(0), var(0))))
      declare("Eq.refl", refl, levels: [u])
      declare("rfl", refl, levels: [u])
    end

    def install_subtype(u)
      predicate = pi(var(0), sort(0))
      subtype = declare("Subtype", pi(sort(u), pi(predicate, sort(u))), levels: [u])
      # A, p, a, h の順に導入。h : p a の直前は a=0, p=1, A=2。
      evidence = app(var(1), var(0))
      result = app(subtype, var(3), var(2))
      ctor = pi(sort(u), pi(predicate, pi(var(1), pi(evidence, result))))
      declare("Subtype.mk", ctor, levels: [u])
    end
  end
end
