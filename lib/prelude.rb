# frozen_string_literal: true

require_relative "checker"
require_relative "fixed_width"

module MiniLean
  # Eq・Subtype・List も利用者の定義と同じ帰納型検査を通す。
  class Prelude < Checker
    include FixedWidth

    def initialize(nat_max_bytes: NatSize.configured_bytes)
      super(nat_max_bytes: nat_max_bytes)
      n = declare("Nat", sort(1))
      declare("Nat.add", pi(n, pi(n, n)))
      install_recursion(n)
      install_equality(:u)
      install_subtype(:u)
      install_quotient
      install_primitives
      install_strings
    end

    private

    def install_strings
      list = const("List", :u)
      element = sort(Levels.succ(:u))
      empty = forall(element) { |a| app(list, a) }
      cons = forall(element) { |a| pi(a, pi(app(list, a), app(list, a))) }
      constructors = { "List.nil" => empty, "List.cons" => cons }
      inductive({ "List" => [pi(element, element), constructors] }, parameters: 1, levels: [:u])
      install_fixed_width
      install_string_record
    end

    def install_recursion(n)
      # C : Nat → Sort u, z : C 0, s : (i : Nat) → C i → C (i+1)
      motive = pi(n, sort(:u))
      zero = app(var(0), nat(0))
      successor = app(const("Nat.add"), var(1), nat(1))
      step = pi(n, pi(app(var(2), var(0)), app(var(3), successor)))
      result = pi(n, app(var(3), var(0)))
      rec_type = pi(motive, pi(zero, pi(step, result)))
      polymorphic("Nat.rec", [:u], rec_type)
    end

    def install_equality(u)
      eq = const("Eq", u)
      family = pi(sort(u), pi(var(0), pi(var(1), sort(0))))
      refl = pi(sort(u), pi(var(0), app(eq, var(1), var(0), var(0))))
      inductive({ "Eq" => [family, { "Eq.refl" => refl }] }, parameters: 2, levels: [u])
      polymorphic("rfl", [u], refl, const("Eq.refl", u))
    end

    def install_subtype(u)
      predicate = pi(var(0), sort(0))
      subtype = const("Subtype", u)
      family = pi(sort(u), pi(predicate, sort([:max, 1, u])))
      # A, p, a, h の順に導入。h : p a の直前は a=0, p=1, A=2。
      evidence = app(var(1), var(0))
      result = app(subtype, var(3), var(2))
      ctor = pi(sort(u), pi(predicate, pi(var(1), pi(evidence, result))))
      inductive({ "Subtype" => [family, { "Subtype.mk" => ctor }] }, parameters: 2, levels: [u])
      a, p, x = Array.new(3) { local }
      fields = [[a, sort(u)], [p, pi(a, sort(0))], [x, app(subtype, a, p)]]
      value = proj("Subtype", 0, x)
      polymorphic("Subtype.val", [u], close(fields, a), close(fields, value, "lam"))
      property = proj("Subtype", 1, x)
      polymorphic("Subtype.property", [u], close(fields, app(p, value)), close(fields, property, "lam"))
    end
  end
end
