# frozen_string_literal: true

module MiniLean
  module ScalarLogic
    private

    def install_scalar_logic
      p, q, r, h = Array.new(4) { local }
      pair = [[p, sort(0), "p"], [q, sort(0), "q"]]
      both = app(const("And"), p, q)
      either = app(const("Or"), p, q)
      family = close(pair, sort(0))
      intro = close(pair, pi(p, pi(q, both)))
      inductive({ "And" => [family, { "And.intro" => intro }] }, parameters: 2)
      %w[left right].zip([p, q]).each_with_index do |(name, field), i|
        declare("And.#{name}", close(pair, pi(both, field)),
                close(pair, lam(both, proj("And", i, var(0))), "lam"))
      end
      choices = { "Or.inl" => close(pair, pi(p, either)), "Or.inr" => close(pair, pi(q, either)) }
      inductive({ "Or" => [family, choices] }, parameters: 2)
      args = pair + [[r, sort(0), "r"], [h, either, "h"]]
      left, right = local, local
      args += [[left, pi(p, r), "left"], [right, pi(q, r), "right"]]
      elim = app(const("Or.rec"), p, q, lam(either, r), left, right, h)
      theorem("Or.elim", close(args, r), close(args, elim, "lam"))
      install_logical_decisions(pair, p, q, both, either)
      install_decision_proof(p, h)
      install_strict_order
    end

    def verdict(goal, accepted, proof)
      value = const(accepted ? "Bool.true" : "Bool.false")
      app(const("Decidable.intro"), goal, value, proof)
    end

    def split_decision(goal, p, decision, yes, no)
      app(const("dite", 1), app(const("Decidable"), goal), p, decision,
          lambda_of(p, &yes), lambda_of(app(const("Not"), p), &no))
    end

    # p ∧ q は片方の反例で否定できる。p ∨ q の否定には両方の反例が要る。
    def install_logical_decisions(pair, p, q, both, either)
      dp, dq = local, local
      args = pair + [[dp, app(const("Decidable"), p), "dp"], [dq, app(const("Decidable"), q), "dq"]]
      reject = lambda do |side, neg|
        proof = lambda_of(both) { |h| app(neg, app(const("And.#{side}"), p, q, h)) }
        verdict(both, false, proof)
      end
      first_true = lambda do |hp|
        split_decision(both, q, dq,
                       ->(hq) { verdict(both, true, app(const("And.intro"), p, q, hp, hq)) },
                       ->(nq) { reject.call("right", nq) })
      end
      conjunction = split_decision(both, p, dp, first_true, ->(np) { reject.call("left", np) })
      first_false = lambda do |np|
        neither = lambda do |nq|
          proof = lambda_of(either) { |h| app(const("Or.elim"), p, q, const("False"), h, np, nq) }
          verdict(either, false, proof)
        end
        split_decision(either, q, dq, ->(hq) { verdict(either, true, app(const("Or.inr"), p, q, hq)) }, neither)
      end
      disjunction = split_decision(either, p, dp,
                                   ->(hp) { verdict(either, true, app(const("Or.inl"), p, q, hp)) }, first_false)
      declare("instDecidableAnd", close(args, app(const("Decidable"), both)), close(args, conjunction, "lam"))
      declare("instDecidableOr", close(args, app(const("Decidable"), either)), close(args, disjunction, "lam"))
    end

    # 判定結果を true に書き換えると Bool.Reflects true p は p に簡約される。
    def install_decision_proof(p, h)
      bool = const("Bool")
      result = app(const("Decidable.decide"), p, h)
      eq = app(const("Eq", 1), bool, result)
      motive = lambda_of(bool) { |b| lam(app(eq, b), app(const("Bool.Reflects"), b, p)) }
      base = app(const("Decidable.reflects_decide"), p, h)
      proof = app(const("Eq.rec", 0, 1), bool, result, motive, base, const("Bool.true"))
      args = [[p, sort(0), "p"], [h, app(const("Decidable"), p), "inst"]]
      theorem("of_decide_eq_true", close(args, pi(app(eq, const("Bool.true")), p)), close(args, proof, "lam"))
    end

    def install_strict_order
      n = const("Nat")
      x, y, z, xy, yz = Array.new(5) { local }
      args = [[x, n, "x"], [y, n, "y"]]
      lt = const("Nat.lt")
      sx = next_nat(x)
      declare("Nat.decLt", close(args, app(const("Decidable"), app(lt, x, y))),
              close(args, app(const("Nat.decLe"), sx, y), "lam"))
      # x+1 ≤ y を出発点に、y ≤ z の step ごとに右辺を一つ増やす。
      args += [[z, n, "z"], [xy, app(lt, x, y), "xy"], [yz, app(lt, y, z), "yz"]]
      motive = lambda_of(n) { |i| lam(le_term(y, i), le_term(sx, i)) }
      step = lambda_of(n) { |i| lam(le_term(y, i), app(const("Nat.le.step"), sx, i)) }
      lifted = app(const("Nat.le.step"), next_nat(y), z, yz)
      bound = app(lower_successors(y, next_nat(z)), lifted)
      proof = app(const("Nat.le.rec"), y, motive, xy, step, z, bound)
      theorem("Nat.lt_trans", close(args, app(lt, x, z)), close(args, proof, "lam"))
    end
  end
end
