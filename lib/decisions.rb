# frozen_string_literal: true

module MiniLean
  module Decisions
    private

    # Bool.Reflects false p = ¬p、Bool.Reflects true p = p。
    def install_decisions
      prop = sort(0)
      bool = const("Bool")
      inductive({ "False" => [prop, {}] })
      declare("Not", pi(prop, prop), lambda_of(prop) { |p| pi(p, const("False")) })
      reflects = lambda_of(bool) do |b|
        lambda_of(prop) { |p| app(const("Bool.rec", 1), lam(bool, prop), app(const("Not"), p), p, b) }
      end
      declare("Bool.Reflects", pi(bool, pi(prop, prop)), reflects)

      p, b, h = local, local, local
      dec = app(const("Decidable"), p)
      parameter = [p, prop, "p"]
      fields = [[b, bool, "decide"], [h, app(const("Bool.Reflects"), b, p), "reflects_decide"]]
      ctor = close([[p, prop, "p", :implicit], *fields], dec)
      inductive({ "Decidable" => [close([parameter], sort(1)), { "Decidable.intro" => ctor }] }, parameters: 1)
      args = [parameter, [h, dec, "self", :instImplicit]]
      decide = app(const("Decidable.decide"), p, h)
      proof = app(const("Bool.Reflects"), decide, p)
      declare("Decidable.decide", close(args, bool), close(args, proj("Decidable", 0, h), "lam"))
      declare("Decidable.reflects_decide", close(args, proof), close(args, proj("Decidable", 1, h), "lam"))
      install_conditionals
      install_nat_decision
    end

    def install_conditionals
      a, p, h, yes, no = Array.new(5) { local }
      common = [[a, sort(:u), "α", :implicit], [p, sort(0), "c"],
                [h, app(const("Decidable"), p), "h", :instImplicit]]
      neg = app(const("Not"), p)
      # dite は選ばれた側に証明を渡す。ite はその証明を使わない関数を渡す。
      motive = lambda_of(const("Bool")) { |b| pi(app(const("Bool.Reflects"), b, p), a) }
      branches = common + [[yes, pi(p, a), "t"], [no, pi(neg, a), "e"]]
      body = app(const("Bool.rec", :u), motive, no, yes, app(const("Decidable.decide"), p, h),
                 app(const("Decidable.reflects_decide"), p, h))
      polymorphic("dite", [:u], close(branches, a), close(branches, body, "lam"))
      values = common + [[yes, a, "t"], [no, a, "e"]]
      body = app(const("dite", :u), a, p, h, lam(p, yes), lam(neg, no))
      polymorphic("ite", [:u], close(values, a), close(values, body, "lam"))
    end

    def install_nat_decision
      n = const("Nat")
      declare("instLENat", app(const("LE", 0), n), app(const("LE.mk", 0), n, const("Nat.le")))
      x, y = local, local
      args = [[x, n, "n"], [y, n, "m"]]
      le = app(const("Nat.le"), x, y)
      test = app(const("Nat.ble"), x, y)
      goal = app(const("Bool.Reflects"), test, le)
      theorem("Nat.ble_reflects_le", close(args, goal), nat_comparison_proof)
      proof = app(const("Nat.ble_reflects_le"), x, y)
      value = app(const("Decidable.intro"), le, test, proof)
      declare("Nat.decLe", close(args, app(const("Decidable"), le)), close(args, value, "lam"))
    end

    def le_term(x, y) = app(const("Nat.le"), x, y)
    def next_nat(x) = app(const("Nat.succ"), x)

    def prove_by_nat(goal, base)
      step = lambda_of(const("Nat")) do |i|
        lambda_of(app(goal, i)) { |ih| yield i, ih }
      end
      app(const("Nat.rec", 0), goal, base, step)
    end

    # 0 ≤ m は refl から右辺を m 回増やす。両辺が succ なら一つずつ外す。
    def nat_comparison_proof
      n = const("Nat")
      zero = const("Nat.zero")
      goal = lambda_of(n) do |x|
        forall(n) { |y| app(const("Bool.Reflects"), app(const("Nat.ble"), x, y), le_term(x, y)) }
      end
      base = prove_by_nat(lambda_of(n) { |y| le_term(zero, y) }, app(const("Nat.le.refl"), zero)) do |i, ih|
        app(const("Nat.le.step"), zero, i, ih)
      end
      prove_by_nat(goal, base) do |x, ih|
        inner = lambda_of(n) do |y|
          app(const("Bool.Reflects"), app(const("Nat.ble"), next_nat(x), y), le_term(next_nat(x), y))
        end
        prove_by_nat(inner, lower_successors(x, zero)) do |y, _|
          lift_reflection(x, y, app(ih, y))
        end
      end
    end

    # succ x ≤ y の証明から、y = 0 なら False、y = succ j なら x ≤ j を得る。
    def lower_successors(x, y)
      n = const("Nat")
      result = app(const("Nat.rec", 1), lam(n, sort(0)), const("False"),
                   lambda_of(n) { |j| lam(sort(0), le_term(x, j)) })
      motive = lambda_of(n) { |i| lam(le_term(next_nat(x), i), app(result, i)) }
      transition = lambda_of(n) { |i| pi(app(result, i), le_term(x, i)) }
      impossible = app(const("False.rec", 0), lam(const("False"), le_term(x, const("Nat.zero"))))
      advance = prove_by_nat(transition, impossible) { |i, _| app(const("Nat.le.step"), x, i) }
      step = lambda_of(n) { |i| lam(le_term(next_nat(x), i), app(advance, i)) }
      app(const("Nat.le.rec"), next_nat(x), motive, app(const("Nat.le.refl"), x), step, y)
    end

    # 判定が真なら両辺を増やし、偽なら反例の両辺を減らして矛盾を導く。
    def lift_reflection(x, y, proof)
      sx, sy = next_nat(x), next_nat(y)
      motive = lambda_of(const("Bool")) do |b|
        reflects = const("Bool.Reflects")
        pi(app(reflects, b, le_term(x, y)), app(reflects, b, le_term(sx, sy)))
      end
      no = lambda_of(app(const("Not"), le_term(x, y))) do |deny|
        lambda_of(le_term(sx, sy)) { |h| app(deny, app(lower_successors(x, sy), h)) }
      end
      target = lambda_of(const("Nat")) { |i| lam(le_term(x, i), le_term(sx, next_nat(i))) }
      step = lambda_of(const("Nat")) { |i| lam(le_term(x, i), app(const("Nat.le.step"), sx, next_nat(i))) }
      yes = app(const("Nat.le.rec"), x, target, app(const("Nat.le.refl"), sx), step, y)
      app(const("Bool.rec", 0), motive, no, yes, app(const("Nat.ble"), x, y), proof)
    end
  end
end
