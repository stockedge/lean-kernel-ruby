# frozen_string_literal: true

module MiniLean
  # 数値記法で使う型クラス。辞書は一つのフィールドを持つ帰納型として検査する。
  module NumericClasses
    private

    def install_numeric_classes
      polymorphic("outParam", [:u], pi(sort(:u), sort(:u)), lam(sort(:u), var(0)), hint: 1)
      a, b, c, i = Array.new(4) { local }
      n = const("Nat")
      alpha = [a, sort(Levels.succ(:u)), "α"]
      beta = [b, sort(Levels.succ(:v)), "β"]
      result = app(const("outParam", Levels.succ(Levels.succ(:w))), sort(Levels.succ(:w)))
      gamma = [c, result, "γ"]

      dictionary("OfNat", "ofNat", [:u], [alpha, [i, n, "n"]], a)
      dictionary("Add", "add", [:u], [alpha], pi(a, pi(a, a)))
      dictionary("Div", "div", [:u], [alpha], pi(a, pi(a, a)))
      dictionary("Mod", "mod", [:u], [alpha], pi(a, pi(a, a)))
      dictionary("LE", "le", [:u], [alpha], pi(a, pi(a, sort(0))))
      dictionary("NatPow", "pow", [:u], [alpha], pi(a, pi(n, a)))
      dictionary("Pow", "pow", %i[u v], [alpha, beta], pi(a, pi(b, a)))
      dictionary("HAdd", "hAdd", %i[u v w], [alpha, beta, gamma], pi(a, pi(b, c)))
      dictionary("HDiv", "hDiv", %i[u v w], [alpha, beta, gamma], pi(a, pi(b, c)))
      dictionary("HMod", "hMod", %i[u v w], [alpha, beta, gamma], pi(a, pi(b, c)))
      dictionary("HPow", "hPow", %i[u v w], [alpha, beta, gamma], pi(a, pi(b, c)))
      install_nat_instances(n)

      # 同じ演算を、引数や結果の型を別々に指定できる辞書へ移す。
      lift_operation("instHAdd", [alpha], "Add", "add", "HAdd", [a, a, a], %i[u u u])
      lift_operation("instHDiv", [alpha], "Div", "div", "HDiv", [a, a, a], %i[u u u])
      lift_operation("instHMod", [alpha], "Mod", "mod", "HMod", [a, a, a], %i[u u u])
      lift_operation("instPowNat", [alpha], "NatPow", "pow", "Pow", [a, n], [:u, 0])
      lift_operation("instHPow", [alpha, beta], "Pow", "pow", "HPow", [a, b, a], %i[u v u])
    end

    def dictionary(name, field, levels, params, field_type)
      args = params.map(&:first)
      record = app(const(name, *levels), *args)
      universe = levels.map { |u| Levels.succ(u) }.reduce { |x, y| [:max, x, y] }
      implicit = params.map { |x, type, label| [x, type, label, :implicit] }
      ctor = close(implicit, pi(field_type, record, name: field))
      family = close(params, sort(universe))
      inductive({ name => [family, { "#{name}.mk" => ctor }] }, levels: levels, parameters: args.size)

      instance = local
      receiver = [instance, record, "self", :instImplicit]
      # OfNat の数値は明示引数。型引数は呼び出し側で推論できる。
      implicit[-1] = params.last if name == "OfNat"
      type = close(implicit + [receiver], field_type)
      body = close(params + [receiver], proj(name, 0, instance), "lam")
      polymorphic("#{name}.#{field}", levels, type, body, hint: :abbrev)
    end

    def install_nat_instances(n)
      # n は辞書の型の一部であり、同時に取り出される値でもある。
      type = pi(n, app(const("OfNat", 0), n, var(0)), name: "n")
      body = lam(n, app(const("OfNat.mk", 0), n, var(0), var(0)), name: "n")
      polymorphic("instOfNatNat", [], type, body, hint: 1)
      polymorphic("instAddNat", [], app(const("Add", 0), n),
                  app(const("Add.mk", 0), n, const("Nat.add")), hint: 2)
      declare("Nat.instDiv", app(const("Div", 0), n), app(const("Div.mk", 0), n, const("Nat.div")))
      declare("Nat.instMod", app(const("Mod", 0), n), app(const("Mod.mk", 0), n, const("Nat.mod")))
      polymorphic("instNatPowNat", [], app(const("NatPow", 0), n),
                  app(const("NatPow.mk", 0), n, const("Nat.pow")), hint: 4)
    end

    def lift_operation(name, params, source, field, target, args, target_levels)
      levels = %i[u v].take(params.size)
      types = params.map(&:first)
      instance, x, y = Array.new(3) { local }
      bindings = params.map { |t, type, label| [t, type, label, :implicit] }
      bindings << [instance, app(const(source, *levels), *types), "inst", :instImplicit]
      call = app(const("#{source}.#{field}", *levels), *types, instance, x, y)
      operation = close([[x, args[0], "a"], [y, args[1], "b"]], call, "lam")
      type = close(bindings, app(const(target, *target_levels), *args))
      body = close(bindings, app(const("#{target}.mk", *target_levels), *args, operation), "lam")
      polymorphic(name, levels, type, body, hint: 1)
    end
  end
end
