# frozen_string_literal: true

module MiniLean
  module Quotient
    def install_quotient(include_sound: true)
      a, r, b, f, x, y, p, q = Array.new(8) { local }
      relation = pi(a, pi(a, sort(0)))
      base = [[a, sort(:u)], [r, relation]]
      quotient = app(const("Quot", :u), a, r)
      mk = app(const("Quot.mk", :u), a, r)
      polymorphic("Quot", [:u], close(base, sort(:u)))
      polymorphic("Quot.mk", [:u], close(base, pi(a, quotient)))

      # lift は、関連する二つの代表元が同じ像を持つ証拠を要求する。
      images = app(const("Eq", :v), b, app(f, x), app(f, y))
      respects = close([[x, a], [y, a]], pi(app(r, x, y), images))
      inputs = base + [[b, sort(:v)], [f, pi(a, b)], [local, respects]]
      polymorphic("Quot.lift", %i[u v], close(inputs, pi(quotient, b)))

      predicate = pi(quotient, sort(0))
      case_mk = close([[x, a]], app(p, app(mk, x)))
      induction = base + [[p, predicate], [local, case_mk], [q, quotient]]
      polymorphic("Quot.ind", [:u], close(induction, app(p, q)))

      return unless include_sound
      equality = app(const("Eq", :u), quotient, app(mk, x), app(mk, y))
      sound = close(base + [[x, a], [y, a]], pi(app(r, x, y), equality))
      polymorphic("Quot.sound", [:u], sound)
    end

    private

    def reduce_quotient(name, args, ctx)
      arity = name == "Quot.lift" ? 6 : 5
      return unless args.size == arity
      constructor, fields = spine(whnf(args.last, ctx))
      return unless constructor[1] == "Quot.mk" && fields.size == 3
      app(args[3], fields.last)
    end
  end
end
