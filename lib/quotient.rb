# frozen_string_literal: true

module MiniLean
  module Quotient
    KINDS = { "Quot" => :type, "Quot.mk" => :ctor, "Quot.lift" => :lift, "Quot.ind" => :ind }.freeze

    # 公式の quotDecl は四つの定数を一度だけ登録する。
    # 教材用 Prelude では、別の公理 Quot.sound も同時に用意する。
    def install_quotient(include_sound: true)
      return if @quotient_initialized

      check_equality_family
      previous = @schemes
      @schemes = previous.dup
      begin
        declare_quotient(include_sound)
        KINDS.each_key { |name| @declaration_kinds[name] = :quotient }
        @quotient_initialized = true
      ensure
        @schemes = previous unless @quotient_initialized
      end
    end

    private

    def check_equality_family
      # 再帰子の分岐表は帰納型の登録時にだけ作られる。
      branches = @recursors.dig("Eq.rec", 3)
      raise Error, "expected inductive Eq with one constructor" unless branches&.one?

      levels, type = @schemes.fetch("Eq")
      raise Error, "expected one universe for Eq" unless levels.one?
      u = levels.first
      expected = pi(sort(u), pi(var(0), pi(var(1), sort(0))))
      raise Error, "invalid Eq type" unless Terms.structure(type) == expected

      # 名前は問わず、結論の左右に同じ束縛変数を要求する。
      _, constructor = @schemes.fetch(branches.keys.first)
      target = app(const("Eq", u), var(1), var(0), var(0))
      refl = pi(sort(u), pi(var(0), target))
      raise Error, "invalid Eq constructor" unless Terms.structure(constructor) == refl
    end

    def declare_quotient(include_sound)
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

    def reduce_quotient(name, args, ctx)
      return unless @quotient_initialized
      arity = name == "Quot.lift" ? 6 : 5
      return unless args.size == arity
      constructor, fields = spine(whnf(args.last, ctx))
      return unless constructor.first == "const" && constructor[1] == "Quot.mk" && fields.size == 3
      app(args[3], fields.last)
    end
  end
end
