# frozen_string_literal: true

module MiniLean
  module Quotient
    KINDS = { "Quot" => :type, "Quot.mk" => :ctor, "Quot.lift" => :lift, "Quot.ind" => :ind }.freeze

    # 同名の公理を登録しても、商型の計算規則は有効にならない。
    def quotient_initialized? = !!@quotient_initialized

    # quot_is_stuck と同様に、majorをwhnfしてから判定callbackへ渡す。
    # callbackの結果はそのまま返す。この補助判定は計算規則の初期化状態を参照しない。
    def quotient_is_stuck(term, ctx = [], whnf: nil, is_stuck: nil, &callback)
      callback = is_stuck || callback
      raise ArgumentError, "expected an is_stuck callback" unless callback.respond_to?(:call)

      head, args = spine(term)
      return unless head.first == "const" && %w[Quot.lift Quot.ind].include?(head[1])

      major_index = head[1] == "Quot.lift" ? 5 : 4
      return if args.size <= major_index

      normalize = whnf || ->(major) { self.whnf(major, ctx) }
      callback.call(normalize.call(args[major_index]))
    end
    alias quot_is_stuck quotient_is_stuck

    # 公式の quotDecl は四つの定数を一度だけ登録する。
    # 教材用 Prelude では、別の公理 Quot.sound も同時に用意する。
    def install_quotient(include_sound: true)
      return if @quotient_initialized

      check_equality_family
      KINDS.each_key { |name| check_name(name) }
      closed_declaration!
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

    # Lean.finalizeImport は Init.Prelude が商型を用意したと仮定する。
    # 宣言を登録する install_quotient と違い、ここでは計算規則のフラグだけを変える。
    def finalize_quotient_import(has_imports:)
      @quotient_initialized = has_imports
    end

    def check_equality_family
      # 未登録の Eq は unknownConstant、登録済みだが形が異なる Eq は other。
      eq = constant_info("Eq")
      quotient_error("environment does not have 'Eq' type") unless eq.kind == :inductive
      quotient_error("unexpected number of universe params at 'Eq' type") unless eq.levels.one?
      constructors = eq.details.fetch(:constructors)
      quotient_error("unexpected number of constructors for 'Eq' type") unless constructors.one?
      u = eq.levels.first
      expected = pi(sort(u), pi(var(0), pi(var(1), sort(0))))
      # 公式版の診断はこの場合も "expected" と表記する。
      quotient_error("'Eq' has an expected type") unless Levels.same_tree?(Terms.structure(eq.type), expected)

      # 名前は問わず、結論の左右に同じ束縛変数を要求する。
      constructor = constant_info(constructors.first)
      u = constructor.levels.first
      target = app(const("Eq", u), var(1), var(0), var(0))
      refl = pi(sort(u), pi(var(0), target))
      unless Levels.same_tree?(Terms.structure(constructor.type), refl)
        quotient_error("unexpected type for 'Eq' type constructor")
      end
    end

    def quotient_error(reason)
      raise Error, "failed to initialize quot module, #{reason}"
    end

    def declare_quotient(include_sound)
      a, r, b, f, x, y, p, q = Array.new(8) { local }
      relation = pi(a, pi(a, sort(0), name: "a"), name: "a")
      alpha = [a, sort(:u), "α", "implicit"]
      base = [alpha, [r, relation, "r"]]
      quotient = app(const("Quot", :u), a, r)
      mk = app(const("Quot.mk", :u), a, r)
      # quot.cpp の add_core と同様、内部で組み立てた四つの型だけを直接登録する。
      # 通常の polymorphic を通すと型検査のたびにハートビートを消費する。
      levels = [:u].freeze
      @schemes["Quot"] = [levels, close(base, sort(:u)), nil]
      @schemes["Quot.mk"] = [levels, close(base, pi(a, quotient, name: "a")), nil]

      # lift と ind は商の値から関係 r を推論できる。
      implicit_base = [alpha, [r, relation, "r", "implicit"]]
      # lift は、関連する二つの代表元が同じ像を持つ証拠を要求する。
      images = app(const("Eq", :v), b, app(f, x), app(f, y))
      respects = close([[x, a, "a"], [y, a, "b"]], pi(app(r, x, y), images, name: "a"))
      inputs = implicit_base + [[b, sort(:v), "β", "implicit"], [f, pi(a, b, name: "a"), "f"],
                                [local, respects, "a"]]
      lift = close(inputs, pi(quotient, b, name: "a"))
      @schemes["Quot.lift"] = [%i[u v].freeze, lift, nil]

      predicate = pi(quotient, sort(0), name: "a")
      case_mk = close([[x, a, "a"]], app(p, app(mk, x)))
      induction = implicit_base + [[p, predicate, "β", "implicit"], [local, case_mk, "mk"], [q, quotient, "q"]]
      @schemes["Quot.ind"] = [levels, close(induction, app(p, q)), nil]

      return unless include_sound
      equality = app(const("Eq", :u), quotient, app(mk, x), app(mk, y))
      # Prelude の公理では、無名の矢印にエラボレータ由来の名前が付く。
      anon = "a._@._internal._hyg.0"
      rel = pi(a, pi(a, sort(0), name: anon), name: anon)
      args = [alpha, [r, rel, "r", "implicit"], [x, a, "a", "implicit"], [y, a, "b", "implicit"]]
      sound = close(args, pi(app(r, x, y), equality, name: anon))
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
