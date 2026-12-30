# frozen_string_literal: true

require_relative "checker"
require_relative "fixed_width"
require_relative "numeric_classes"
require_relative "decisions"
require_relative "scalar_logic"

module MiniLean
  # Eq・Subtype・List も利用者の定義と同じ帰納型検査を通す。
  class Prelude < Checker
    include FixedWidth
    include NumericClasses
    include Decisions
    include ScalarLogic

    def initialize(nat_max_bytes: NatSize.configured_bytes)
      # 通常の whnf では巨大な加算も一段で表示できるようにする。
      super(lean_nat: false, nat_max_bytes: nat_max_bytes)
      # 公式のインポート済み Prelude に相当する固定の宣言だけを標準上限で構築する。
      # Char.ofNat のゼロの証明もここで検査し、利用者の式には指定上限を適用する。
      @nat_max_bytes = NatSize::DEFAULT_BYTES
      n = const("Nat")
      constructors = { "Nat.zero" => n, "Nat.succ" => pi(n, n, name: "n") }
      inductive({ "Nat" => [sort(1), constructors] })
      install_addition(n)
      install_equality(:u_1)
      polymorphic("eagerReduce", [:u], pi(sort(:u), pi(var(0), var(1))),
                  lam(sort(:u), lam(var(0), var(0))))
      install_subtype(:u)
      install_quotient
      install_primitives
      install_numeric_classes
      install_strings
      @nat_max_bytes = nat_max_bytes
    end

    private

    # add x 0 = x、add x (succ y) = succ (add x y)。
    # Nat.rec の分岐には直前の数と、その数までの計算結果が渡される。
    def install_addition(n)
      body = lambda_of(n) do |x|
        lambda_of(n) do |y|
          iterate_nat(n, y, x) { |_, sum| app(const("Nat.succ"), sum) }
        end
      end
      # Lean の Nat.add 型に残る kernel annotation。型検査では本体を通常の教育用
      # 再帰定義のまま使い、引数照合とキャッシュでは注釈付きの型を保持する。
      borrowed_key = { "str" => { "pre" => "anonymous", "str" => "borrowed" } }
      borrowed = ["mdata", [[borrowed_key, { "ofBool" => { "v" => true } }]], n]
      binder = "a._@._internal._hyg.0"
      polymorphic("Nat.add", [], pi(borrowed, pi(borrowed, n, name: binder), name: binder), body, hint: 1)
      @textbook_add = true
    end

    def install_strings
      list = const("List", :u)
      element = sort(Levels.succ(:u))
      empty = forall(element) { |a| app(list, a) }
      cons = forall(element) { |a| pi(a, pi(app(list, a), app(list, a))) }
      constructors = {
        "List.nil" => pi(element, app(list, var(0)), name: "α", info: :implicit),
        "List.cons" => pi(element,
                          pi(var(0), pi(app(list, var(1)), app(list, var(2)), name: "tail"), name: "head"),
                          name: "α", info: :implicit)
      }
      inductive({ "List" => [pi(element, element, name: "α"), constructors] }, parameters: 1, levels: [:u])
      install_fixed_width
      install_decisions
      install_scalar_logic
      install_char
      install_string_record
    end

    def install_equality(u)
      eq = const("Eq", u)
      hidden_a = "a._@._internal._hyg.0"
      family = pi(sort(u), pi(var(0), pi(var(1), sort(0), name: hidden_a), name: hidden_a), name: "α", info: :implicit)
      refl = pi(sort(u), pi(var(0), app(eq, var(1), var(0), var(0)), name: "a"), name: "α", info: :implicit)
      inductive({ "Eq" => [family, { "Eq.refl" => refl }] }, parameters: 2, levels: [u])
      polymorphic("rfl", [u], refl, const("Eq.refl", u))
    end

    def install_subtype(u)
      predicate = pi(var(0), sort(0))
      subtype = const("Subtype", u)
      hidden_a = "a._@._internal._hyg.0"
      predicate = pi(var(0), sort(0), name: hidden_a)
      family = pi(sort(u), pi(predicate, sort([:max, 1, u]), name: "p"), name: "α", info: :implicit)
      # A, p, a, h の順に導入。h : p a の直前は a=0, p=1, A=2。
      evidence = app(var(1), var(0))
      result = app(subtype, var(3), var(2))
      ctor = pi(sort(u), pi(predicate,
                            pi(var(1), pi(evidence, result, name: "property"), name: "val"),
                            name: "p", info: :implicit), name: "α", info: :implicit)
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
