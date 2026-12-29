# frozen_string_literal: true

module MiniLean
  module Primitives
    OPERATIONS = {
      "sub" => ->(a, b) { [a - b, 0].max },
      "mul" => :*.to_proc, "pow" => :**.to_proc,
      "div" => ->(a, b) { b.zero? ? 0 : a / b },
      "mod" => ->(a, b) { b.zero? ? a : a % b },
      "gcd" => :gcd.to_proc, "land" => ->(a, b) { a & b },
      "lor" => :|.to_proc, "xor" => :^.to_proc,
      "shiftLeft" => :<<.to_proc, "shiftRight" => :>>.to_proc,
      "beq" => :==.to_proc, "ble" => :<=.to_proc
    }.freeze

    RECURSIVE_OPERATIONS = %w[Nat.sub Nat.mul Nat.pow Nat.beq Nat.ble].freeze

    def install_primitives
      n = const("Nat")
      inductive({ "Bool" => [sort(1), { "Bool.false" => const("Bool"), "Bool.true" => const("Bool") }] })
      install_nat_recursion(n)
      install_nat_comparisons(n)
      @recursive_operations = RECURSIVE_OPERATIONS
      OPERATIONS.each_key do |op|
        next if RECURSIVE_OPERATIONS.include?("Nat.#{op}")
        declare("Nat.#{op}", pi(n, pi(n, n)))
      end
    end

    private

    # 教材用の定義。閉じた数値の演算は primitive で計算し、変数が残るときは
    # 通常の定義展開と Nat.rec の計算規則を使う。
    def install_nat_recursion(n)
      pred = lambda_of(n) { |x| iterate_nat(n, x, nat(0)) { |i, _| i } }
      polymorphic("Nat.pred", [], pi(n, n), pred, hint: 2)

      binary = pi(n, pi(n, n))
      mul = lambda_of(n) do |a|
        lambda_of(n) { |b| iterate_nat(n, b, nat(0)) { |_, acc| app(const("Nat.add"), acc, a) } }
      end
      polymorphic("Nat.mul", [], binary, mul, hint: 2)
      pow = lambda_of(n) do |a|
        lambda_of(n) { |b| iterate_nat(n, b, nat(1)) { |_, acc| app(const("Nat.mul"), acc, a) } }
      end
      polymorphic("Nat.pow", [], binary, pow, hint: 3)
      sub = lambda_of(n) do |a|
        lambda_of(n) { |b| iterate_nat(n, b, a) { |_, acc| app(const("Nat.pred"), acc) } }
      end
      polymorphic("Nat.sub", [], binary, sub, hint: 3)
    end

    def iterate_nat(n, count, initial, result: n)
      step = lambda_of(n) { |i| lambda_of(result) { |acc| yield i, acc } }
      app(const("Nat.rec", 1), lam(n, result), initial, step, count)
    end

    # 左引数で再帰し、右引数を待つ関数を返す。両方が succ なら
    # 一つ前の関数を右引数の前者に適用する。
    def install_nat_comparisons(n)
      bool = const("Bool")
      yes, no = const("Bool.true"), const("Bool.false")
      predicate = pi(n, bool)
      is_zero = lambda_of(n) { |b| iterate_nat(n, b, yes, result: bool) { no } }
      always = lam(n, yes)
      { "Nat.beq" => is_zero, "Nat.ble" => always }.each do |name, base|
        body = lambda_of(n) do |a|
          iterate_nat(n, a, base, result: predicate) do |_, previous|
            lambda_of(n) do |b|
              iterate_nat(n, b, no, result: bool) { |j, _| app(previous, j) }
            end
          end
        end
        polymorphic(name, [], pi(n, predicate), body, hint: 1)
      end
    end

    # 公式 Prelude では演算の再帰定義も環境にある。数値なら展開前に計算する。
    def literal_call(head, args, ctx)
      return unless head.first == "const" && head[2].empty? && args.size.between?(1, 2)
      name = head[1]
      return unless @lean_nat || @recursive_operations&.include?(name)
      # 公式版の reduce_nat は宣言の有無を調べず、宇宙引数を含む定数そのものを照合する。
      primitive(name, args, ctx)
    end

    def primitive(name, args, ctx)
      return unless name.start_with?("Nat.")
      if name == "Nat.succ" && args.one?
        arg = numeric_operand(args.first, ctx)
        return checked_nat(arg.last + 1) if arg.first == "nat"
      end
      op = OPERATIONS[name.delete_prefix("Nat.")]
      return unless args.size == 2 && (op || name == "Nat.add")
      # 左が数値でなければ、右を評価するかは演算の再帰定義に任せる。
      left = numeric_operand(args.first, ctx)
      return unless left.first == "nat"
      right = numeric_operand(args.last, ctx)
      return unless right.first == "nat"
      a, b = left.last, right.last
      return checked_nat(a + b) if name == "Nat.add"
      check_growth(name, a, b) if name == "Nat.pow" || name == "Nat.shiftLeft"
      return nat(0) if name == "Nat.shiftLeft" && a.zero?
      result = op.call(a, b)
      return checked_nat(result) if name == "Nat.mul" || name == "Nat.sub"
      result.is_a?(Integer) ? nat(result) : const("Bool.#{result}")
    end
  end
end
