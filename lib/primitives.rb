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

    def install_primitives
      n = const("Nat")
      inductive({ "Bool" => [sort(1), { "Bool.false" => const("Bool"), "Bool.true" => const("Bool") }] })
      OPERATIONS.each_key do |op|
        result = %w[beq ble].include?(op) ? const("Bool") : n
        declare("Nat.#{op}", pi(n, pi(n, result)))
      end
    end

    private

    # 公式 Prelude では演算の再帰定義も環境にある。数値なら展開前に計算する。
    def literal_call(head, args, ctx)
      return unless head.first == "const" && args.size.between?(1, 2)
      name = head[1]
      return unless name.start_with?("Nat.") && @schemes.key?(name)
      primitive(name, args, ctx)
    end

    def primitive(name, args, ctx)
      if name == "MiniLean.scalar" && args.one?
        code = numeric_operand(args.first, ctx)
        return unless code.first == "nat"
        n = code.last
        valid = n <= 0x10ffff && !n.between?(0xd800, 0xdfff)
        return app(const("UInt32.ofNat"), nat(valid ? n : 0))
      end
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
