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
      declare("Nat.zero", n, nat(0))
      declare("Nat.succ", pi(n, n))
      inductive({ "Bool" => [sort(1), { "Bool.false" => const("Bool"), "Bool.true" => const("Bool") }] })
      OPERATIONS.each_key do |op|
        result = %w[beq ble].include?(op) ? const("Bool") : n
        declare("Nat.#{op}", pi(n, pi(n, result)))
      end
    end

    private

    def decode_string(chars, ctx)
      text = +""
      loop do
        head, args = spine(whnf(chars, ctx))
        return string(text) if head == const("List.nil", 0)
        return unless head == const("List.cons", 0) && args.size == 3
        code = whnf(app(const("Char.toNat"), args[1]), ctx)
        return unless code.first == "nat"
        text << code.last
        chars = args.last
      end
    end

    # 公式 Prelude では演算の再帰定義も環境にある。数値なら展開前に計算する。
    def literal_call(head, args, ctx)
      return unless head.first == "const" && args.size == 2
      name = head[1]
      return unless name.start_with?("Nat.") && @schemes.key?(name)
      if name == "Nat.add"
        right = whnf(args.last, ctx)
        return reduce_add(args.first, right, ctx) if right.first == "nat"
        return
      end
      return unless OPERATIONS.key?(name.delete_prefix("Nat."))
      primitive(name, args, ctx)
    end

    def primitive(name, args, ctx)
      return decode_string(args.first, ctx) if name == "String.ofList" && args.one?
      if name == "List.utf8Encode" && args.one?
        literal = decode_string(args.first, ctx)
        return literal && byte_array(literal.last)
      end
      if name == "MiniLean.scalar" && args.one?
        code = whnf(args.first, ctx)
        return unless code.first == "nat"
        n = code.last
        valid = n <= 0x10ffff && !n.between?(0xd800, 0xdfff)
        return app(const("UInt32.ofNat"), nat(valid ? n : 0))
      end
      return unless name.start_with?("Nat.")
      if name == "Nat.succ" && args.one?
        arg = whnf(args.first, ctx)
        return checked_nat(arg.last + 1) if arg.first == "nat"
      end
      op = OPERATIONS[name.delete_prefix("Nat.")]
      return unless op && args.size == 2
      values = args.map { |x| whnf(x, ctx) }
      return unless values.all? { |value| value.first == "nat" }
      a, b = values.map(&:last)
      check_growth(name, a, b) if name == "Nat.pow" || name == "Nat.shiftLeft"
      return nat(0) if name == "Nat.shiftLeft" && a.zero?
      result = op.call(a, b)
      return checked_nat(result) if name == "Nat.mul" || name == "Nat.sub"
      result.is_a?(Integer) ? nat(result) : const("Bool.#{result}")
    end
  end
end
