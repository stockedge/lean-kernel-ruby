# frozen_string_literal: true

module MiniLean
  module NatReduction
    private

    # 教材の省略表示をカーネル照会や宣言検査の結果に混ぜない。
    def with_kernel_arithmetic
      previous = @lean_nat
      comparisons = @comparisons
      @comparisons = nil unless previous
      @lean_nat = true
      yield
    ensure
      @lean_nat = previous
      @comparisons = comparisons
    end

    def textbook_addition?
      @textbook_add && !@lean_nat
    end

    def textbook_addition_call?(head, args)
      textbook_addition? && head == const("Nat.add") && args.size == 2
    end

    def nat_zero?(term)
      case term
      in ["nat", 0] | ["const", "Nat.zero", []] then true
      else false
      end
    end

    # 弱頭簡約だけでは Nat.zero はコンストラクタのまま。演算の入口で数値に読む。
    def numeric_operand(term, ctx)
      result = whnf(term, ctx)
      nat_zero?(result) ? nat(0) : result
    end

    # 加算は右引数で再帰する。弱頭正規形では succ を一段見せれば十分。
    def reduce_add(left, right, ctx)
      case numeric_operand(right, ctx)
      in ["nat", 0]
        numeric_operand(left, ctx)
      in ["nat", n]
        x = numeric_operand(left, ctx)
        return checked_nat(x.last + n) if x.first == "nat"
        app(const("Nat.succ"), add_offset(x, n - 1))
      in ["app", ["const", "Nat.succ", []], pred]
        app(const("Nat.succ"), app(const("Nat.add"), left, pred))
      else
        # 右引数が未知なら省略規則は使えない。呼び出し元で検査済みの本体を開く。
        nil
      end
    end

    def add_offset(base, amount)
      return base if amount.zero?
      return nat(base.last + amount) if base.first == "nat"
      app(const("Nat.add"), base, nat(amount))
    end

    # succ と右側の数値をまとめ、巨大な数を単項表現に展開しない。
    def split_offset(term)
      amount = 0
      loop do
        case term
        in ["nat", n] then return [nat(0), amount + n]
        in ["app", ["const", "Nat.succ", []], pred]
          amount += 1
          term = pred
        in ["app", ["app", ["const", "Nat.add", []], base], ["nat", n]]
          amount += n
          term = base
        else return [term, amount]
        end
      end
    end

    # succ 同士なら中身を計算する前に比較できる。数値同士は一度で比べる。
    def predecessor(term)
      case term
      in ["app", ["const", "Nat.succ", []], argument] then argument
      in ["nat", n] if n.positive? then nat(n - 1)
      else nil
      end
    end

    def cancel_offsets(left, right)
      x, m = split_offset(left)
      return if m.zero?
      y, n = split_offset(right)
      return if n.zero?
      common = [m, n].min
      Reduction::NextPair.new(add_offset(x, m - common), add_offset(y, n - common))
    end
  end
end
