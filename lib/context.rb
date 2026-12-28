# frozen_string_literal: true

module MiniLean
  module Context
    LocalDefinition = Struct.new(:type, :value, :name)
    # 開いた項を調べるための局所仮定。ブロックを抜けたら名前は無効になる。
    def assuming(type, value = nil)
      universe(type)
      check(value, type) unless value.nil?
      x = ["fvar", Object.new]
      @locals[x] = [type, value]
      begin
        yield x
      ensure
        @locals.delete(x)
      end
    end

    private

    # 各定義の型と値は、その名前を追加する前の文脈で検査する。
    def infer_let(term, context)
      definitions = []
      while term.is_a?(Array) && term.first == "let"
        raise Error, "invalid let" unless term.size == 4 || (term.size == 5 && term[4].is_a?(String))
        _, type, value, term, name = term
        universe(type, context)
        check(value, type, context, mismatch_kind: :letTypeMismatch, let_name: name)
        entry = LocalDefinition.new(type, value, name)
        definitions << entry
        context = [entry, *context]
      end
      result = cheap_beta(infer(term, context))
      definitions.reverse_each { |entry| result = close_let(entry, result) }
      result
    end

    # 先頭の λ が引数を選ぶか、すべて捨てる場合だけ簡約する。
    def cheap_beta(type)
      return type unless type.first == "app"
      body, args = spine(type)
      count = 0
      while body.first == "lam" && count < args.size
        body = body[2]
        count += 1
      end
      return type if count.zero?

      if body.first == "var" && body[1] < count
        selected = args.fetch(count - body[1] - 1)
        return app(selected, *args.drop(count))
      end

      # 除去する λ の外の変数は距離だけを調整する。
      lowered = map_vars(body) do |i, depth|
        return type if i >= depth && i < depth + count
        var(i < depth ? i : i - count)
      end
      app(lowered, *args.drop(count))
    end

    # 型に参照が残るときだけ let を保持する。不要なら外側の番号を一段戻す。
    def close_let(entry, result)
      used = false
      lowered = map_vars(result) do |i, depth|
        used = true if i == depth
        var(i > depth ? i - 1 : i)
      end
      used ? bind(entry.type, entry.value, result, name: entry.name) : lowered
    end

    def closed_declaration!
      raise Error, "local context is not empty" unless @locals.empty?
    end

    def local_entry(term)
      @locals.fetch(term) { raise Error, "unknown free variable" }
    end
  end
end
