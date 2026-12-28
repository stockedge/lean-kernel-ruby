# frozen_string_literal: true

module MiniLean
  module Delta
    private

    # 通常の定義には高さを使う。opaque ヒントは展開を後回しにする。
    # 本体を公開しない opaque 宣言はそもそも候補に登録しない。
    def register_hint(name, hint)
      priority = case hint
                 when :abbrev then 2**32
                 when :opaque then -1
                 when 0...2**32 then hint
                 else raise Error, "invalid reducibility hint"
                 end
      @priorities[name] = priority
    end

    # 定義の手前まで β・ζ 簡約を進め、未使用の引数には触れない。
    def expose_head(term)
      loop do
        head, args = spine(term)
        case head
        in ["lam", _, body] if !args.empty?
          consumed = 1
          while consumed < args.size && body.first == "lam"
            body = body[2]
            consumed += 1
          end
          term = app(substitute_many(body, args.take(consumed)), *args.drop(consumed))
        in ["let", _, value, body]
          term = app(substitute(body, value), *args)
        in ["mdata", _, body]
          term = app(body, *args)
        else
          return [term, head, args]
        end
      end
    end

    def priority(head)
      return unless head.first == "const" && @priorities.key?(head[1])
      @priorities[head[1]] if @values.key?(head) || @schemes[head[1]]&.last
    end

    def congruent_calls?(left, right, xs, ys, ctx)
      return false if xs.empty? || xs.size != ys.size
      # ここで失敗しても、引数を捨てる関数なら展開後に一致し得る。
      @comparisons.arguments_match?(left, right, ctx) do
        xs.zip(ys).all? { |x, y| equal_terms?(x, y, ctx) }
      end
    end

    def same_head?(f, g)
      return true if f == g
      return false unless f[1] == g[1] && f[2].size == g[2].size
      f[2].zip(g[2]).all? { |u, v| Levels.equal?(u, v) }
    end

    # レコードから関数を取り出せるなら、反対側の定義をまだ展開しない。
    def projected_call(head, args, ctx)
      return unless head.first == "proj"
      field = reduce_projection(*head.drop(1), ctx)
      app(field, *args) if field
    end

    def lazy_delta(left, right, ctx)
      loop do
        @budget&.tick
        left, f, xs = expose_head(left)
        right, g, ys = expose_head(right)
        return [left, left] if @comparisons.same_syntax?(left, right)
        if @lean_nat && (@eager_reduce || !(@comparisons.has_local?(left) || @comparisons.has_local?(right)))
          x = literal_call(f, xs, ctx)
          y = literal_call(g, ys, ctx)
          if (x && x != left) || (y && y != right)
            left = x || left
            right = y || right
            next
          end
        end
        a = priority(f)
        b = priority(g)
        return [left, right] unless a || b

        if a && !b && (projected = projected_call(g, ys, ctx))
          right = projected
          next
        elsif b && !a && (projected = projected_call(f, xs, ctx))
          left = projected
          next
        end

        regular = a && b && a.between?(0, 2**32 - 1)
        if regular && same_head?(f, g) && congruent_calls?(left, right, xs, ys, ctx)
          return [left, left]
        end

        left = app(lookup(f, body: true), *xs) if a && (!b || a >= b)
        right = app(lookup(g, body: true), *ys) if b && (!a || b >= a)
      end
    end
  end
end
