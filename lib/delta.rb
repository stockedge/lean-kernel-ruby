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

    def declaration_hint(name)
      case height = @priorities.fetch(name)
      when -1 then :opaque
      when 2**32 then :abbrev
      else height
      end
    end

    # 連続する λ に左から引数を割り当て、余った引数は結果に適用する。
    def beta_apply(head, args)
      consumed = 1
      body = head[2]
      while consumed < args.size && body.first == "lam"
        body = body[2]
        consumed += 1
      end
      app(substitute_many(body, args.take(consumed)), *args.drop(consumed))
    end

    # 定義の手前まで β・ζ 簡約を進め、未使用の引数には触れない。
    def expose_head(term)
      depth = @budget&.depth
      loop do
        head, args = spine(term)
        # whnf_core は適用全体の次に、その関数部分を一度調べる。
        @budget&.tick unless args.empty?
        case head
        in ["lam", _, _, *] if !args.empty?
          @budget&.enter
          term = beta_apply(head, args)
        in ["let", _, value, body, *]
          @budget&.enter
          term = app(substitute(body, value), *args)
        in ["mdata", _, body]
          @budget&.enter
          term = app(body, *args)
        else
          return [term, head, args]
        end
      end
    ensure
      @budget.restore(depth) if depth
    end

    def priority(head)
      return unless head.first == "const" && @priorities.key?(head[1])
      scheme = @schemes[head[1]]
      return @priorities[head[1]] if scheme && scheme.last && scheme.first.size == head[2].size
      @priorities[head[1]] if @values.key?(head)
    end

    def congruent_calls?(left, right, xs, ys, ctx)
      return false if xs.empty? || xs.size != ys.size
      # ここで失敗しても、引数を捨てる関数なら展開後に一致し得る。
      @comparisons.arguments_match?(left, right, ctx) do
        # 同じ定義を展開する直前は、外側の app（最後の引数）から調べる。
        (xs.size - 1).downto(0).all? { |i| equal_terms?(xs[i], ys[i], ctx) }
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

    # x.i と y.i の比較。x と y を別々に最後まで計算する前に共通の定義を探す。
    def matching_projections?(left, right, ctx)
      return false unless [left, right] in [["proj", name, index, x], ["proj", ^name, ^index, y]]

      subjects = lazy_delta(x, y, ctx)
      return subjects unless subjects.is_a?(Array)

      a, b = subjects
      field_a = constructor_field(name, index, a)
      field_b = constructor_field(name, index, b)
      return equal_terms?(field_a, field_b, ctx) if field_a && field_b

      equal_terms?(a, b, ctx)
    end

    # 同じ文脈の簡約ループで、引数まで同じ状態に戻ったときだけ循環と判断する。
    def check_unfold_cycle(seen, key)
      raise DepthExceeded, "cyclic definition unfolding" if seen.key?(key)
      seen[key] = true
    end

    # 判定できたら真偽値、ほかの比較規則が必要なら簡約後の二項を返す。
    def lazy_delta(left, right, ctx)
      seen = nil
      loop do
        # 公式の whnf_core は左右の式に一回ずつ入る。
        @budget&.tick
        left, f, xs = expose_head(left)
        @budget&.tick
        right, g, ys = expose_head(right)
        return true if @comparisons.same_syntax?(left, right)
        return true if nat_zero?(left) && nat_zero?(right)
        return false if left.first == "nat" && right.first == "nat"
        if (x = predecessor(left)) && (y = predecessor(right))
          left, right = x, y
          next
        end
        if @lean_nat && (@eager_reduce || !(@comparisons.has_local?(left) || @comparisons.has_local?(right)))
          return equal_terms?(x, right, ctx) if (x = literal_call(f, xs, ctx))
          return equal_terms?(left, y, ctx) if (y = literal_call(g, ys, ctx))
        end
        a = priority(f)
        b = priority(g)
        # 両側の射影から同じ定義が現れれば、展開前に引数を比較できる。
        if !a && !b && (f.first == "proj" || g.first == "proj")
          return true if matching_projections?(left, right, ctx)
          x = projected_call(f, xs, ctx)
          y = projected_call(g, ys, ctx)
          if x || y
            return yield(x || left, y || right) if block_given?
            return equal_terms?(x || left, y || right, ctx)
          end
        end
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
          return true
        end

        if !@remaining_delta && ((a && @restrictions.key?(f[1])) || (b && @restrictions.key?(g[1])))
          seen ||= {}
          check_unfold_cycle(seen, [@comparisons.syntax_id(left), @comparisons.syntax_id(right)])
        end
        left = app(lookup(f, body: true), *xs) if a && (!b || a >= b)
        right = app(lookup(g, body: true), *ys) if b && (!a || b >= a)
      end
    end
  end
end
