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
    def projected_call(term, head, ctx)
      return unless head.first == "proj"
      reduced = core_child(term, ctx)
      reduced unless @comparisons.same_syntax?(term, reduced)
    end

    # x.i と y.i の比較。x と y を別々に最後まで計算する前に共通の定義を探す。
    def matching_projections?(left, right, ctx)
      return false unless [left, right] in [["proj", name, index, x], ["proj", ^name, ^index, y]]

      # 射影の対象は、まず定義の展開だけを一段ずつ試す。
      subjects = unfold_pair(x, y, ctx, projection: true)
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

    # 射影と succ の除去が交互に続いても、比較の呼び出しを積み重ねない。
    NextPair = Data.define(:left, :right)

    def lazy_delta(left, right, ctx)
      # 最初は両側を調べ、以降は定義を開いた側だけを簡約する。
      left = core_child(left, ctx, true)
      right = core_child(right, ctx, true)
      unfold_pair(left, right, ctx, projection: false)
    end

    def unfold_pair(left, right, ctx, projection:)
      seen = nil
      loop do
        # β 簡約や定義の展開で、両辺が同じ種類の束縛式になることがある。
        return true if @comparisons.known_equal?(left, right, ctx)
        quick = quick_compare(left, right, ctx)
        return quick unless quick.nil?
        f, xs = spine(left)
        g, ys = spine(right)
        unless projection
          return true if nat_zero?(left) && nat_zero?(right)
          return false if left.first == "nat" && right.first == "nat"
          if (x = predecessor(left)) && (y = predecessor(right))
            return NextPair.new(x, y)
          end
          if @lean_nat && (@eager_reduce || !(@comparisons.has_local?(left) || @comparisons.has_local?(right)))
            return equal_terms?(x, right, ctx) if (x = literal_call(f, xs, ctx))
            return equal_terms?(left, y, ctx) if (y = literal_call(g, ys, ctx))
          end
        end
        a = priority(f)
        b = priority(g)
        # 両側の射影から同じ定義が現れれば、展開前に引数を比較できる。
        if !projection && !a && !b && (f.first == "proj" || g.first == "proj")
          return true if matching_projections?(left, right, ctx)
          # この段階では射影の反対側も含めて両辺を調べ直す。
          x = core_child(left, ctx)
          y = core_child(right, ctx)
          unless @comparisons.same_syntax?(left, x) && @comparisons.same_syntax?(right, y)
            return NextPair.new(x, y)
          end
        end
        return [left, right] unless a || b

        if a && !b && (projected = projected_call(right, g, ctx))
          right = projected
          next
        elsif b && !a && (projected = projected_call(left, f, ctx))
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
        left = core_child(app(lookup(f, body: true), *xs), ctx, true) if a && (!b || a >= b)
        right = core_child(app(lookup(g, body: true), *ys), ctx, true) if b && (!a || b >= a)
      end
    end
  end
end
