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

    def same_arguments?(xs, ys, ctx)
      # 同じ定義を展開する直前は、外側の app（最後の引数）から調べる。
      # 引数の数が異なっても、片側が尽きるまでは比較中に例外が起こり得る。
      shared = [xs.size, ys.size].min
      matched = 1.upto(shared).all? { |i| equal_terms?(xs[-i], ys[-i], ctx) }
      matched && xs.size == ys.size
    end

    def same_head?(f, g)
      return true if f.equal?(g)
      return false unless f[1] == g[1] && f[2].size == g[2].size
      f[2].zip(g[2]).all? { |u, v| Levels.equal?(u, v, budget: @budget) }
    end

    # レコードから関数を取り出せるなら、反対側の定義をまだ展開しない。
    def projected_call(term, head, ctx)
      return unless head.first == "proj"
      reduced = core_child(term, ctx)
      reduced unless @comparisons.same_syntax?(term, reduced)
    end

    # 子の比較結果をそのまま返し、成功した子の組も記録する。
    Subcomparison = Data.define(:left, :right)

    # x.i と y.i の比較。x と y を別々に最後まで計算する前に共通の定義を探す。
    def matching_projections?(left, right, ctx)
      return false unless [left, right] in [["proj", name, index, x], ["proj", ^name, ^index, y]]

      # 射影の対象は、まず定義の展開だけを一段ずつ試す。
      subjects = unfold_pair(x, y, ctx, projection: true)
      return true if subjects == true

      a, b = subjects
      # 左から取り出せなければ対象同士を比較する。ここで右の文字列を
      # 展開すると、後で射影自体を簡約するときに同じ文字列をもう一度開いてしまう。
      field_a = constructor_field(name, index, a)
      if field_a
        field_b = constructor_field(name, index, b)
        return compare_projection_parts(field_a, field_b, ctx) if field_b
      end

      compare_projection_parts(a, b, ctx)
    end

    # 公式の is_def_eq_core と同様、既知の一致は使うが、ここでの一致は
    # 登録しない。呼び出し元が射影全体の比較結果を登録する。
    def compare_projection_parts(left, right, ctx)
      return true if @comparisons.known_equal?(left, right, ctx)

      @comparisons.with_comparison_branch { compare_terms(left, right, ctx) }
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

    def compare_after_unfolding(left, right, ctx, projection)
      return true if @comparisons.known_equal?(left, right, ctx)
      result = quick_compare(left, right, ctx)
      return result unless projection

      # 対象が異なっても、取り出したフィールドは等しいことがある。
      result = equal_terms?(result.left, result.right, ctx) if result.is_a?(Subcomparison)
      result == false ? [left, right] : result
    end

    def unfold_pair(left, right, ctx, projection:)
      seen = nil
      # 射影の対象だけは、初回の簡易比較より先に δ 簡約を試す。
      # 展開できなければ、対象の比較は compare_projection_parts が一段深い位置で行う。
      compare_now = !projection
      loop do
        if compare_now
          quick = compare_after_unfolding(left, right, ctx, projection)
          return quick unless quick.nil?
        end
        compare_now = true
        f, xs = spine(left)
        g, ys = spine(right)
        unless projection
          return true if nat_zero?(left) && nat_zero?(right)
          return false if left.first == "nat" && right.first == "nat"
          if (x = predecessor(left)) && (y = predecessor(right))
            return NextPair.new(x, y)
          end
          if @eager_reduce || !(@comparisons.has_local?(left, ctx) || @comparisons.has_local?(right, ctx))
            # 計算後も同じ比較を続ける。途中の組は成功キャッシュに登録しない。
            return NextPair.new(x, right) if (x = literal_call(f, xs, ctx))
            return NextPair.new(left, y) if (y = literal_call(g, ys, ctx))
          end
        end
        # 教材の加算は、両引数がそろったら後続の whnf に一段分の計算を任せる。
        a = textbook_addition_call?(f, xs) ? nil : priority(f)
        b = textbook_addition_call?(g, ys) ? nil : priority(g)
        return [left, right] unless a || b

        if a && !b && (projected = projected_call(right, g, ctx))
          right = projected
          next
        elsif b && !a && (projected = projected_call(left, f, ctx))
          left = projected
          next
        end

        regular = a && b && a.between?(0, 2**32 - 1)
        if regular && f[1] == g[1] && !xs.empty? && !ys.empty?
          # 宇宙引数の不一致も記録する。失敗したら両辺の本体を展開して比較を続ける。
          matched = @comparisons.arguments_match?(left, right, ctx) do
            same_head?(f, g) && same_arguments?(xs, ys, ctx)
          end
          return true if matched
        end

        # 明示heartbeat中は対比較の循環判定を早めず、上限到達を優先する。
        finite_heartbeat = @budget&.heartbeat_limited?
        if !finite_heartbeat && !@remaining_delta &&
           ((a && @restrictions.key?(f[1])) || (b && @restrictions.key?(g[1])))
          seen ||= {}
          check_unfold_cycle(seen, [@comparisons.syntax_id(left), @comparisons.syntax_id(right)])
        end
        left = core_child(app(lookup(f, body: true), *xs), ctx, true) if a && (!b || a >= b)
        right = core_child(app(lookup(g, body: true), *ys), ctx, true) if b && (!a || b >= a)
      end
    end
  end
end
