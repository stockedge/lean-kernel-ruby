# frozen_string_literal: true

require_relative "nat_reduction"
require_relative "delta"
require_relative "comparison_cache"

module MiniLean
  module Reduction
    include NatReduction
    include Delta

    # 弱頭正規形。λ の内側には入らず、関数の形が見えたら止まる。
    def whnf(term, ctx = [])
      # 注釈の除去と、すでに弱頭正規形の式の判別は whnf_core の外で行う。
      while term in ["mdata", _, body]
        term = body
      end
      return term if %w[sort pi nat str].include?(term.first)
      return term if term.first == "var" && !ctx[term[1]].is_a?(Context::LocalDefinition)
      return term if term.first == "fvar" && !@locals[term]&.at(1)

      return whnf_core(term, ctx) unless %w[app proj let].include?(term.first) ||
                                         (term.first == "const" && @comparisons)

      with_comparisons do |cache|
        cache.reduced_head(term, ctx) { whnf_core(term, ctx) }
      end
    end

    private def whnf_core(term, ctx)
      # 代入後は whnf_core の中で処理を続ける。結果が Π でも一段分を数える。
      loop do
        case term.first
        when "let"
          term = expand_lets(term)
        when "mdata"
          @budget&.enter
          term = term[2]
        when "app"
          return reduce_spine(term, ctx) if @lean_nat
          head, args = spine(term)
          break unless head.first == "lam"
          whnf_core(head, ctx)
          @budget&.enter
          term = beta_apply(head, args)
        else
          break
        end
      end
      case term
      in ["var", i] if ctx[i].is_a?(Context::LocalDefinition)
        whnf(shift(ctx[i].value, i + 1), ctx)
      in ["fvar", _]
        value = @locals[term]&.at(1)
        value ? whnf(value, ctx) : term
      in ["const", _, _]
        unfold_constants(term, ctx)
      in ["proj", name, i, value]
        field = reduce_projection(name, i, value, ctx)
        field ? whnf(field, ctx) : term
      in ["app", fn, arg]
        reduce_call(whnf(fn, ctx), arg, ctx)
      else term
      end
    end

    # 別名を一段たどる操作では再帰の深さを増やさず、計算量と中断だけを確認する。
    private def unfold_constants(term, ctx)
      seen = nil
      while term.first == "const"
        body = lookup(term, body: true)
        return term unless body
        if body.first == "const"
          # 検査を省略した入力では、別名が自分に戻ることもある。
          seen ||= {}
          raise DepthExceeded, "cyclic alias: #{term[1]}" if seen.key?(term[1])
          seen[term[1]] = true
        end
        @budget&.tick
        term = body
      end
      whnf(term, ctx)
    end

    # 単独の式では宇宙パラメータの宣言を要求しない。例外は呼び出し側で扱える。
    def kernel_whnf(term, ctx = [])
      reduction_query(ctx) { whnf(term, ctx) }
    end

    def kernel_is_def_eq?(left, right, ctx = [])
      reduction_query(ctx) { equal_terms?(left, right, ctx) }
    end

    def kernel_is_def_eq_guarded?(left, right, ctx = [])
      kernel_is_def_eq?(left, right, ctx)
    rescue Error
      false
    end

    # 検査済みの項を比較する。型の整合性も必要な入口は check。
    def equal_terms?(left, right, ctx = [])
      return true if left.equal?(right)
      with_comparisons do |cache|
        cache.equivalent?(left, right, ctx) { compare_terms(left, right, ctx) }
      end
    end

    private

    # 最初の注釈は呼び出し元で開いた。続く注釈は Ruby のスタックを使わずにたどる。
    # 二項比較では両側に注釈がある間だけ進み、片側だけになったら通常の比較に戻す。
    def under_metadata(left, right = nil)
      depth = @budget&.depth
      while left in ["mdata", _, _]
        break if right && !(right in ["mdata", _, _])
        @budget&.enter
        left = left[2]
        right = right[2] if right
      end
      yield left, right
    ensure
      @budget.restore(depth) if depth
    end

    # 単独の簡約で unsafe の本体を読めても、宣言を追加する権限は変えない。
    def reduction_query(ctx, &query)
      previous = @reducing
      @reducing = true
      kernel_query(ctx, &query)
    ensure
      @reducing = previous
    end

    # 外側の検査だけがキャッシュを作る。例外で抜けても次の検査には残さない。
    def with_comparisons
      outermost = @comparisons.nil?
      @comparisons ||= ComparisonCache.new
      yield @comparisons
    ensure
      @comparisons = nil if outermost
    end

    # 射影と succ の除去が交互に続いても、比較の呼び出しを積み重ねない。
    NextPair = Data.define(:left, :right)

    def compare_terms(left, right, ctx)
      loop do
        result = compare_once(left, right, ctx)
        return result unless result.is_a?(NextPair)

        @budget&.tick
        left, right = result.left, result.right
        return true if @comparisons.same_syntax?(left, right)
      end
    end

    def compare_once(left, right, ctx)
      # 公式の quick_is_def_eq と同じく、同じ束縛形式と Sort は先に比較する。
      case [left, right]
      in [["nat" | "str", _], ["nat" | "str", _]]
        # 同じリテラルなら構造比較で既に成功している。
        return false
      in [["sort", u], ["sort", v]]
        return Levels.equal?(u, v)
      in [[tag, d, x, *], [^tag, e, y, *]] if %w[lam pi].include?(tag)
        # 束縛名と暗黙引数の指定だけが違う場合は、内部の比較を繰り返さない。
        return true if @comparisons.same_syntax?(d, e) && @comparisons.same_syntax?(x, y)
        return compare_binders(left, right, ctx)
      in [["mdata", _, x], ["mdata", _, y]]
        return under_metadata(x, y) { |a, b| equal_terms?(a, b, ctx) }
      else
        if right == const("Bool.true") && (@eager_reduce || !@comparisons.has_local?(left))
          return true if whnf(left, ctx) == right
        end
        proof_result = compare_proofs(left, right, ctx)
        return proof_result unless proof_result.nil?
      end

      reduced = lazy_delta(left, right, ctx) { |x, y| NextPair.new(x, y) }
      return reduced unless reduced.is_a?(Array)
      left, right = reduced
      a = whnf(left, ctx)
      b = whnf(right, ctx)
      return true if @comparisons.same_syntax?(a, b)
      return true if nat_zero?(a) && nat_zero?(b)
      offset = cancel_offsets(a, b)
      return offset unless offset.nil?

      if a.first == "app" && b.first == "app"
        f, xs = spine(a)
        g, ys = spine(b)
        return true if equal_terms?(f, g, ctx) && xs.size == ys.size &&
                       xs.each_index.all? { |i| equal_terms?(xs[i], ys[i], ctx) }
      end
      return true if record_eta?(b, a, ctx) || record_eta?(a, b, ctx)
      # String.ofList が未展開なら、リテラル側を同じ呼び出しの形に揃える。
      # 公式の try_string_lit_expansion と同様、左右どちらでも展開後の式を先に置く。
      return NextPair.new(expand_string(a.last), b) if a.first == "str" && string_of_list?(b)
      return NextPair.new(expand_string(b.last), a) if b.first == "str" && string_of_list?(a)
      return true if unit_like?(a, b, ctx)
      case [a, b]
      in [["sort", u], ["sort", v]]
        Levels.equal?(u, v)
      in [["const", n, us], ["const", ^n, vs]]
        us.size == vs.size && us.zip(vs).all? { |u, v| Levels.equal?(u, v) }
      in [["proj", n, i, x], ["proj", ^n, ^i, y]]
        equal_terms?(x, y, ctx)
      in [[tag, d, x, *], [^tag, e, y, *]] if %w[lam pi].include?(tag)
        compare_binders(a, b, ctx)
      in [["lam", d, x, *], _]
        eta_equal?(d, x, b, ctx)
      in [_, ["lam", d, y, *]]
        eta_equal?(d, y, a, ctx)
      else false
      end
    end

    def compare_binders(left, right, ctx)
      tag = left.first
      while [left, right] in [[^tag, d, x, *], [^tag, e, y, *]]
        # 同じ構文なら比較器に再入しない。局所変数には右辺の型を使う。
        return false unless @comparisons.same_syntax?(d, e) || equal_terms?(d, e, ctx)
        ctx = [e, *ctx]
        left, right = x, y
      end
      equal_terms?(left, right, ctx)
    end

    # f x y を左から部分適用すると、y が届く前に f の再帰定義を
    # 展開してしまう。引数を保持したまま先頭だけを簡約する。
    def reduce_spine(term, ctx)
      seen = nil
      loop do
        term, head, args = expose_head(term)
        return whnf(term, ctx) if args.empty?
        if head.first == "const"
          # 再帰子が関数を返す場合も、残りの引数を付けて同じループで進む。
          if head[1] == "Nat.rec" && args.size >= 4
            fn = app(head, *args.take(3))
            n = whnf(args[3], ctx)
            result = nat_step(head, fn, args[1], args[2], n)
            # 分岐を選べないとき、調査用に展開した主引数を元の式へ書き戻さない。
            return term unless result
            term = app(result, *args.drop(4))
            next
          end
          # 一般の再帰子も、主引数より後の引数を計算規則の右辺に渡す。
          # 中途半端な適用を先に簡約すると、返された関数の展開順が変わる。
          if (rec = @recursors[head[1]])
            return term if args.size < rec.arity
            result = reduce_recursor(head, args.take(rec.arity), ctx, apply_rule: true)
            return term unless result
            record_unfold(head[1])
            return whnf(app(result, *args.drop(rec.arity)), ctx)
          end
          value = literal_call(head, args, ctx)
          return value if value
          if priority(head)
            if @restrictions.key?(head[1]) && !@remaining_delta
              seen ||= {}
              check_unfold_cycle(seen, @comparisons.syntax_id(term))
            end
            term = app(lookup(head, body: true), *args)
            next
          end
        end
        if (projected = projected_call(head, args, ctx))
          term = projected
          next
        end
        fn = whnf(head, ctx)
        if fn != head
          term = app(fn, *args)
          next
        end
        return args.reduce(fn) { |f, arg| reduce_call(f, arg, ctx) }
      end
    end

    def reduce_call(fn, arg, ctx)
      case fn
      in ["lam", _, body, *]
        whnf_core(substitute(body, arg), ctx) # β の結果も簡約器の内部で調べる
      in ["app", ["const", "Nat.add", []], x]
        reduce_add(x, arg, ctx)
      in ["app", ["app", ["app", ["const", "Nat.rec", _] => head, _], zero], step]
        n = whnf(arg, ctx)
        result = nat_step(head, fn, zero, step, n)
        result ? whnf(result, ctx) : app(fn, arg)
      else
        term = app(fn, arg)
        head, args = spine(term)
        return term unless head.first == "const"
        name = head[1]
        result = if @recursors.key?(name)
                   reduce_recursor(head, args, ctx)
                 elsif %w[Quot.lift Quot.ind].include?(name)
                   reduce_quotient(name, args, ctx)
                 else
                   primitive(name, args, ctx)
                 end
        record_unfold(name) if result && (@recursors.key?(name) || %w[Quot.lift Quot.ind].include?(name))
        result ? whnf(result, ctx) : term
      end
    end

    # 比較する項は既に検査済み。f x の型を知るために x の証明を
    # 検査し直す必要はない。公開の infer とはキャッシュを共有しない。
    def known_type(term, ctx)
      @comparisons.known_type(term, ctx) { known_type_core(term, ctx) }
    end

    def known_sort(term, ctx)
      kind = known_type(term, ctx)
      kind = whnf(kind, ctx) unless kind.first == "sort"
      reject(:typeExpected, "expected a type", term: term) unless kind.first == "sort"
      kind.last
    end

    # 各値に、それより前の定義を代入してから追加する。最後に本体を一度だけ開く。
    def expand_lets(term)
      values = []
      while term.first == "let"
        @budget&.enter
        values << substitute_many(term[2], values)
        term = term[3]
      end
      substitute_many(term, values)
    end

    def known_type_core(term, ctx)
      case term
      in ["const", String, Array]
        lookup(term, infer_only: true)
      in ["proj", _, _, _]
        projection_type(term, ctx, infer_only: true)
      in ["app", _, _]
        head, args = spine(term)
        type = known_type(head, ctx)
        pending = []
        args.each do |arg|
          # Π が見える間は本体だけをたどる。次の Π が隠れたら一度代入する。
          unless type.first == "pi"
            type = whnf(substitute_many(type, pending), ctx)
            pending.clear
          end
          unless type.first == "pi"
            reject(:funExpected, "expected a function", term: head, application: term)
          end
          pending << arg
          type = type[2]
        end
        substitute_many(type, pending)
      in ["pi" | "lam", _, _, *]
        infer_binders(term, ctx, infer_only: true)
      in ["let", _, _, _, *]
        infer_let(term, ctx, infer_only: true)
      in ["mdata", _, body]
        infer_metadata(body, ctx, infer_only: true)
      else
        # 原子式の規則は共通。known_type の入口で既に一回数えている。
        infer_core(term, ctx)
      end
    end

    def unit_like?(a, b, ctx)
      type = whnf(known_type(a, ctx), ctx)
      head, = spine(type)
      return false unless head.first == "const" && @records[head[1]]&.last == 0
      equal_terms?(type, known_type(b, ctx), ctx)
    end

    def record_eta?(a, b, ctx)
      head, args = spine(a)
      return false unless head.first == "const"
      level_params(head[1]) unless @schemes.key?(head[1]) || @types.key?(head)
      name = @family_details.dig(head[1], :inductive)
      count, ctor, size = @records[name]
      return false unless ctor == head[1] && args.size <= count + size
      type = known_type(a, ctx)
      return false unless equal_terms?(known_type(b, ctx), type, ctx)

      # 部分適用なら両辺に同じ仮引数を補う。既存の引数は新しい束縛の外を指す。
      missing = count + size - args.size
      if missing.positive?
        missing.times do
          return false unless type.first == "pi"
          ctx = [type[1], *ctx]
          type = type[2]
        end
        fresh = missing.times.map { |i| var(missing - i - 1) }
        args = args.map { |arg| shift(arg, missing) } + fresh
        b = app(shift(b, missing), *fresh)
      end
      size.times.all? { |i| equal_terms?(proj(name, i, b), args[count + i], ctx) }
    end

    # ι：自然数の再帰子に、初期値と一段分の関数を渡す。
    def nat_step(head, fn, zero, step, n)
      return unless recursor_levels_match?(head)
      prev = predecessor(n)
      return unless prev || nat_zero?(n)

      record_unfold("Nat.rec")
      prev ? app(step, prev, app(fn, prev)) : zero
    end

    def eta_equal?(domain, body, fn, ctx)
      case whnf(known_type(fn, ctx), ctx)
      in ["pi", other_domain, _, *]
        equal_terms?(domain, other_domain, ctx) &&
          equal_terms?(body, app(shift(fn, 1), var(0)), [domain, *ctx])
      else false
      end
    end

    # h₁ : P と h₂ : P は、P : Prop のとき等しい。
    # nil は通常の比較を続ける合図。異なる命題の証明なら false で確定する。
    def compare_proofs(a, b, ctx)
      type = known_type(a, ctx)
      return nil unless Levels.equal?(known_sort(type, ctx), 0)

      equal_terms?(type, known_type(b, ctx), ctx)
    end
  end
end
