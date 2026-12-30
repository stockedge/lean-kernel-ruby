# frozen_string_literal: true

require_relative "nat_reduction"
require_relative "delta"
require_relative "comparison_cache"
require_relative "kernel_reduction"
require_relative "kernel_reduction_api"

module MiniLean
  module Reduction
    include NatReduction
    include Delta
    include KernelReduction
    include KernelReductionAPI

    # 弱頭正規形。λ の内側には入らず、関数の形が見えたら止まる。
    def whnf(term, ctx = [])
      # 注釈の除去と、すでに弱頭正規形の式の判別は whnf_core の外で行う。
      while term in ["mdata", _, body]
        term = body
      end
      # 束縛を開いた教材用の local も、値を持たない局所変数。
      # 未解決のメタ変数もここでは停止する。型検査での拒否は infer が担当する。
      return term if %w[sort pi nat str local mvar].include?(term.first)
      return term if term.first == "var" && !ctx[term[1]].is_a?(Context::LocalDefinition)
      return term if term.first == "fvar" && !@locals[term]&.at(1)

      with_comparisons do |cache|
        cache.reduced_head(term, ctx) { whnf_full(term, ctx) }
      end
    end

    # 単独の式では宇宙パラメータの宣言を要求しない。例外は呼び出し側で扱える。
    def kernel_whnf(term, ctx = [])
      result = reduction_query(ctx) { whnf(term, ctx) }
      # 簡約が進まなければ入力そのもの。展開で得た項には環境の内部配列が含まれ得る。
      result.equal?(term) ? term : copy_expression(result, {}.compare_by_identity)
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
    def under_metadata(term)
      depth = @budget&.depth
      while term in ["mdata", _, _]
        @budget&.enter
        term = term[2]
      end
      yield term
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

    # 引数が一致しなかった場合、元の適用式に戻って構造体の η などを試す。
    ApplicationPair = Data.define(:left, :right, :arguments)
    ComparisonFrame = Data.define(:application, :left, :right, :depth)

    def compare_terms(left, right, ctx)
      initial_depth = @budget&.depth
      pending = []
      result = compare_once(left, right, ctx)
      loop do
        case result
        when NextPair
          left, right = result.left, result.right
        when ApplicationPair
          left, right = result.arguments.pop
          pending << ComparisonFrame.new(result, left, right, @budget&.depth)
        when Subcomparison
          # 注釈なら中身、証明なら命題を比較する。次の引数はない。
          left, right = result.left, result.right
          pending << ComparisonFrame.new(nil, left, right, @budget&.depth)
        else
          return result if pending.empty?

          frame = pending.pop
          @budget.restore(frame.depth) if frame.depth
          application = frame.application
          if result
            unless @comparisons.alpha_equal?(frame.left, frame.right)
              @comparisons.remember_equal(frame.left, frame.right, ctx)
            end
            result = application if application && !application.arguments.empty?
          elsif application
            result = compare_remaining(application.left, application.right, ctx)
          end
          next
        end

        # 公式の is_def_eq_core が再帰する位置。Ruby のループでも深さを一段進める。
        @budget&.enter
        result = @comparisons.known_equal?(left, right, ctx) || compare_once(left, right, ctx)
      end
    ensure
      @budget.restore(initial_depth) if initial_depth
    end

    # true と false は判定済み。nil のときだけ別の規則を試す。
    def quick_compare(left, right, ctx)
      case [left, right]
      in [["nat" | "str", _], ["nat" | "str", _]]
        # 同じリテラルなら構造比較で既に成功している。
        return false
      in [["sort", u], ["sort", v]]
        return Levels.equal?(u, v, budget: @budget)
      in [[tag, d, x, *], [^tag, e, y, *]] if %w[lam pi].include?(tag)
        return compare_binders(left, right, ctx)
      in [["mdata", _, x], ["mdata", _, y]]
        return Subcomparison.new(x, y)
      else nil
      end
    end

    # 反射による証明では Bool.true の名前だけを見る。通常の定数比較や
    # 型検査では引き続き宇宙引数も調べる。
    def bool_true_constant?(term)
      term in ["const", "Bool.true", _]
    end

    def compare_once(left, right, ctx)
      quick = quick_compare(left, right, ctx)
      return quick unless quick.nil?

      if bool_true_constant?(right) && (@eager_reduce || !@comparisons.has_local?(left, ctx))
        return true if bool_true_constant?(whnf(left, ctx))
      end
      proof_result = compare_proofs(left, right, ctx)
      return proof_result unless proof_result.nil?

      reduced = lazy_delta(left, right, ctx)
      return reduced unless reduced.is_a?(Array)
      left, right = reduced
      # 同じ定数でも、宇宙引数は構文が違ってよい。max u v と max v u
      # のようにレベルの比較で決着すれば、再度の簡約や単元型の検査は不要。
      if left.first == "const" && right.first == "const" && same_head?(left, right)
        return true
      end

      # 同じ射影なら対象を先に比較する。その後、射影の簡約を許して両辺を
      # 一度だけ調べ、どちらかが変化したときだけ比較をやり直す。
      return true if matching_projections?(left, right, ctx)
      if @lean_nat || spine(left).first.first == "proj" || spine(right).first.first == "proj"
        a = core_child(left, ctx)
        b = core_child(right, ctx)
        unless @comparisons.same_syntax?(left, a) && @comparisons.same_syntax?(right, b)
          return NextPair.new(a, b)
        end
      else
        # 教材用の環境では Nat の演算を whnf で計算する。
        a = whnf(left, ctx)
        b = whnf(right, ctx)
      end
      return true if @comparisons.same_syntax?(a, b)
      return true if nat_zero?(a) && nat_zero?(b)
      # 公理 Nat.add に再帰規則はない。公式モードでは実際の定義だけを展開する。
      offset = cancel_offsets(a, b) if textbook_addition?
      return offset unless offset.nil?

      if a.first == "app" && b.first == "app"
        f, xs = spine(a)
        g, ys = spine(b)
        if equal_terms?(f, g, ctx) && xs.size == ys.size
          # pop で左端から取り出す。後続の引数は先行する比較の成功後に調べる。
          return ApplicationPair.new(a, b, xs.zip(ys).reverse!)
        end
      end
      compare_remaining(a, b, ctx)
    end

    def compare_remaining(a, b, ctx)
      # 一方だけが λ なら、構造体や単元型を調べる前に関数の η 展開を試す。
      if (a.first == "lam") != (b.first == "lam")
        abstraction, fn = a.first == "lam" ? [a, b] : [b, a]
        return true if eta_equal?(abstraction, fn, ctx)
      end
      return true if record_eta?(b, a, ctx) || record_eta?(a, b, ctx)
      # String.ofList が未展開なら、リテラル側を同じ呼び出しの形に揃える。
      # 公式の try_string_lit_expansion と同様、左右どちらでも展開後の式を先に置く。
      return NextPair.new(expand_string(a.last), b) if a.first == "str" && string_of_list?(b)
      return NextPair.new(expand_string(b.last), a) if b.first == "str" && string_of_list?(a)
      unit_types = unit_like_types(a, b, ctx)
      return unit_types if unit_types
      case [a, b]
      in [["sort", u], ["sort", v]]
        Levels.equal?(u, v, budget: @budget)
      in [[tag, d, x, *], [^tag, e, y, *]] if %w[lam pi].include?(tag)
        compare_binders(a, b, ctx)
      else false
      end
    end

    # 後で実行する仕事から積む。引数型が不一致なら本体も成功記録も実行しない。
    def compare_binders(left, right, ctx)
      initial_depth = @budget&.depth
      pending = [[:binder, left, right, ctx]]
      until pending.empty?
        action, a, b, context, saved_depth = pending.pop
        case action
        when :binder
          pending << [:body, a, b, context]
          pending << [:compare, a[1], b[1], context] unless @comparisons.alpha_equal?(a[1], b[1])
        when :body
          # 同じ種類の束縛が連続する部分は、公式版でも一つのループで開く。
          inner = @comparisons.extend_context(context, b[1])
          consecutive = a[2].first == a.first && b[2].first == a.first
          pending << [consecutive ? :binder : :compare, a[2], b[2], inner]
        when :compare
          unless a.first == b.first && %w[pi lam mdata].include?(a.first)
            # f (fun x => f (fun y => ...)) では、適用の比較から再びここに戻る。
            # equal_terms? が is_def_eq_core 相当の system check を行う。
            matched = @comparisons.with_comparison_branch { equal_terms?(a, b, context) }
            return false unless matched
            next
          end

          # ここへ来た binder/domain または metadata の pair は Lean の
          # 再帰 is_def_eq 呼び出しに対応するため、inline で一回進める。
          depth = @budget&.depth
          @budget&.enter
          if @comparisons.known_equal?(a, b, context)
            @budget.restore(depth) if depth
            next
          end
          pending << [:finish, a, b, context, depth]
          if a.first == "mdata"
            pending << [:compare, a[2], b[2], context]
          else
            pending << [:binder, a, b, context]
          end
        when :finish
          @comparisons.remember_equal(a, b, context)
          @budget.restore(saved_depth) if saved_depth
        end
      end
      true
    ensure
      @budget.restore(initial_depth) if initial_depth
    end

    # 検査し直す必要はない。公開の infer とはキャッシュを共有しない。
    def known_type(term, ctx)
      # 型だけを求める経路では適用の引数を読み飛ばす。その前に式全体の
      # 束縛を調べる。比較だけで決着する場合はこの検査に入らない。
      if @comparisons.loose_variable?(term, ctx.size)
        reject(:other, Diagnostics::LOOSE_VARIABLE, term: term)
      end
      @comparisons.known_type(term, ctx) { known_type_core(term, ctx) }
    end

    # imax u 0 は u に関係なく 0。Prop の判定では正規形を作らずに済む。
    def proposition?(type, ctx)
      Levels.zero?(known_sort(type, ctx))
    end

    def known_sort(term, ctx)
      # is_prop は推論結果そのものを ensure_sort に渡す。検査のために
      # 別名を展開しても、例外には展開前の推論結果を残す。
      ensure_sort_level(known_type(term, ctx), ctx)
    end

    def known_type_core(term, ctx)
      case term
      in ["sort", u]
        # C++ infer_type_core(infer_only := true) は構造だけを受け取り、
        # 宣言の universe parameter 一覧への所属は check 側で調べる。
        Levels.each_level(u) { |_level| }
        sort(Levels.succ(u))
      in ["const", String, Array]
        lookup(term, infer_only: true)
      in ["proj", _, _, _] | ["app", _, _] | ["mdata", _, _] | ["let", _, _, _, *]
        infer_chain(term, ctx, infer_only: true)
      in ["pi" | "lam", _, _, *]
        infer_chain(term, ctx, infer_only: true)
      else
        # 原子式の規則は共通。known_type の入口で既に一回数えている。
        infer_core(term, ctx)
      end
    end

    def known_application_result(term, args, type, ctx)
      pending = []
      args.each do |arg|
        # Π が見える間は本体だけをたどる。次の Π が隠れたら一度代入する。
        unless type.first == "pi"
          type = whnf(substitute_many(type, pending), ctx)
          pending.clear
        end
        unless type.first == "pi"
          reject(:funExpected, "expected a function", term: spine(term).first, application: term)
        end
        pending << arg
        type = type[2]
      end
      substitute_many(type, pending)
    end

    # フィールドがない構造体の値なら、残る仕事は型の比較だけ。
    # NextPair で同じ比較を続け、途中の型の組を成功キャッシュに追加しない。
    def unit_like_types(a, b, ctx)
      type = whnf(known_type(a, ctx), ctx)
      head, = spine(type)
      return unless head.first == "const"
      _, ctor, fields = @records[head[1]]
      return unless ctor
      # 相互宣言の途中では同名の構成子が別の型で先に登録されている場合もある。
      fields = constant_info(ctor).details[:fields] if fields.nil?
      return unless fields == 0
      NextPair.new(type, known_type(b, ctx))
    end

    def record_eta?(a, b, ctx)
      head, args = spine(a)
      return false unless head.first == "const"
      level_params(head[1]) unless @schemes.key?(head[1]) || @types.key?(head)
      name = @family_details.dig(head[1], :inductive)
      count, ctor, size = @records[name]
      return false unless ctor == head[1] && size && args.size <= count + size
      # フィールドが空でも、型の引数がさらに構造体の値を含むことがある。
      # 型の比較からフィールドの比較まで、同じ戻り先を保つ。
      @comparisons.with_comparison_branch do
        compare_record_fields(a, b, ctx, name, args, count, size)
      end
    end

    def compare_record_fields(a, b, ctx, name, args, count, size)
      other_type = known_type(b, ctx)
      type = known_type(a, ctx)
      return false unless equal_terms?(other_type, type, ctx)

      # 部分適用なら両辺に同じ仮引数を補う。既存の引数は新しい束縛の外を指す。
      missing = count + size - args.size
      if missing.positive?
        missing.times do
          return false unless type.first == "pi"
          ctx = @comparisons.extend_context(ctx, type[1])
          type = type[2]
        end
        fresh = missing.times.map { |i| var(missing - i - 1) }
        args = args.map { |arg| shift(arg, missing) } + fresh
        b = app(shift(b, missing), *fresh)
      end
      size.times.all? { |i| equal_terms?(proj(name, i, b), args[count + i], ctx) }
    end

    # η：関数を新しい変数に適用し、λ の本体と比較する。
    def eta_equal?(abstraction, fn, ctx)
      case whnf(known_type(fn, ctx), ctx)
      in ["pi", domain, _, *binder]
        # 新しい束縛の外を指す変数だけをずらし、Π の名前と暗黙指定を引き継ぐ。
        expanded = ["lam", domain, app(shift(fn, 1), var(0)), *binder]
        # 多引数の関数では、λ を一つ開くたびに次の η 展開が必要になる。
        # 失敗時に別の規則を試すための戻り先を、比較用の Fiber に分けて保持する。
        @comparisons.with_comparison_branch { equal_terms?(abstraction, expanded, ctx) }
      else false
      end
    end

    # h₁ : P と h₂ : P は、P : Prop のとき等しい。
    # nil は通常の比較を続ける合図。証明なら命題の比較に答えを委ねる。
    def compare_proofs(a, b, ctx)
      type = known_type(a, ctx)
      return nil unless proposition?(type, ctx)

      # 命題がさらに証明を引数に取っていても、同じ比較ループで処理する。
      Subcomparison.new(type, known_type(b, ctx))
    end
  end
end
