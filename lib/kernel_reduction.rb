# frozen_string_literal: true

module MiniLean
  module KernelReduction
    private

    # Short chains keep the simple reference path below. Long chains otherwise
    # copy and re-index the entire remaining body once for every let binder.
    BATCH_LET_THRESHOLD = 1

    # 外側のループだけが定義の本体を開く。各周回は同じ深さから始まる。
    def whnf_core(term, ctx, cheap_rec: false, cheap_proj: false)
      core_step(term, ctx, cheap_rec: cheap_rec, cheap_proj: cheap_proj)
    end

    def whnf_full(term, ctx)
      return whnf_full_loop(term, ctx) unless @budget

      @budget.frame { whnf_full_loop(term, ctx) }
    end

    def whnf_full_loop(term, ctx)
      seen = nil
      loop do
        before_core = term
        term = core_step(term, ctx)
        if @learning_trace && !before_core.equal?(term)
          @learning_trace.step("カーネルの頭部簡約", before_core, term)
        end
        head, args = spine(term)
        return term unless head.first == "const"
        value = if @lean_nat
                  literal_call(head, args, ctx)
                elsif head[2].empty?
                  primitive(head[1], args, ctx)
                end
        if value
          @learning_trace&.step("リテラル・プリミティブ", term, value)
          return value
        end
        if textbook_addition_call?(head, args)
          step = reduce_add(*args, ctx)
          if step
            @learning_trace&.step("Nat の加算", term, step)
            return step
          end
        end
        return term unless priority(head)
        # 有限heartbeatがある検査では、循環判定より公式と同じ上限到達を先に返す。
        finite_heartbeat = @budget&.heartbeat_limited?
        if !finite_heartbeat && (args.empty? || (@restrictions.key?(head[1]) && !@remaining_delta))
          seen ||= {}
          check_unfold_cycle(seen, @comparisons.syntax_id(term))
        end
        unfolded = app(lookup(head, body: true), *args)
        @learning_trace&.step("定義の展開 (δ)", term, unfolded)
        term = unfolded
        @budget&.tick
      end
    end

    def core_child(term, ctx, cheap_proj = false, cheap_rec: false)
      @comparisons.core_frame(term, ctx, cheap_rec: cheap_rec, cheap_proj: cheap_proj) do
        @budget ? @budget.frame { core_step(term, ctx, cheap_rec: cheap_rec, cheap_proj: cheap_proj) } : core_step(term, ctx, cheap_rec: cheap_rec, cheap_proj: cheap_proj)
      end
    end

    def core_step(term, ctx, cheap_rec: false, cheap_proj: false)
      case term
      in ["mdata", _, body]
        under_metadata(body) { |inner| core_child(inner, ctx, cheap_proj, cheap_rec: cheap_rec) }
      in ["var", i] if ctx[i].is_a?(Context::LocalDefinition)
        core_child(shift(ctx[i].value, i + 1), ctx, cheap_proj, cheap_rec: cheap_rec)
      in ["fvar", _]
        value = @locals[term]&.at(1)
        value ? core_child(value, ctx, cheap_proj, cheap_rec: cheap_rec) : term
      in ["let", _, _, _, *]
        core_lets(term, ctx, cheap_rec, cheap_proj)
      in ["proj", name, index, value]
        @comparisons.core_head(term, ctx, cheap_proj, cheap_rec: cheap_rec) do
          field = if cheap_proj && projection_index?(index)
                    constructor_field(name, index, core_child(value, ctx, true, cheap_rec: cheap_rec))
                  else
                    reduce_projection(name, index, value, ctx, normalizer: ->(item) { whnf(item, ctx) })
                  end
          field ? core_child(field, ctx, cheap_proj, cheap_rec: cheap_rec) : term
        end
      in ["app", _, _]
        core_application(term, ctx, cheap_rec, cheap_proj)
      else term
      end
    end

    # 公式版は let を一つ開くごとに whnf_core を呼ぶ。Ruby では呼び出しの
    # 戻り先を配列に積み、深い let でも Ruby のスタックを使い切らないようにする。
    def core_lets(term, ctx, cheap_rec, cheap_proj)
      depth = @budget&.depth
      if long_let_chain?(term)
        return core_lets_batched(term, ctx, cheap_rec, cheap_proj)
      end

      pending = []
      while term.first == "let"
        cached = @comparisons.core_head(term, ctx, cheap_proj, cheap_rec: cheap_rec)
        break if cached

        pending << term unless cheap_rec || cheap_proj
        @budget&.enter
        term = substitute(term[3], term[2])
      end
      result = cached || core_step(term, ctx, cheap_rec: cheap_rec, cheap_proj: cheap_proj)
      # 代入済みの内側の式も、外側の式も、同じ弱頭簡約結果を持つ。
      pending.reverse_each { |entry| @comparisons.core_head(entry, ctx, false) { result } }
      result
    ensure
      @budget.restore(depth) if depth
    end

    # Only look far enough to decide whether batching is worthwhile. This does
    # not enter the budget; the actual batch below enters once per opened let.
    def long_let_chain?(term)
      count = 0
      while term.first == "let"
        count += 1
        return true if count > BATCH_LET_THRESHOLD
        term = term[3]
      end
      false
    end

    def core_lets_batched(term, ctx, cheap_rec, cheap_proj)
      depth = @budget&.depth
      original = term
      cached = @comparisons.core_head(original, ctx, cheap_proj, cheap_rec: cheap_rec)
      return cached if cached

      pending = []
      loop do
        pending << term
        values = []
        while term.first == "let"
          @budget&.enter
          values << term[2]
          term = term[3]
        end

        # Each value may refer to any earlier let. Close those references first,
        # then instantiate the final body in one traversal while retaining the
        # existing DAG sharing performed by substitute_many/map_vars.
        closed_values = []
        values.each do |value|
          closed_values << (closed_values.empty? ? value : substitute_many(value, closed_values))
        end
        term = substitute_many(term, closed_values)
        break unless term.first == "let"

        cached = @comparisons.core_head(term, ctx, cheap_proj, cheap_rec: cheap_rec)
        break if cached
      end

      result = cached || core_step(term, ctx, cheap_rec: cheap_rec, cheap_proj: cheap_proj)
      # Cache the segment roots we actually materialized. Intermediate
      # one-let substitutions are not rebuilt, so their potential cache hits
      # are skipped; uninstantiated inner lets are never cached in ctx.
      pending.reverse_each do |entry|
        @comparisons.core_head(entry, ctx, cheap_proj, cheap_rec: cheap_rec) { result }
      end
      result
    ensure
      @budget.restore(depth) if depth
    end

    def core_application(term, ctx, cheap_rec, cheap_proj)
      @comparisons.core_head(term, ctx, cheap_proj, cheap_rec: cheap_rec) do
        head, args = spine(term)
        fn = core_child(head, ctx, cheap_proj, cheap_rec: cheap_rec)
        if fn.first == "lam"
          core_child(beta_apply(fn, args), ctx, cheap_proj, cheap_rec: cheap_rec)
        elsif !@comparisons.alpha_equal?(fn, head)
          core_child(app(fn, *args), ctx, cheap_proj, cheap_rec: cheap_rec)
        else
          # 公式版は再帰子そのものと、簡約できない適用をこの表に入れない。
          return term unless head.first == "const"
          name = head[1]
          if (rec = @recursors[name])
            arity = rec.arity
            result = reduce_recursor(head, args.take(arity), ctx, cheap_rec: cheap_rec, cheap_proj: cheap_proj)
          elsif %w[Quot.lift Quot.ind].include?(name)
            arity = name == "Quot.lift" ? 6 : 5
            result = reduce_quotient(name, args.take(arity), ctx)
          end
          return term unless result
          record_unfold(name)
          return core_child(app(result, *args.drop(arity)), ctx, cheap_proj, cheap_rec: cheap_rec)
        end
      end
    end
  end
end
