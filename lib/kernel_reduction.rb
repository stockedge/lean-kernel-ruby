# frozen_string_literal: true

module MiniLean
  module KernelReduction
    private

    # 外側のループだけが定義の本体を開く。各周回は同じ深さから始まる。
    def whnf_core(term, ctx)
      seen = nil
      loop do
        term = core_step(term, ctx)
        head, args = spine(term)
        return term unless head.first == "const"
        value = @lean_nat ? literal_call(head, args, ctx) : primitive(head[1], args, ctx)
        return whnf(value, ctx) if value && head[1] == "MiniLean.scalar"
        return value if value
        unless priority(head)
          # 最小の教材用環境では加算の再帰定義がない。
          return reduce_add(*args, ctx) if head == const("Nat.add") && args.size == 2
          return term
        end
        if args.empty? || (@restrictions.key?(head[1]) && !@remaining_delta)
          seen ||= {}
          check_unfold_cycle(seen, @comparisons.syntax_id(term))
        end
        term = app(lookup(head, body: true), *args)
        @budget&.tick
      end
    end

    def core_child(term, ctx)
      @comparisons.core_frame(term, ctx) do
        @budget ? @budget.frame { core_step(term, ctx) } : core_step(term, ctx)
      end
    end

    def core_step(term, ctx)
      case term
      in ["mdata", _, body]
        under_metadata(body) { |inner| core_child(inner, ctx) }
      in ["var", i] if ctx[i].is_a?(Context::LocalDefinition)
        core_child(shift(ctx[i].value, i + 1), ctx)
      in ["fvar", _]
        value = @locals[term]&.at(1)
        value ? core_child(value, ctx) : term
      in ["let", _, _, _, *]
        @comparisons.core_head(term, ctx) do
          depth = @budget&.depth
          begin
            core_step(expand_lets(term), ctx)
          ensure
            @budget.restore(depth) if depth
          end
        end
      in ["proj", name, index, value]
        @comparisons.core_head(term, ctx) do
          field = reduce_projection(name, index, value, ctx)
          field ? core_child(field, ctx) : term
        end
      in ["app", _, _]
        core_application(term, ctx)
      else term
      end
    end

    def core_application(term, ctx)
      @comparisons.core_head(term, ctx) do
        head, args = spine(term)
        fn = core_child(head, ctx)
        if fn.first == "lam"
          core_child(beta_apply(fn, args), ctx)
        elsif !@comparisons.same_syntax?(fn, head)
          core_child(app(fn, *args), ctx)
        else
          # 公式版は再帰子そのものと、簡約できない適用をこの表に入れない。
          return term unless head.first == "const"
          name = head[1]
          if (rec = @recursors[name])
            arity = rec.arity
            result = reduce_recursor(head, args.take(arity), ctx)
          elsif %w[Quot.lift Quot.ind].include?(name)
            arity = name == "Quot.lift" ? 6 : 5
            result = reduce_quotient(name, args.take(arity), ctx)
          end
          return term unless result
          record_unfold(name)
          return core_child(app(result, *args.drop(arity)), ctx)
        end
      end
    end
  end
end
