# frozen_string_literal: true

module MiniLean
  # 公開 type_checker API。内部の WHNF core と δ 展開を分けたまま呼び出せる。
  module KernelReductionAPI
    def kernel_whnf_core(term, ctx = [], cheap_rec: false, cheap_proj: false)
      result = reduction_query(ctx) do
        with_comparisons { whnf_core(term, ctx, cheap_rec: cheap_rec, cheap_proj: cheap_proj) }
      end
      result.equal?(term) ? term : copy_expression(result, {}.compare_by_identity)
    end

    # 定数、または定数を head とする適用だけを一段 unfold する。
    # 定義本体が見つからない場合は Lean optional<expr> に合わせて nil を返す。
    def unfold_definition(term, ctx = [])
      result = reduction_query(ctx) do
        with_comparisons do
          head, args = spine(term)
          next unless head.first == "const"

          body = lookup(head, body: true)
          body && app(body, *args)
        end
      end
      result && copy_expression(result, {}.compare_by_identity)
    end
    alias kernel_unfold_definition unfold_definition
  end
end
