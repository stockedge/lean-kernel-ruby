# frozen_string_literal: true

module MiniLean
  # Lean type_checker.h の公開 query に対応する、式単体の検査口。
  module KernelTypeApi
    # C++ check(e, lparams) に合わせ、指定された universe parameter だけを許可する。
    def kernel_check_with_level_params(term, level_params, context = [])
      unless level_params.is_a?(Array) && level_params.all?(Symbol)
        raise TypeError, "level parameters must be an array of symbols"
      end

      kernel_query(context) do
        with_levels(level_params) do
          with_comparisons do |cache|
            reject(:other, Diagnostics::LOOSE_VARIABLE, term: term) if cache.loose_variable?(term, context.size)
            copy_expression(infer(term, context), {}.compare_by_identity)
          end
        end
      end
    end

    # C++ is_prop は infer (型の整合性をすべて再検査しない入口) 後の型が Prop かを見る。
    def kernel_is_prop?(term, context = [])
      kernel_query(context) do
        with_comparisons { proposition?(term, context) }
      end
    end

    # C++ ensure_sort は引数を Sort まで WHNF 化し、その Sort 自体を返す。
    def kernel_ensure_sort(term, context = [])
      kernel_query(context) do
        result = whnf(term, context)
        reject(:typeExpected, "expected a sort: #{term_preview(term)}", term: term) unless result.first == "sort"
        copy_expression(result, {}.compare_by_identity)
      end
    end
  end
end
