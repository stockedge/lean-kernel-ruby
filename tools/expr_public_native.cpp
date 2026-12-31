#include <mutex>
#include <cstdint>

#include "kernel/expr.h"

extern "C" uint8_t lean_ruby_kernel_expr_is_arrow(lean::b_obj_arg expr_obj) {
    lean::expr const & e = TO_REF(lean::expr, expr_obj);
    return lean::is_arrow(e) ? 1 : 0;
}

extern "C" uint64_t lean_ruby_kernel_expr_cache_signature(lean::b_obj_arg expr_obj) {
    lean::expr const & e = TO_REF(lean::expr, expr_obj);
    uint64_t flags = (lean::has_expr_mvar(e) ? 1 : 0) |
                     (lean::has_univ_mvar(e) ? 2 : 0) |
                     (lean::has_fvar(e) ? 4 : 0) |
                     (lean::has_univ_param(e) ? 8 : 0);
    return flags | (static_cast<uint64_t>(lean::get_loose_bvar_range(e)) << 8);
}

extern "C" lean_obj_res lean_ruby_kernel_expr_consume_type_annotations(lean::b_obj_arg expr_obj) {
    lean::expr result = lean::consume_type_annotations(TO_REF(lean::expr, expr_obj));
    lean_inc(result.raw());
    return result.raw();
}
