#include <mutex>
#include <cstdint>

#include "kernel/expr.h"

extern "C" uint8_t lean_ruby_kernel_expr_is_arrow(lean::b_obj_arg expr_obj) {
    lean::expr const & e = TO_REF(lean::expr, expr_obj);
    return lean::is_arrow(e) ? 1 : 0;
}

extern "C" lean_obj_res lean_ruby_kernel_expr_consume_type_annotations(lean::b_obj_arg expr_obj) {
    lean::expr result = lean::consume_type_annotations(TO_REF(lean::expr, expr_obj));
    lean_inc(result.raw());
    return result.raw();
}
