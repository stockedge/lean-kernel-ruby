#include <mutex>
#include <cstdint>

#include "kernel/expr.h"
#include "kernel/expr_eq_fn.h"

extern "C" uint32_t lean_ruby_expr_hash(b_lean_obj_arg expr_obj) {
    return lean::hash(TO_REF(lean::expr, expr_obj));
}

extern "C" uint8_t lean_ruby_expr_eqv(b_lean_obj_arg left_obj, b_lean_obj_arg right_obj) {
    return lean::is_equal(TO_REF(lean::expr, left_obj), TO_REF(lean::expr, right_obj)) ? 1 : 0;
}

extern "C" uint8_t lean_expr_equal(b_lean_obj_arg left_obj, b_lean_obj_arg right_obj);

extern "C" uint8_t lean_ruby_expr_equal(b_lean_obj_arg left_obj, b_lean_obj_arg right_obj) {
    return lean_expr_equal(left_obj, right_obj);
}
