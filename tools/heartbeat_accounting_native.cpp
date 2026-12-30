#include <cstdint>
#include <mutex>

#include "kernel/expr.h"
#include "runtime/alloc.h"

extern "C" uint8_t lean_expr_equal(lean::b_obj_arg lhs, lean::b_obj_arg rhs);
extern "C" uint8_t lean_expr_equal_budgeted(lean::b_obj_arg lhs, lean::b_obj_arg rhs, size_t budget);

static uint64_t pack(uint8_t result, uint64_t before) {
    uint64_t delta = lean::get_num_heartbeats() - before;
    return (delta << 8) | result;
}

extern "C" uint64_t lean_ruby_measure_expr_equal_budgeted(
    lean::b_obj_arg lhs, lean::b_obj_arg rhs, size_t budget) {
    uint64_t before = lean::get_num_heartbeats();
    uint8_t result = lean_expr_equal_budgeted(lhs, rhs, budget);
    return pack(result, before);
}

extern "C" uint64_t lean_ruby_measure_expr_equal(lean::b_obj_arg lhs, lean::b_obj_arg rhs) {
    uint64_t before = lean::get_num_heartbeats();
    uint8_t result = lean_expr_equal(lhs, rhs);
    return pack(result, before);
}
