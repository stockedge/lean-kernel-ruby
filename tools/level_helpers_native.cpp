#include <cstdint>
#include "kernel/level.h"

extern "C" uint8_t lean_ruby_level_helper_flags(b_lean_obj_arg level_obj) {
    lean::level level(level_obj, true);
    uint8_t result = 0;
    if (lean::is_explicit(level)) result |= 1;
    if (lean::normalizes_to_zero(level)) result |= 2;
    return result;
}

extern "C" lean_obj_res lean_ruby_level_helper_offset(b_lean_obj_arg level_obj) {
    lean::level level(level_obj, true);
    auto [base, amount] = lean::to_offset(level);
    lean_object * pair = lean_alloc_ctor(0, 2, 0);
    lean_inc(base.raw());
    lean_ctor_set(pair, 0, base.raw());
    lean_ctor_set(pair, 1, lean_box(amount));
    return pair;
}

extern "C" lean_obj_res lean_ruby_level_helper_undef(
    b_lean_obj_arg level_obj, b_lean_obj_arg allowed_obj) {
    lean::level level(level_obj, true);
    lean::names allowed(allowed_obj, true);
    auto result = lean::get_undef_param(level, allowed);
    if (!result) return lean_box(0);
    lean_object * some = lean_alloc_ctor(1, 1, 0);
    lean_inc(result->raw());
    lean_ctor_set(some, 0, result->raw());
    return some;
}

extern "C" uint8_t lean_ruby_level_helper_lt(b_lean_obj_arg left_obj, b_lean_obj_arg right_obj) {
    lean::level left(left_obj, true);
    lean::level right(right_obj, true);
    uint8_t result = 0;
    if (lean::is_lt(left, right, true)) result |= 1;
    if (lean::is_lt(left, right, false)) result |= 2;
    if (lean::is_lt(right, left, true)) result |= 4;
    if (lean::is_lt(right, left, false)) result |= 8;
    return result;
}
