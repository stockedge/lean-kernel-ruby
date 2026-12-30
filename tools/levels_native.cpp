#include <cstdint>

#include "kernel/level.h"

extern "C" lean_obj_res lean_ruby_kernel_level_normalize(b_lean_obj_arg input_obj) {
    lean::level input(input_obj, true);
    lean::level normalized = lean::normalize(input);
    lean_inc(normalized.raw());
    return normalized.raw();
}

extern "C" uint8_t lean_ruby_kernel_level_relations(b_lean_obj_arg left_obj, b_lean_obj_arg right_obj) {
    lean::level left(left_obj, true);
    lean::level right(right_obj, true);
    uint8_t result = 0;
    if (lean::is_equivalent(left, right)) result |= 1;
    if (lean::is_geq(left, right)) result |= 2;
    if (lean::is_geq(right, left)) result |= 4;
    return result;
}
