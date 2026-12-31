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

extern "C" uint8_t lean_ruby_level_helper_misc(b_lean_obj_arg level_obj) {
    lean::level level(level_obj, true);
    uint8_t result = 0;
    if (lean::is_one(level)) result |= 1;
    if (lean::has_param(level)) result |= 2;
    if (lean::has_mvar(level)) result |= 4;
    if (lean::is_not_zero(level)) result |= 8;
    return result;
}

extern "C" uint8_t lean_ruby_level_helper_geq(b_lean_obj_arg left_obj, b_lean_obj_arg right_obj) {
    lean::level left(left_obj, true);
    lean::level right(right_obj, true);
    uint8_t result = 0;
    if (lean::is_geq(left, right)) result |= 1;
    if (lean::is_geq_core(lean::normalize(left), lean::normalize(right))) result |= 2;
    return result;
}

extern "C" lean_obj_res lean_ruby_level_helper_update_succ(
    b_lean_obj_arg level_obj, b_lean_obj_arg child_obj) {
    lean::level level(level_obj, true);
    lean::level child(child_obj, true);
    lean::level result = lean::update_succ(level, child);
    lean_inc(result.raw());
    return result.raw();
}

extern "C" lean_obj_res lean_ruby_level_helper_update_max(
    b_lean_obj_arg level_obj, b_lean_obj_arg left_obj, b_lean_obj_arg right_obj) {
    lean::level level(level_obj, true);
    lean::level left(left_obj, true);
    lean::level right(right_obj, true);
    lean::level result = lean::update_max(level, left, right);
    lean_inc(result.raw());
    return result.raw();
}

extern "C" lean_obj_res lean_ruby_level_helper_lparams(b_lean_obj_arg names_obj) {
    lean::names names(names_obj, true);
    lean::levels result = lean::lparams_to_levels(names);
    lean_inc(result.to_obj_arg());
    return result.to_obj_arg();
}

extern "C" lean_obj_res lean_ruby_level_helper_for_each(
    b_lean_obj_arg level_obj, uint8_t stop_at_max) {
    lean::level level(level_obj, true);
    lean::buffer<lean::level> visited;
    lean::for_each(level, [&](lean::level const & item) {
        visited.push_back(item);
        bool has_max_child = lean::is_max(item) &&
            (lean::is_max(level_lhs(item)) || lean::is_max(level_rhs(item)));
        return !(stop_at_max && lean::is_max(item) && !has_max_child);
    });
    lean::levels result(visited);
    lean_inc(result.to_obj_arg());
    return result.to_obj_arg();
}

extern "C" lean_obj_res lean_ruby_level_helper_replace_param(
    b_lean_obj_arg level_obj, b_lean_obj_arg replacement_obj) {
    lean::level level(level_obj, true);
    lean::level replacement(replacement_obj, true);
    lean::level result = lean::replace(level, [&](lean::level const & item) -> lean::optional<lean::level> {
        if (lean::is_param(item) && param_id(item) == lean::name("u"))
            return lean::some_level(replacement);
        return lean::none_level();
    });
    lean_inc(result.raw());
    return result.raw();
}
