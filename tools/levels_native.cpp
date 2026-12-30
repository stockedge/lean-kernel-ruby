#include <cstdint>
#include <mutex>

#include "kernel/level.h"
#include "kernel/type_checker.h"
#include "runtime/interrupt.h"

extern "C" lean_obj_res lean_ruby_kernel_level_normalize(b_lean_obj_arg input_obj) {
    lean::level input(input_obj, true);
    lean::level normalized = lean::normalize(input);
    lean_inc(normalized.raw());
    return normalized.raw();
}

extern "C" lean_obj_res lean_ruby_kernel_level_instantiate_params(
    b_lean_obj_arg input_obj, b_lean_obj_arg u_obj, b_lean_obj_arg v_obj, b_lean_obj_arg w_obj) {
    lean::level input(input_obj, true);
    lean::levels replacements{
        lean::level(u_obj, true), lean::level(v_obj, true), lean::level(w_obj, true)
    };
    lean::names parameters{lean::name("u"), lean::name("v"), lean::name("w")};
    lean::level instantiated = lean::instantiate(input, parameters, replacements);
    lean_inc(instantiated.raw());
    return instantiated.raw();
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

// `is_equivalent` calls check_system with its default do_check_interrupted=false.
// Seed an already-exhausted heartbeat and verify that the standalone level
// comparison still returns its equality result instead of throwing.
extern "C" uint8_t lean_ruby_kernel_level_equiv_over_heartbeat_limit(
    b_lean_obj_arg left_obj, b_lean_obj_arg right_obj) {
    lean::level left(left_obj, true);
    lean::level right(right_obj, true);
    lean::reset_heartbeat();
    lean::scope_max_heartbeat limit(1);
    lean::inc_heartbeat();
    lean::inc_heartbeat();
    try {
        bool result = lean::is_equivalent(left, right);
        lean::reset_heartbeat();
        return result ? 1 : 2;
    } catch (lean::heartbeat_exception const &) {
        lean::reset_heartbeat();
        return 0;
    } catch (...) {
        lean::reset_heartbeat();
        return 3;
    }
}

// Exercise the kernel's outer is_def_eq checks together with level comparison
// under a real thread-local heartbeat limit. Result codes: 0 = heartbeat
// exception, 1 = true, 2 = false, 3 = an unexpected exception.
extern "C" uint8_t lean_ruby_kernel_expr_defeq_with_heartbeat_limit(
    b_lean_obj_arg env_obj, b_lean_obj_arg left_obj, b_lean_obj_arg right_obj, size_t max_heartbeat) {
    lean::environment env(env_obj, true);
    lean::expr left(left_obj, true);
    lean::expr right(right_obj, true);
    lean::reset_heartbeat();
    lean::scope_max_heartbeat limit(max_heartbeat);
    try {
        lean::type_checker checker(env);
        bool result = checker.is_def_eq(left, right);
        lean::reset_heartbeat();
        return result ? 1 : 2;
    } catch (lean::heartbeat_exception const &) {
        lean::reset_heartbeat();
        return 0;
    } catch (...) {
        lean::reset_heartbeat();
        return 3;
    }
}
