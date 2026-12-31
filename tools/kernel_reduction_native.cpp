#include <cstdint>
#include <mutex>

#include "kernel/kernel_exception.h"
#include "kernel/type_checker.h"

extern "C" uint8_t lean_ruby_reduction_whnf_core(
    b_lean_obj_arg env_obj, b_lean_obj_arg term_obj, b_lean_obj_arg expected_obj,
    uint8_t cheap_rec, uint8_t cheap_proj) {
    try {
        lean::environment env(env_obj, true);
        lean::type_checker checker(env);
        lean::expr result = checker.whnf_core(
            lean::expr(term_obj, true), cheap_rec != 0, cheap_proj != 0);
        return result == lean::expr(expected_obj, true) ? 1 : 2;
    } catch (lean::kernel_exception const &) {
        return 0;
    } catch (...) {
        return 253;
    }
}

extern "C" uint8_t lean_ruby_reduction_unfold(
    b_lean_obj_arg env_obj, b_lean_obj_arg term_obj, b_lean_obj_arg expected_obj,
    uint8_t expected_some) {
    try {
        lean::environment env(env_obj, true);
        lean::type_checker checker(env);
        auto result = checker.unfold_definition(lean::expr(term_obj, true));
        if (!expected_some)
            return result ? 2 : 1;
        return result && *result == lean::expr(expected_obj, true) ? 1 : 2;
    } catch (lean::kernel_exception const &) {
        return 0;
    } catch (...) {
        return 253;
    }
}

extern "C" uint8_t lean_ruby_defeq(
    b_lean_obj_arg env_obj, b_lean_obj_arg left_obj, b_lean_obj_arg right_obj) {
    try {
        lean::environment env(env_obj, true);
        lean::type_checker checker(env);
        return checker.is_def_eq(lean::expr(left_obj, true), lean::expr(right_obj, true)) ? 1 : 2;
    } catch (lean::kernel_exception const &) {
        return 0;
    } catch (...) {
        return 253;
    }
}
