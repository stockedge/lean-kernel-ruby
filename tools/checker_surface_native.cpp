#include <cstdint>
#include <mutex>

#include "kernel/kernel_exception.h"
#include "kernel/type_checker.h"

extern "C" uint8_t lean_expr_equal(lean::b_obj_arg lhs, lean::b_obj_arg rhs);

extern "C" uint8_t lean_ruby_checker_surface_check(
    b_lean_obj_arg env_obj, b_lean_obj_arg term_obj, uint8_t mode) {
    try {
        lean::environment env(env_obj, true);
        lean::expr term(term_obj, true);
        lean::type_checker checker(env);
        switch (mode) {
        case 0: (void)checker.check(term); break;
        case 1: (void)checker.check(term, lean::names{}); break;
        case 2: (void)checker.check(term, lean::names{lean::name("u")}); break;
        case 3: (void)checker.check(term, lean::names{lean::name("v")}); break;
        default: return 255;
        }
        return 1;
    } catch (lean::kernel_exception const &) {
        return 0;
    } catch (lean::stack_space_exception const &) {
        return 254;
    } catch (...) {
        return 253;
    }
}

extern "C" uint8_t lean_ruby_checker_surface_is_prop(
    b_lean_obj_arg env_obj, b_lean_obj_arg term_obj) {
    try {
        lean::environment env(env_obj, true);
        lean::type_checker checker(env);
        return checker.is_prop(lean::expr(term_obj, true)) ? 1 : 2;
    } catch (lean::kernel_exception const &) {
        return 0;
    } catch (...) {
        return 253;
    }
}

extern "C" uint8_t lean_ruby_checker_surface_ensure_sort(
    b_lean_obj_arg env_obj, b_lean_obj_arg term_obj, b_lean_obj_arg expected_obj) {
    try {
        lean::environment env(env_obj, true);
        lean::type_checker checker(env);
        lean::expr result = checker.ensure_sort(lean::expr(term_obj, true), lean::expr(term_obj, true));
        return lean_expr_equal(result.raw(), expected_obj) ? 1 : 2;
    } catch (lean::kernel_exception const &) {
        return 0;
    } catch (...) {
        return 253;
    }
}
