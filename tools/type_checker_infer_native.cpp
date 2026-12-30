#include <cstdint>
#include <exception>
#include <iostream>
#include <mutex>

#include "kernel/kernel_exception.h"
#include "kernel/type_checker.h"
#include "runtime/interrupt.h"
#include "runtime/stackinfo.h"

extern "C" uint8_t lean_expr_equal(lean::b_obj_arg lhs, lean::b_obj_arg rhs);

extern "C" uint8_t lean_ruby_type_checker_infer_code(
    b_lean_obj_arg env_obj,
    b_lean_obj_arg term_obj,
    b_lean_obj_arg expected_obj) {
    try {
        lean::environment env(env_obj, true);
        lean::expr term(term_obj, true);
        lean::expr expected(expected_obj, true);
        lean::type_checker checker(env);
        lean::expr inferred = checker.infer(term);
        return lean_expr_equal(inferred.raw(), expected.raw()) ? 1 : 2;
    } catch (lean::kernel_exception const &) {
        return 0;
    } catch (lean::stack_space_exception const &) {
        return 3;
    } catch (...) {
        std::terminate();
    }
}
