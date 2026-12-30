#include <cstdint>
#include <exception>
#include <mutex>

#include "kernel/inductive.h"
#include "kernel/kernel_exception.h"
#include "kernel/quot.h"
#include "kernel/type_checker.h"

extern "C" uint8_t lean_expr_equal(lean::b_obj_arg lhs, lean::b_obj_arg rhs);

extern "C" uint8_t lean_ruby_stuck_code(
    uint8_t kind,
    b_lean_obj_arg env_obj,
    b_lean_obj_arg term_obj,
    b_lean_obj_arg expected_obj,
    b_lean_obj_arg sentinel_obj) {
    try {
        lean::environment env(env_obj, true);
        lean::expr term(term_obj, true);
        lean::expr expected(expected_obj, true);
        lean::expr sentinel(sentinel_obj, true);
        lean::type_checker checker(env);
        unsigned whnf_calls = 0;
        unsigned callback_calls = 0;
        auto whnf = [&](lean::expr const & e) {
            ++whnf_calls;
            return checker.whnf(e);
        };
        auto is_stuck = [&](lean::expr const & e) -> lean::optional<lean::expr> {
            ++callback_calls;
            if (lean_expr_equal(e.raw(), expected.raw()))
                return lean::some_expr(sentinel);
            return lean::none_expr();
        };
        lean::optional<lean::expr> result;
        if (kind == 0) {
            result = lean::quot_is_stuck(term, whnf, is_stuck);
        } else {
            result = lean::inductive_is_stuck(env, term, whnf, is_stuck);
        }
        unsigned callback_state = !result ? 0 :
            (lean_expr_equal((*result).raw(), sentinel.raw()) ? 2 : 3);
        return static_cast<uint8_t>(callback_calls * 100 + whnf_calls * 10 + callback_state);
    } catch (lean::kernel_exception const &) {
        return 250;
    } catch (lean::stack_space_exception const &) {
        return 251;
    } catch (...) {
        std::terminate();
    }
}

extern "C" uint8_t lean_ruby_quot_whnf_equal(
    b_lean_obj_arg env_obj, b_lean_obj_arg term_obj, b_lean_obj_arg expected_obj) {
    try {
        lean::environment env(env_obj, true);
        lean::expr term(term_obj, true);
        lean::expr expected(expected_obj, true);
        lean::type_checker checker(env);
        lean::expr result = checker.whnf(term);
        return lean_expr_equal(result.raw(), expected.raw()) ? 1 : 0;
    } catch (lean::kernel_exception const &) {
        return 250;
    } catch (lean::stack_space_exception const &) {
        return 251;
    } catch (...) {
        std::terminate();
    }
}

extern "C" uint8_t lean_ruby_nat_major_shape(
    b_lean_obj_arg env_obj, b_lean_obj_arg term_obj) {
    try {
        lean::environment env(env_obj, true);
        lean::expr term(term_obj, true);
        lean::type_checker checker(env);
        lean::expr result = checker.whnf(term);
        if (lean::is_nat_lit(result) && lean::lit_value(result).get_nat() == lean::nat(1)) return 1;
        lean::name nat_zero(lean::name("Nat"), "zero");
        lean::name nat_succ(lean::name("Nat"), "succ");
        if (lean::is_const(result, nat_zero)) return 2;
        if (lean::is_const(result, lean::name("majorAlias"))) return 3;
        if (lean::is_app(result) && lean::get_app_num_args(result) == 1) {
            lean::buffer<lean::expr> args;
            lean::expr const & head = lean::get_app_args(result, args);
            if (lean::is_const(head, nat_succ) && lean::is_const(args[0], nat_zero)) return 4;
        }
        return 5;
    } catch (lean::kernel_exception const &) {
        return 250;
    } catch (lean::stack_space_exception const &) {
        return 251;
    } catch (...) {
        std::terminate();
    }
}
