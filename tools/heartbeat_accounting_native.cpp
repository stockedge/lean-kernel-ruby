#include <cstdint>
#include <mutex>

#include "kernel/expr.h"
#include "kernel/kernel_exception.h"
#include "kernel/type_checker.h"
#include "runtime/alloc.h"
#include "runtime/interrupt.h"

extern "C" uint8_t lean_expr_equal(lean::b_obj_arg lhs, lean::b_obj_arg rhs);
extern "C" uint8_t lean_expr_equal_budgeted(lean::b_obj_arg lhs, lean::b_obj_arg rhs, size_t budget);

extern "C" uint8_t lean_ruby_data_value_same(b_lean_obj_arg lhs, b_lean_obj_arg rhs) {
    return lhs == rhs ? 1 : 0;
}

extern "C" lean_obj_res lean_ruby_fresh_missing_data(size_t) {
    lean_object * result = lean_alloc_ctor(5, 1, 0);
    lean_ctor_set(result, 0, lean_box(0));
    return result;
}

extern "C" uint8_t lean_ruby_defeq_with_limits(
    b_lean_obj_arg env_obj, b_lean_obj_arg lhs_obj, b_lean_obj_arg rhs_obj, size_t max_heartbeats) {
    lean::environment env(env_obj, true);
    lean::expr lhs(lhs_obj, true);
    lean::expr rhs(rhs_obj, true);
    lean::type_checker checker(env);
    lean::scope_max_heartbeat max_scope(max_heartbeats);
    lean::reset_heartbeat();
    lean::set_heartbeats(0);
    try {
        return checker.is_def_eq(lhs, rhs) ? 0 : 1;
    } catch (lean::heartbeat_exception const &) {
        return 2;
    } catch (lean::interrupted const &) {
        return 3;
    } catch (lean::kernel_exception const &) {
        return 1;
    } catch (lean::stack_space_exception const &) {
        return 4;
    } catch (...) {
        std::terminate();
    }
}

extern "C" uint8_t lean_ruby_whnf_with_limits(
    b_lean_obj_arg env_obj, b_lean_obj_arg term_obj, size_t max_heartbeats, b_lean_obj_arg cancel_opt) {
    lean::environment env(env_obj, true);
    lean::expr term(term_obj, true);
    lean::type_checker checker(env);
    lean::scope_max_heartbeat max_scope(max_heartbeats);
    lean_object * cancel = lean::is_scalar(cancel_opt) ? nullptr : lean_ctor_get(cancel_opt, 0);
    lean::scope_cancel_tk cancel_scope(cancel);
    lean::reset_heartbeat();
    lean::set_heartbeats(0);
    try {
        (void)checker.whnf(term);
        return 0;
    } catch (lean::heartbeat_exception const &) {
        return 2;
    } catch (lean::interrupted const &) {
        return 3;
    } catch (lean::kernel_exception const &) {
        return 1;
    } catch (lean::stack_space_exception const &) {
        return 4;
    } catch (...) {
        std::terminate();
    }
}

extern "C" uint8_t lean_ruby_check_with_limits(
    b_lean_obj_arg env_obj, b_lean_obj_arg term_obj, size_t max_heartbeats) {
    lean::environment env(env_obj, true);
    lean::expr term(term_obj, true);
    lean::type_checker checker(env);
    lean::scope_max_heartbeat max_scope(max_heartbeats);
    lean::reset_heartbeat();
    lean::set_heartbeats(0);
    try {
        (void)checker.check(term, lean::names());
        return 0;
    } catch (lean::heartbeat_exception const &) {
        return 2;
    } catch (lean::interrupted const &) {
        return 3;
    } catch (lean::kernel_exception const &) {
        return 1;
    } catch (lean::stack_space_exception const &) {
        return 4;
    } catch (...) {
        std::terminate();
    }
}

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

extern "C" uint64_t lean_ruby_infer_with_limits(
    b_lean_obj_arg env_obj, b_lean_obj_arg term_obj, size_t max_heartbeats, b_lean_obj_arg cancel_opt) {
    lean::environment env(env_obj, true);
    lean::expr term(term_obj, true);
    lean::scope_max_heartbeat max_scope(max_heartbeats);
    lean_object * cancel = lean::is_scalar(cancel_opt) ? nullptr : lean_ctor_get(cancel_opt, 0);
    lean::scope_cancel_tk cancel_scope(cancel);
    uint8_t result = 0;
    lean::type_checker checker(env);
    lean::reset_heartbeat();
    lean::set_heartbeats(0);
    uint64_t before = lean::get_num_heartbeats();
    try {
        (void)checker.infer(term);
    } catch (lean::heartbeat_exception const &) {
        result = 2;
    } catch (lean::interrupted const &) {
        result = 3;
    } catch (lean::kernel_exception const &) {
        result = 1;
    } catch (lean::stack_space_exception const &) {
        result = 4;
    } catch (...) {
        std::terminate();
    }
    return pack(result, before);
}

static uint8_t infer_status(lean::type_checker & checker, lean::expr const & term, size_t limit) {
    lean::scope_max_heartbeat max_scope(limit);
    try {
        (void)checker.infer(term);
        return 0;
    } catch (lean::heartbeat_exception const &) {
        return 2;
    } catch (lean::interrupted const &) {
        return 3;
    } catch (lean::kernel_exception const &) {
        return 1;
    } catch (lean::stack_space_exception const &) {
        return 4;
    } catch (...) {
        std::terminate();
    }
}

extern "C" uint64_t lean_ruby_infer_cumulative_pair(
    b_lean_obj_arg env_obj, b_lean_obj_arg first_obj, b_lean_obj_arg second_obj, size_t max_heartbeats) {
    lean::environment env(env_obj, true);
    lean::expr first(first_obj, true);
    lean::expr second(second_obj, true);
    lean::type_checker checker(env);
    lean::reset_heartbeat();
    lean::set_heartbeats(0);
    uint64_t before_first = lean::get_num_heartbeats();
    uint8_t first_status = infer_status(checker, first, max_heartbeats);
    uint64_t first_delta = lean::get_num_heartbeats() - before_first;
    uint64_t before_second = lean::get_num_heartbeats();
    uint8_t second_status = infer_status(checker, second, max_heartbeats);
    uint64_t second_delta = lean::get_num_heartbeats() - before_second;
    return (second_delta << 24) | (static_cast<uint64_t>(second_status) << 16) |
        (first_delta << 8) | first_status;
}

extern "C" uint64_t lean_ruby_infer_cancel_after_limit(
    b_lean_obj_arg env_obj, b_lean_obj_arg first_obj, b_lean_obj_arg second_obj,
    size_t max_heartbeats, b_lean_obj_arg cancel_token) {
    lean::environment env(env_obj, true);
    lean::expr first(first_obj, true);
    lean::expr second(second_obj, true);
    lean::type_checker checker(env);
    lean::reset_heartbeat();
    lean::set_heartbeats(0);
    uint8_t first_status = infer_status(checker, first, max_heartbeats);
    uint8_t result = first_status;
    uint64_t before = lean::get_num_heartbeats();
    if (first_status == 0) {
        lean::scope_cancel_tk cancel_scope(cancel_token);
        result = infer_status(checker, second, max_heartbeats);
    }
    return pack(result, before);
}
