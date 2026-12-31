#include <cstdint>
#include <exception>
#include <mutex>

#include "kernel/environment.h"
#include "kernel/kernel_exception.h"
#include "runtime/alloc.h"
#include "runtime/interrupt.h"

extern "C" lean::object * lean_environment_add(lean::b_obj_arg env, lean::b_obj_arg info);

extern "C" uint8_t lean_ruby_add_decl_with_limits(
    b_lean_obj_arg env_obj, b_lean_obj_arg decl_obj, size_t max_heartbeats, b_lean_obj_arg cancel_opt) {
    lean::environment env(env_obj, true);
    lean::declaration decl(decl_obj, true);
    lean::scope_max_heartbeat heartbeat_scope(max_heartbeats);
    lean::scope_max_rec_depth depth_scope(0);
    lean_object * cancel = lean::is_scalar(cancel_opt) ? nullptr : lean_ctor_get(cancel_opt, 0);
    lean::scope_cancel_tk cancel_scope(cancel);
    lean::reset_heartbeat();
    lean::set_heartbeats(0);
    try {
        (void)env.add(decl);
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

extern "C" lean::object * lean_ruby_add_constant_info(
    b_lean_obj_arg env_obj, b_lean_obj_arg info_obj) {
    lean::environment env(env_obj, true);
    lean::constant_info info(info_obj, true);
    return lean_environment_add(env.to_obj_arg(), info.to_obj_arg());
}
