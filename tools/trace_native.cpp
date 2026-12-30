#include <cstdint>
#include <mutex>

#include "kernel/trace.h"
#include "library/elab_environment.h"
#include "util/options.h"

using namespace lean;

extern "C" uint64_t lean_trace_native_emit(
    b_lean_obj_arg env_obj, b_lean_obj_arg cls_obj, uint8_t enabled, uint8_t mode) {
    lean::elab_environment env(env_obj, true);
    lean::name cls(cls_obj, true);
    lean::options opts;
    opts = opts.update(lean::name("trace") + cls, enabled != 0);
    uint64_t deferred = 0;
    bool threw = false;
    {
        lean::scope_trace_env scope(env, opts);
        try {
            lean_trace(cls, {
                ++deferred;
                if (mode == 0) {
                    lean::tout() << "visible\n";
                } else if (mode == 1) {
                    lean::tout() << "partial\n";
                    throw 1;
                } else if (mode == 2) {
                    lean::tout() << "inner\n";
                }
            });
        } catch (...) {
            threw = true;
        }
    }
    return (deferred << 1) | (threw ? 1 : 0);
}

extern "C" uint64_t lean_trace_native_nested(
    b_lean_obj_arg env_obj, b_lean_obj_arg cls_obj) {
    lean::elab_environment env(env_obj, true);
    lean::name cls(cls_obj, true);
    lean::options outer;
    outer = outer.update(lean::name("trace") + cls, false);
    lean::options inner = outer.update(lean::name("trace") + cls, true);
    uint64_t deferred = 0;
    {
        lean::scope_trace_env outer_scope(env, outer);
        lean_trace(cls, { ++deferred; lean::tout() << "outer-before\n"; });
        {
            lean::scope_trace_env inner_scope(env, inner);
            lean_trace(cls, { ++deferred; lean::tout() << "inner\n"; });
        }
        lean_trace(cls, { ++deferred; lean::tout() << "outer-after\n"; });
    }
    return deferred;
}

extern "C" uint64_t lean_trace_native_inherited(
    b_lean_obj_arg env_obj, b_lean_obj_arg cls_obj, b_lean_obj_arg parent_obj) {
    lean::elab_environment env(env_obj, true);
    lean::name cls(cls_obj, true);
    lean::name parent(parent_obj, true);
    lean::options opts;
    opts = opts.update(lean::name("trace") + parent, true);
    uint64_t deferred = 0;
    {
        lean::scope_trace_env scope(env, opts);
        lean_trace(cls, { ++deferred; lean::tout() << "inherited\n"; });
    }
    return deferred << 1;
}
