#include <cstdint>
#include <mutex>

#include "kernel/local_ctx.h"

extern "C" uint16_t lean_ruby_kernel_local_ctx_signature(
    lean::b_obj_arg type_obj, lean::b_obj_arg value_obj) {
    lean::expr type = TO_REF(lean::expr, type_obj);
    lean::expr value = TO_REF(lean::expr, value_obj);
    uint16_t result = 0;

    lean::local_ctx ctx;
    lean::name id("localCtxId");
    lean::name user("displayName");
    lean::local_decl decl = ctx.mk_local_decl(id, user, type, lean::binder_info::Implicit);
    lean::expr fvar = decl.mk_ref();
    if (decl.get_idx() == 0 && decl.get_name() == id && decl.get_user_name() == user &&
        decl.get_type() == type && !decl.get_value() &&
        decl.get_info() == lean::binder_info::Implicit && fvar == lean::mk_fvar(id)) {
        result |= 1;
    }
    if (ctx.find_local_decl(id) && ctx.find_local_decl(fvar) &&
        ctx.get_local_decl(id).get_idx() == 0 && ctx.get_local_decl(fvar).get_type() == type &&
        ctx.get_type(fvar) == type) {
        result |= 2;
    }

    lean::name let_id("localCtxLetId");
    lean::name let_user("localCtxLet");
    lean::local_decl let_decl = ctx.mk_local_decl(let_id, let_user, type, value);
    if (let_decl.get_idx() == 1 && let_decl.get_info() == lean::binder_info::Default &&
        let_decl.get_value() && *let_decl.get_value() == value &&
        ctx.get_local_decl(lean::mk_fvar(let_id)).get_user_name() == let_user) {
        result |= 4;
    }

    lean::expr lambda = ctx.mk_lambda(fvar, fvar);
    if (lean::is_lambda(lambda) && lean::binding_name(lambda) == user &&
        lean::binding_domain(lambda) == type && lean::binding_body(lambda) == lean::mk_bvar(0) &&
        lean::binding_info(lambda) == lean::binder_info::Implicit) {
        result |= 8;
    }
    lean::expr pi = ctx.mk_pi(fvar, fvar);
    if (lean::is_pi(pi) && lean::binding_name(pi) == user &&
        lean::binding_domain(pi) == type && lean::binding_body(pi) == lean::mk_bvar(0) &&
        lean::binding_info(pi) == lean::binder_info::Implicit) {
        result |= 16;
    }

    lean::local_ctx lets;
    lean::name dead_id("localCtxDeadId");
    lean::expr dead = lets.mk_local_decl(dead_id, lean::name("dead"), type, value).mk_ref();
    lean::expr unused = lean::mk_const(lean::name("Nat.zero"));
    if (lets.mk_pi(1, &dead, unused, true) == unused) result |= 32;
    if (lets.mk_pi(1, &dead, unused, false) ==
        lean::mk_let(lean::name("dead"), type, value, unused)) result |= 64;

    if (!ctx.find_local_decl(lean::name("notPresent"))) result |= 128;
    bool binder_info_variants = true;
    lean::binder_info const infos[] = {
        lean::binder_info::Default, lean::binder_info::Implicit,
        lean::binder_info::StrictImplicit, lean::binder_info::InstImplicit
    };
    for (size_t i = 0; i < sizeof(infos) / sizeof(infos[0]); ++i) {
        lean::local_ctx variant_ctx;
        lean::name variant_id("localCtxBinder");
        variant_id = lean::name(variant_id, i);
        lean::name variant_user("binderUser");
        lean::local_decl variant_decl = variant_ctx.mk_local_decl(variant_id, variant_user, type, infos[i]);
        lean::expr variant_fvar = variant_decl.mk_ref();
        lean::expr variant_lambda = variant_ctx.mk_lambda(variant_fvar, variant_fvar);
        lean::expr variant_pi = variant_ctx.mk_pi(variant_fvar, variant_fvar);
        if (variant_decl.get_info() != infos[i] || lean::binding_info(variant_lambda) != infos[i] ||
            lean::binding_info(variant_pi) != infos[i]) binder_info_variants = false;
    }
    if (binder_info_variants) result |= 256;
    if (ctx.mk_lambda(0, nullptr, value) == value && ctx.mk_pi(0, nullptr, value) == value) result |= 512;
    lean::local_ctx dependent;
    lean::name type_id("localCtxType");
    lean::name value_id("localCtxValue");
    lean::expr type_fvar = dependent.mk_local_decl(type_id, lean::name("T"), type,
                                                   lean::binder_info::Default).mk_ref();
    lean::expr value_fvar = dependent.mk_local_decl(value_id, lean::name("x"), type_fvar,
                                                    lean::binder_info::Default).mk_ref();
    lean::expr fvars[] = {type_fvar, value_fvar};
    lean::expr dependent_lambda = dependent.mk_lambda(2, fvars, value_fvar);
    lean::expr dependent_expected = lean::mk_lambda(
        lean::name("T"), type,
        lean::mk_lambda(lean::name("x"), lean::mk_bvar(0), lean::mk_bvar(0)));
    if (dependent_lambda == dependent_expected) result |= 1024;
    if (lean::is_lambda(dependent_lambda) && lean::binding_name(dependent_lambda) == lean::name("T") &&
        lean::binding_domain(dependent_lambda) == type) result |= 2048;
    if (lean::is_lambda(dependent_lambda) && lean::is_lambda(lean::binding_body(dependent_lambda)) &&
        lean::binding_name(lean::binding_body(dependent_lambda)) == lean::name("x")) result |= 4096;
    if (lean::is_lambda(dependent_lambda) && lean::is_lambda(lean::binding_body(dependent_lambda)) &&
        lean::binding_domain(lean::binding_body(dependent_lambda)) == lean::mk_bvar(0)) result |= 8192;
    if (lean::is_lambda(dependent_lambda) && lean::is_lambda(lean::binding_body(dependent_lambda)) &&
        lean::binding_body(lean::binding_body(dependent_lambda)) == lean::mk_bvar(0)) result |= 16384;
    return result;
}

extern "C" uint8_t lean_ruby_kernel_local_ctx_rec_signature(
    lean::b_obj_arg type_obj, lean::b_obj_arg value_obj) {
    lean::expr type = TO_REF(lean::expr, type_obj);
    lean::local_ctx context;
    lean::local_decl decl = context.mk_local_decl(
        lean::name("localCtxRec"), lean::name("rec"), type, lean::binder_info::Rec);
    lean::expr fvar = decl.mk_ref();
    uint8_t result = 0;
    if (decl.get_info() == lean::binder_info::Rec) result |= 1;
    if (lean::binding_info(context.mk_lambda(fvar, fvar)) == lean::binder_info::Rec) result |= 2;
    if (lean::binding_info(context.mk_pi(fvar, fvar)) == lean::binder_info::Rec) result |= 4;
    return result;
}
