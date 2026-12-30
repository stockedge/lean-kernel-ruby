#include <cstdint>
#include <mutex>

#include "kernel/for_each_fn.h"

extern "C" uint64_t lean_traversal_for_each_stats(b_lean_obj_arg term_obj) {
    lean::expr term(term_obj, true);
    uint64_t count = 0;
    uint64_t offset_sum = 0;
    lean::for_each(term, [&](lean::expr const &, unsigned offset) {
        ++count;
        offset_sum += offset;
        return true;
    });
    return (count << 32) | (offset_sum & 0xFFFFFFFFu);
}

extern "C" uint64_t lean_traversal_for_each_order(b_lean_obj_arg term_obj) {
    lean::expr term(term_obj, true);
    uint64_t sequence = 0;
    unsigned count = 0;
    lean::for_each(term, [&](lean::expr const & e, unsigned offset) {
        // A byte records expr_kind plus binding depth. Probe terms stay below
        // eight visits and sixteen nested binders, so the full order fits.
        auto kind = static_cast<unsigned>(e.kind());
        sequence |= static_cast<uint64_t>(kind + 16 * offset) << (count * 8);
        ++count;
        return true;
    });
    return sequence;
}

extern "C" uint64_t lean_traversal_for_each_pruned_order(b_lean_obj_arg term_obj) {
    lean::expr term(term_obj, true);
    uint64_t sequence = 0;
    unsigned count = 0;
    lean::for_each(term, [&](lean::expr const & e, unsigned offset) {
        auto kind = static_cast<unsigned>(e.kind());
        sequence |= static_cast<uint64_t>(kind + 16 * offset) << (count * 8);
        ++count;
        return false;
    });
    return sequence;
}
