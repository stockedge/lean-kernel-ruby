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
