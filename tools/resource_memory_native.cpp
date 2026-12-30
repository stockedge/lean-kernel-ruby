#include "runtime/memory.h"

extern "C" lean_obj_res lean_ruby_set_max_memory(size_t bytes) {
    lean::set_max_memory(bytes);
    return lean_box(0);
}
