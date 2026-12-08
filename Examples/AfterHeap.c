#include <lean/lean.h>

#ifdef LEAN_MIMALLOC
struct heap_totals {
    size_t blocks;
    size_t usable_bytes;
};

static bool count_area(const mi_heap_t *heap, const mi_heap_area_t *area,
                       void *block, size_t block_size, void *data) {
    (void)heap;
    (void)block;
    (void)block_size;
    struct heap_totals *totals = data;
    totals->blocks += area->used;
    totals->usable_bytes += area->used * area->block_size;
    return true;
}
#endif

LEAN_EXPORT lean_obj_res leancro_heap_usage(void) {
    lean_object *result = lean_box(0);  /* none */
#ifdef LEAN_MIMALLOC
    struct heap_totals totals = {0, 0};
    if (mi_heap_visit_blocks(mi_heap_main(), false, count_area, &totals)) {
        lean_object *pair = lean_alloc_ctor(0, 2, 0);
        lean_ctor_set(pair, 0, lean_usize_to_nat(totals.blocks));
        lean_ctor_set(pair, 1, lean_usize_to_nat(totals.usable_bytes));
        result = lean_alloc_ctor(1, 1, 0);  /* some pair */
        lean_ctor_set(result, 0, pair);
    }
#endif
    return lean_io_result_mk_ok(result);
}
