/* Native allocator for the extracted solver. The abstract memory model does
 * not have a finite address space or allocation failure. */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

_Static_assert(SIZE_MAX == UINT64_MAX, "the extracted solver uses a 64-bit size_t");
_Static_assert(PTRDIFF_MAX == INT64_MAX, "the extracted solver uses 64-bit pointer indices");

static _Noreturn void allocation_failure(const char *why) {
    fprintf(stderr, "Mikan allocation failed: %s\n", why);
    abort();
}

char *isabelle_llvm_calloc(size_t n, size_t stride) {
    if (n == 0 || stride == 0 || n > (size_t)PTRDIFF_MAX / stride)
        allocation_failure("array size is outside the native address range");
    char *p = calloc(n, stride);
    if (!p) allocation_failure("out of memory");
    return p;
}

void isabelle_llvm_free(char *p) {
    free(p);
}
