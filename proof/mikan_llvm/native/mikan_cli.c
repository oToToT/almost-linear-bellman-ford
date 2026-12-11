/* Unverified host I/O for the extracted Mikan word solver. */
#include <errno.h>
#include <inttypes.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

struct mikan_arc64 { uint64_t tail, head; int64_t weight; };
_Static_assert(sizeof(struct mikan_arc64) == 24, "arc ABI requires three 64-bit fields");
_Static_assert(offsetof(struct mikan_arc64, head) == 8, "unexpected head offset");
_Static_assert(offsetof(struct mikan_arc64, weight) == 16, "unexpected weight offset");

extern int mikan_run_i64(uint64_t, uint64_t, uint64_t,
                         const struct mikan_arc64 *, uint64_t *, void **, void **);
extern unsigned mikan_get_mark(const void *, uint64_t);
extern uint64_t mikan_get_limb(const void *, uint64_t, unsigned);
extern void mikan_free_result(void *, void *);

static int read_u64(uint64_t *out) {
    char buf[128], *end;
    if (scanf("%127s", buf) != 1 || buf[0] == '-') return 0;
    errno = 0;
    uintmax_t v = strtoumax(buf, &end, 10);
    if (errno || end == buf || *end || v > UINT64_MAX) return 0;
    *out = (uint64_t)v;
    return 1;
}

static int read_i64(int64_t *out) {
    char buf[128], *end;
    if (scanf("%127s", buf) != 1) return 0;
    errno = 0;
    intmax_t v = strtoimax(buf, &end, 10);
    if (errno || end == buf || *end || v < INT64_MIN || v > INT64_MAX) return 0;
    *out = (int64_t)v;
    return 1;
}

static void print_i1024(const void *labels, uint64_t i) {
    uint64_t a[16];
    char digits[310];
    size_t used = 0;
    for (unsigned k = 0; k < 16; ++k) a[k] = mikan_get_limb(labels, i, k);
    if (a[15] >> 63) {
        uint64_t carry = 1;
        putchar('-');
        for (unsigned k = 0; k < 16; ++k) {
            a[k] = ~a[k] + carry;
            carry = carry && !a[k];
        }
    }
    for (;;) {
        unsigned __int128 remainder = 0;
        uint64_t nonzero = 0;
        for (unsigned k = 16; k-- > 0;) {
            const unsigned __int128 v = (remainder << 64) | a[k];
            a[k] = (uint64_t)(v / 10);
            remainder = v % 10;
            nonzero |= a[k];
        }
        digits[used++] = (char)('0' + remainder);
        if (!nonzero) break;
    }
    while (used) putchar(digits[--used]);
}

int main(void) {
    uint64_t n, m, source, tag;
    void *marks, *labels;
    if (!read_u64(&n) || !read_u64(&m) || !read_u64(&source) ||
        m > PTRDIFF_MAX / sizeof(struct mikan_arc64)) {
        fputs("expected: n m source, then m triples (tail head weight)\n", stderr);
        return 2;
    }
    struct mikan_arc64 *arcs = m ? calloc((size_t)m, sizeof *arcs) : NULL;
    if (m && !arcs) {
        fputs("unable to allocate input graph\n", stderr);
        return 2;
    }
    for (uint64_t i = 0; i < m; ++i) {
        if (!read_u64(&arcs[i].tail) || !read_u64(&arcs[i].head) ||
            !read_i64(&arcs[i].weight)) {
            free(arcs);
            fputs("each arc needs two uint64 endpoints and one int64 weight\n", stderr);
            return 2;
        }
    }
    int status = mikan_run_i64(n, m, source, arcs, &tag, &marks, &labels);
    free(arcs);
    if (status) {
        fputs("unable to allocate verified-word input graph\n", stderr);
        return status;
    }
    switch (tag) {
    case 0: puts("invalid"); break;
    case 1: puts("negative cycle"); break;
    case 2: puts("overflow"); break;
    case 3:
        for (uint64_t i = 0; i < n; ++i) {
            if (i) putchar(' ');
            if (mikan_get_mark(marks, i)) print_i1024(labels, i);
            else fputs("inf", stdout);
        }
        putchar('\n');
        break;
    default:
        fputs("unexpected result tag\n", stderr);
        status = 2;
    }
    mikan_free_result(marks, labels);
    return status;
}
