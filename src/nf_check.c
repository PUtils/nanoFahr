/* The startup check for the rules in nf_vm.h. */
#include <stddef.h>
#include "nf_vm.h"

#define NF_NUM_REGIONS 6
#define NF_MAX_CODE_LEN 0x2000000000000000ULL

typedef struct {
    uintptr_t start;
    uintptr_t end;
} nf_region;

/* An empty region overlaps nothing. Returns 0 if the range wraps. */
static int nf_region_of(const void *ptr, uint64_t len, nf_region *r)
{
    r->start = (uintptr_t)ptr;
    r->end = r->start + (uintptr_t)len;
    return r->end >= r->start;
}

static int nf_disjoint(const nf_region *a, const nf_region *b)
{
    return a->start == a->end || b->start == b->end || a->start >= b->end || b->start >= a->end;
}

int nf_check(const nf_prog *p, const nf_state *s)
{
    nf_region regions[NF_NUM_REGIONS];
    int i;
    int j;

    if (p == NULL || s == NULL) {
        return NF_CHECK_NULL;
    }
    if ((p->code == NULL && p->code_len != 0) ||
        (p->mem == NULL && p->mem_size != 0) ||
        (p->granted == NULL && p->granted_len != 0) ||
        (p->io_buf == NULL && p->io_cap != 0) ||
        (p->host == NULL && p->granted_len != 0) ||
        (p->host_io == NULL && p->granted_len != 0)) {
        return NF_CHECK_NULL;
    }
    if (p->code_len > NF_MAX_CODE_LEN) {
        return NF_CHECK_SIZE;
    }
    if (!nf_region_of(p->code, p->code_len * NF_INSTR_BYTES, &regions[0]) ||
        !nf_region_of(p->mem, p->mem_size, &regions[1]) ||
        !nf_region_of(p->granted, p->granted_len, &regions[2]) ||
        !nf_region_of(p, sizeof(nf_prog), &regions[3]) ||
        !nf_region_of(s, sizeof(nf_state), &regions[4]) ||
        !nf_region_of(p->io_buf, p->io_cap, &regions[5])) {
        return NF_CHECK_SIZE;
    }
    for (i = 0; i < NF_NUM_REGIONS; i = i + 1) {
        for (j = i + 1; j < NF_NUM_REGIONS; j = j + 1) {
            if (!nf_disjoint(&regions[i], &regions[j])) {
                return NF_CHECK_OVERLAP;
            }
        }
    }
    return NF_CHECK_OK;
}

/* The regions of an instance that a step can change, then those it only reads.
   The ranges were already checked by nf_check, so none of these wrap. */
static void nf_instance_regions(const nf_instance *in, nf_region *r)
{
    nf_region_of(in->prog.mem, in->prog.mem_size, &r[0]);
    nf_region_of(&in->state, sizeof(nf_state), &r[1]);
    nf_region_of(in->prog.io_buf, in->prog.io_cap, &r[2]);
    nf_region_of(in->prog.code, in->prog.code_len * NF_INSTR_BYTES, &r[3]);
    nf_region_of(in->prog.granted, in->prog.granted_len, &r[4]);
    nf_region_of(&in->prog, sizeof(nf_prog), &r[5]);
}

int nf_check_system(const nf_instance *insts, uint64_t count)
{
    uint64_t a;
    uint64_t b;
    int x;
    int y;

    if (insts == NULL && count != 0) {
        return NF_CHECK_NULL;
    }
    for (a = 0; a < count; a = a + 1) {
        int code = nf_check(&insts[a].prog, &insts[a].state);
        if (code != NF_CHECK_OK) {
            return code;
        }
    }
    for (a = 0; a < count; a = a + 1) {
        for (b = 0; b < count; b = b + 1) {
            nf_region ra[NF_NUM_REGIONS];
            nf_region rb[NF_NUM_REGIONS];
            if (a == b) {
                continue;
            }
            nf_instance_regions(&insts[a], ra);
            nf_instance_regions(&insts[b], rb);
            /* What a can write must not touch anything of b's. */
            for (x = 0; x < 3; x = x + 1) {
                for (y = 0; y < NF_NUM_REGIONS; y = y + 1) {
                    if (!nf_disjoint(&ra[x], &rb[y])) {
                        return NF_CHECK_OVERLAP;
                    }
                }
            }
        }
    }
    return NF_CHECK_OK;
}
