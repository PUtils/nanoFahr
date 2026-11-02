/* The startup check for the rules in nf_vm.h. */
#include <stddef.h>
#include "nf_vm.h"

#define NF_NUM_REGIONS 5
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
        (p->host == NULL && p->granted_len != 0)) {
        return NF_CHECK_NULL;
    }
    if (p->code_len > NF_MAX_CODE_LEN) {
        return NF_CHECK_SIZE;
    }
    if (!nf_region_of(p->code, p->code_len * NF_INSTR_BYTES, &regions[0]) ||
        !nf_region_of(p->mem, p->mem_size, &regions[1]) ||
        !nf_region_of(p->granted, p->granted_len, &regions[2]) ||
        !nf_region_of(p, sizeof(nf_prog), &regions[3]) ||
        !nf_region_of(s, sizeof(nf_state), &regions[4])) {
        return NF_CHECK_SIZE;
    }
    for (i = 0; i < NF_NUM_REGIONS; i = i + 1) {
        for (j = i + 1; j < NF_NUM_REGIONS; j = j + 1) {
            if (regions[i].start != regions[i].end &&
                regions[j].start != regions[j].end &&
                regions[i].start < regions[j].end &&
                regions[j].start < regions[i].end) {
                return NF_CHECK_OVERLAP;
            }
        }
    }
    return NF_CHECK_OK;
}
