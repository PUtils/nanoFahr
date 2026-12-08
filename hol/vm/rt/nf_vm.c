/* The C side of nf_vm.h: lays instances out in the Pancake program's memory, calls hol/vm/api.pnk's entry points, and is the VM's
   @host and @hostio. It moves bytes and decides nothing the machine decides: every check before a host runs is vm.pnk's.

   Each instance is one block of the VM's memory, from b, every part a whole number of words:
     b+0     the nf_instance it belongs to, which no Pancake code writes
     b+64    the control block of vm.pnk, 128 bytes
     b+192   the registers, 128 bytes
     b+320   the scratch buffer @host and @hostio read, 24 + io_cap bytes
     then    the buffer they write, 16 + io_cap bytes; the capability table, a word each; the code; the memory; the table vm_prep
             writes for vm_fast, 16 bytes an instruction
   so the scratch buffer a foreign call is given leads back to its instance. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_vm.h"

extern void cml_main(void);
extern void *cml_heap;
extern void *cml_stack;
extern void *cml_stackend;
extern void nf_pk_step(uint64_t k);
extern void nf_pk_run(uint64_t k, uint64_t pt);
extern void nf_pk_run_slow(uint64_t k);
extern void nf_pk_sys_run(uint64_t ks, uint64_t n, uint64_t sp, uint64_t len);

#define CTRL 64
#define REGS 192
#define SCRATCH 320
#define MIB (1024ULL * 1024ULL)

struct nf_instance {
    uint8_t *block;
    uint64_t k;
    uint8_t *code, *mem, *tbl;
    nf_host_fn host;
    nf_host_io_fn host_io;
    void *ctx;
    nf_instance *older;
};

static uint8_t *base, *top, *next;
static nf_instance *newest;
static int ready, busy;

void cml_exit(int arg) {
    fprintf(stderr, "nf_vm: the CakeML runtime stopped with code %d\n", arg);
    abort();
}

void cml_err(int arg) { cml_exit(arg); }

/* cake's x86-64 code calls this to make code it wrote at run time visible; the VM writes none, and x86-64 needs no flush. */
void cml_clear(void) {}

/* A word of the VM's memory, in the host's byte order: the Pancake side reads and writes these words with its own loads and
   stores, which are native. */
static void put64(uint8_t *p, uint64_t v) { memcpy(p, &v, sizeof v); }
static uint64_t get64(const uint8_t *p) { uint64_t v; memcpy(&v, p, sizeof v); return v; }
/* A word of @host's and @hostio's buffers, least significant byte first: the Pancake side writes and reads them with store_le and
   load_le. */
static void put_le(uint8_t *p, uint64_t v) { for (int i = 0; i < 8; i++) p[i] = (uint8_t)(v >> (8 * i)); }
static uint64_t get_le(const uint8_t *p) { uint64_t v = 0; for (int i = 7; i >= 0; i--) v = (v << 8) | p[i]; return v; }
static uint64_t words(uint64_t n) { return (n + 7) & ~7ULL; }

/* main's only foreign call: where the VM's memory starts. */
void ffinfbase(uint8_t *c, long clen, uint8_t *a, long alen) {
    (void)c; (void)clen; (void)alen;
    base = a;
}

static nf_instance *owner(uint8_t *sb) {
    nf_instance *inst;
    memcpy(&inst, sb - SCRATCH, sizeof inst);
    return inst;
}

/* The capability, r1 and r2 in; the answer out. */
void ffihost(uint8_t *c, long clen, uint8_t *a, long alen) {
    (void)clen; (void)alen;
    nf_instance *inst = owner(c);
    uint64_t r = 0;
    if (inst->host != NULL) r = inst->host(inst->ctx, (uint32_t)get_le(c), get_le(c + 8), get_le(c + 16));
    put_le(a, r);
}

/* The capability, r5, the output limit and the input in; the answer, a length and that many bytes out. */
void ffihostio(uint8_t *c, long clen, uint8_t *a, long alen) {
    nf_instance *inst = owner(c);
    uint64_t r = 0, len = 0;
    if (inst->host_io != NULL)
        r = inst->host_io(inst->ctx, (uint32_t)get_le(c), get_le(c + 8), c + 24, (uint64_t)clen - 24, a + 16, (uint64_t)alen - 16,
                          &len);
    put_le(a, r);
    put_le(a + 8, len);
}

int nf_init(uint64_t heap_bytes) {
    if (ready) return 1;
    uint64_t heap = (heap_bytes + MIB - 1) / MIB * MIB, stack = 64 * MIB;
    if (heap < MIB || heap > (1ULL << 46)) return 2;
    cml_heap = malloc((size_t)(heap + stack));
    if (cml_heap == NULL) return 2;
    cml_stack = (uint8_t *)cml_heap + heap;
    cml_stackend = (uint8_t *)cml_stack + stack;
    cml_main();
    if (base == NULL || base < (uint8_t *)cml_heap || base >= (uint8_t *)cml_stack) {
        fprintf(stderr, "nf_vm: the VM's memory is not where it was put\n");
        abort();
    }
    top = cml_stack;
    next = base + 64;
    ready = 1;
    return 0;
}

/* n bytes of the VM's memory, a whole number of words, or NULL. */
static uint8_t *take(uint64_t n) {
    if (n > (uint64_t)(top - next)) return NULL;
    uint8_t *p = next;
    next += n;
    return p;
}

nf_instance *nf_new(uint64_t code_len, uint64_t mem_size, const uint32_t *caps, uint64_t caps_len, uint64_t io_cap,
                    uint64_t modules) {
    if (!ready || busy) return NULL;
    if (code_len >= (1ULL << 40) || mem_size >= (1ULL << 46) || caps_len >= (1ULL << 40) || io_cap >= (1ULL << 32)) return NULL;
    uint64_t sb = SCRATCH, ob = sb + words(24 + io_cap), tb = ob + words(16 + io_cap), cd = tb + caps_len * 8,
             mm = cd + code_len * 8, pt = mm + words(mem_size), vr = pt + code_len * 16, end = vr + 256;
    nf_instance *inst = malloc(sizeof *inst);
    if (inst == NULL) return NULL;
    uint8_t *b = take(end);
    if (b == NULL) { free(inst); return NULL; }
    memset(b, 0, (size_t)end);
    memcpy(b, &inst, sizeof inst);
    uint8_t *k = b + CTRL;
    put64(k + 32, (uint64_t)(uintptr_t)(b + REGS));
    put64(k + 40, (uint64_t)(uintptr_t)(b + mm));
    put64(k + 48, mem_size);
    put64(k + 56, (uint64_t)(uintptr_t)(b + cd));
    put64(k + 64, code_len);
    put64(k + 72, modules & NF_MODULES_BUILT);
    put64(k + 80, (uint64_t)(uintptr_t)(b + tb));
    put64(k + 88, caps_len);
    put64(k + 96, io_cap);
    put64(k + 104, (uint64_t)(uintptr_t)(b + sb));
    put64(k + 112, (uint64_t)(uintptr_t)(b + ob));
    put64(k + 120, (uint64_t)(uintptr_t)(b + vr));
    for (uint64_t i = 0; i < caps_len; i++) put64(b + tb + 8 * i, caps[i]);
    inst->block = b;
    inst->k = (uint64_t)(uintptr_t)k;
    inst->code = b + cd;
    inst->mem = b + mm;
    inst->tbl = b + pt;
    inst->host = NULL;
    inst->host_io = NULL;
    inst->ctx = NULL;
    inst->older = newest;
    newest = inst;
    return inst;
}

void nf_clear(void) {
    if (!ready || busy) return;
    while (newest != NULL) {
        nf_instance *o = newest->older;
        free(newest);
        newest = o;
    }
    next = base + 64;
}

uint8_t *nf_code(nf_instance *inst) { return inst->code; }
uint8_t *nf_mem(nf_instance *inst) { return inst->mem; }
uint64_t *nf_regs(nf_instance *inst) { return (uint64_t *)(void *)(inst->block + REGS); }
nf_state *nf_state_of(nf_instance *inst) { return (nf_state *)(void *)(inst->block + CTRL); }

void nf_set_host(nf_instance *inst, nf_host_fn host, nf_host_io_fn host_io, void *ctx) {
    inst->host = host;
    inst->host_io = host_io;
    inst->ctx = ctx;
}

int nf_step(nf_instance *inst) {
    if (!ready || busy) return NF_API_BUSY;
    busy = 1;
    nf_pk_step(inst->k);
    busy = 0;
    return NF_API_OK;
}

int nf_run(nf_instance *inst) {
    if (!ready || busy) return NF_API_BUSY;
    busy = 1;
    nf_pk_run(inst->k, (uint64_t)(uintptr_t)inst->tbl);
    busy = 0;
    return NF_API_OK;
}

/* Whether fn was made from this instance's code. Before the function, nftr puts the bytecode, then its length in instructions, its
   modules and the mark "nftr-a64", 8 bytes each. */
static int made_from(const nf_instance *inst, nf_native_fn *fn) {
    const uint8_t *f = (const uint8_t *)(uintptr_t)fn, *k = inst->block + CTRL;
    if (f == NULL || memcmp(f - 8, "nftr-a64", 8) != 0) return 0;
    uint64_t n = get64(k + 64);
    return get64(f - 24) == n && get64(f - 16) == get64(k + 72) && memcmp(f - 24 - 8 * n, inst->code, (size_t)(8 * n)) == 0;
}

int nf_run_native(nf_instance *inst, nf_native_fn *fn) {
    if (!ready || busy) return NF_API_BUSY;
    if (!made_from(inst, fn)) return nf_run(inst);
    busy = 1;
    fn((nf_state *)(void *)(inst->block + CTRL), (void (*)(nf_state *))(void (*)(void))nf_pk_step);
    busy = 0;
    return NF_API_OK;
}

int nf_run_slow(nf_instance *inst) {
    if (!ready || busy) return NF_API_BUSY;
    busy = 1;
    nf_pk_run_slow(inst->k);
    busy = 0;
    return NF_API_OK;
}

int nf_sys_run(nf_instance *const *insts, uint64_t count, const uint64_t *sched, uint64_t sched_len) {
    if (!ready || busy) return NF_API_BUSY;
    if (count >= (1ULL << 40) || sched_len >= (1ULL << 40)) return NF_API_NO_ROOM;
    /* The table of control blocks and the schedule go in the VM's memory too, for this call only. */
    uint8_t *mark = next, *p = take(8 + 8 * count + 8 * sched_len);
    if (p == NULL) return NF_API_NO_ROOM;
    for (uint64_t i = 0; i < count; i++) put64(p + 8 + 8 * i, insts[i]->k);
    for (uint64_t j = 0; j < sched_len; j++) put64(p + 8 + 8 * count + 8 * j, sched[j]);
    busy = 1;
    nf_pk_sys_run((uint64_t)(uintptr_t)(p + 8), count, (uint64_t)(uintptr_t)(p + 8 + 8 * count), sched_len);
    busy = 0;
    uint64_t r = get64(p);
    next = mark;
    return r == 0 ? NF_API_OK : NF_API_NO_INSTANCE;
}
