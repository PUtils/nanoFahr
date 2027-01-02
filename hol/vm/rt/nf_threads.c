/* The C side of nf_threads.h. It lays threads out in the VM copies' memories, runs them with the proved VM, and does the thread
   operations of hol/threadsScript.sml (op_eff, release_eff) between VM calls, under one lock. Each function below that does an
   operation follows the definition of the same name there; that correspondence is what the tests check, as it is not proved.

   How a thread stops at its thread operations: each thread's copy of its code has the first byte of every thread-operation
   instruction set to 0, which no instruction has. The machine traps Illegal there, with the pc unchanged and the step's fuel paid,
   exactly what it would have paid for the host call, as every instruction costs the same. The runtime then sets the status back to
   running and does the operation itself; if the operation must wait, it gives the fuel back, which is the model's step not taken.

   Each instance is laid out as rt/nf_vm.c lays it out, from b:
     b+0     the nft_thread it belongs to
     b+64    the control block of vm.pnk, 128 bytes
     b+192   the registers, 128 bytes
     b+320   the scratch buffer @host and @hostio read, 24 + io_cap bytes
     then    the buffer they write, 16 + io_cap bytes; the capability table; the code; the memory; vm_prep's table */
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nf_threads.h"

#define CTRL 64
#define REGS 192
#define SCRATCH 320
#define MIB (1024ULL * 1024ULL)

/* ---- The VM copies ---- */

typedef struct vmcopy {
    void (*main)(void);
    void **heap, **stack, **stackend;
    void (*step)(uint64_t k);
    void (*prep)(uint64_t k, uint64_t pt);
    void (*fast)(uint64_t k, uint64_t pt);
    uint8_t *base, *top, *next;
    struct freeblk *free;
    int ready;
} vmcopy;

typedef struct freeblk {
    struct freeblk *next;
    uint8_t *p;
    uint64_t n;
} freeblk;

static vmcopy copies[NFT_MAX_CORES];
static nft_sys *current;

static void die(int code) {
    fprintf(stderr, "nf_threads: the CakeML runtime stopped with code %d\n", code);
    abort();
}

/* A word of a copy's control block or capability table, in the host's byte order: the Pancake side reads these words with its own
   loads, which are native. */
static void put64(uint8_t *p, uint64_t v) { memcpy(p, &v, sizeof v); }
/* A word of @host's and @hostio's buffers, or of a thread's memory, least significant byte first: the Pancake side writes and reads
   the buffers with store_le and load_le, and the machine reads memory words with load_le. */
static void put_le(uint8_t *p, uint64_t v) { for (int i = 0; i < 8; i++) p[i] = (uint8_t)(v >> (8 * i)); }
static uint64_t get_le(const uint8_t *p) { uint64_t v = 0; for (int i = 7; i >= 0; i--) v = (v << 8) | p[i]; return v; }
static uint64_t words(uint64_t n) { return (n + 7) & ~7ULL; }

static void ffi_host(uint8_t *c, long clen, uint8_t *a, long alen);
static void ffi_hostio(uint8_t *c, long clen, uint8_t *a, long alen);

#define COPY(N)                                                                                                              \
    extern void vm##N##_cml_main(void);                                                                                     \
    extern void *vm##N##_cml_heap, *vm##N##_cml_stack, *vm##N##_cml_stackend;                                               \
    extern void vm##N##_nft_pk_step(uint64_t);                                                                              \
    extern void vm##N##_nft_pk_prep(uint64_t, uint64_t);                                                                    \
    extern void vm##N##_nft_pk_fast(uint64_t, uint64_t);                                                                    \
    void vm##N##_ffinfbase(uint8_t *c, long cl, uint8_t *a, long al) { (void)c; (void)cl; (void)al; copies[N].base = a; }   \
    void vm##N##_ffihost(uint8_t *c, long cl, uint8_t *a, long al) { ffi_host(c, cl, a, al); }                              \
    void vm##N##_ffihostio(uint8_t *c, long cl, uint8_t *a, long al) { ffi_hostio(c, cl, a, al); }                          \
    void vm##N##_cml_exit(int x) { die(x); }                                                                                \
    void vm##N##_cml_err(int x) { die(x); }                                                                                 \
    void vm##N##_cml_clear(void) {}                                                                                         \
    static void bind##N(void) {                                                                                             \
        copies[N].main = vm##N##_cml_main;                                                                                  \
        copies[N].heap = &vm##N##_cml_heap;                                                                                 \
        copies[N].stack = &vm##N##_cml_stack;                                                                               \
        copies[N].stackend = &vm##N##_cml_stackend;                                                                         \
        copies[N].step = vm##N##_nft_pk_step;                                                                               \
        copies[N].prep = vm##N##_nft_pk_prep;                                                                               \
        copies[N].fast = vm##N##_nft_pk_fast;                                                                               \
    }

COPY(0) COPY(1) COPY(2) COPY(3) COPY(4) COPY(5) COPY(6) COPY(7)

static void bind_all(void) { bind0(); bind1(); bind2(); bind3(); bind4(); bind5(); bind6(); bind7(); }

static int copy_init(int n, uint64_t heap_bytes) {
    vmcopy *v = &copies[n];
    if (v->ready) {
        v->next = v->base + 64;
        while (v->free) { freeblk *f = v->free; v->free = f->next; free(f); }
        return 0;
    }
    uint64_t heap = (heap_bytes + MIB - 1) / MIB * MIB, stack = 64 * MIB;
    if (heap < MIB || heap > (1ULL << 46)) return 2;
    uint8_t *h = malloc((size_t)(heap + stack));
    if (h == NULL) return 2;
    *v->heap = h;
    *v->stack = h + heap;
    *v->stackend = h + heap + stack;
    v->main();
    if (v->base == NULL || v->base < h || v->base >= h + heap) {
        fprintf(stderr, "nf_threads: a VM copy's memory is not where it was put\n");
        abort();
    }
    v->top = h + heap;
    v->next = v->base + 64;
    v->ready = 1;
    return 0;
}

static uint8_t *take(vmcopy *v, uint64_t n) {
    for (freeblk **f = &v->free; *f != NULL; f = &(*f)->next)
        if ((*f)->n == n) {
            freeblk *g = *f;
            uint8_t *p = g->p;
            *f = g->next;
            free(g);
            return p;
        }
    if (n > (uint64_t)(v->top - v->next)) return NULL;
    uint8_t *p = v->next;
    v->next += n;
    return p;
}

static void give_back(vmcopy *v, uint8_t *p, uint64_t n) {
    freeblk *f = malloc(sizeof *f);
    if (f == NULL) return;
    f->p = p;
    f->n = n;
    f->next = v->free;
    v->free = f;
}

/* ---- The system ---- */

typedef struct block {
    uint64_t refs, len;
    uint8_t bytes[];
} block;

typedef struct msg {
    struct msg *next;
    block *blk;     /* a shared block, or NULL for bytes */
    uint64_t len;
    uint8_t bytes[];
} msg;

typedef struct nft_chan nft_chan;

enum { H_NONE, H_TX, H_RX, H_SHR };

typedef struct obj {
    int kind;
    nft_chan *chan;
    block *blk;
} obj;

/* A program, shared by a thread and the children it spawns. is_op[i] is the operation instruction i is, or 0. */
typedef struct prog {
    uint8_t *code, *is_op;
    uint64_t code_len, mem_size, io_cap, modules, caps_len;
    uint32_t *caps;
    int refs;
} prog;

struct nft_thread {
    nft_sys *sys;
    nft_thread *next_all;
    int core, running, released, prepped;
    uint8_t *block;
    uint64_t block_size, k;
    uint8_t *code, *mem, *tbl;
    prog *pg;
    void *ctx;
    uint64_t *name;
    size_t name_len;
    obj *hs;
    uint64_t hcap, cnt;
    nft_thread **kids;
    uint64_t kcap;
    nft_chan *wait;
};

/* tx and rx are the threads holding the ends, NULL once gone. The messages are those sent and not yet taken; a receiving end that is
   gone takes them with it. */
struct nft_chan {
    nft_chan *next_all;
    uint64_t *name;
    size_t name_len;
    uint64_t cap, sent, recvd;
    nft_thread *tx, *rx;
    int tx_gone, rx_gone;
    msg *head, *tail;
};

struct nft_sys {
    int cores, done, busy, no_room, next_core;
    pthread_mutex_t mu;
    pthread_cond_t cv;
    nft_thread *threads;
    nft_chan *chans;
    uint64_t live_blocks;
    struct { uint32_t cap; int op; } assign[256];
    int n_assign;
    nf_host_fn host;
    nf_host_io_fn host_io;
    nft_split_fn split;
};

static nf_state *st_of(nft_thread *t) { return (nf_state *)(void *)(t->block + CTRL); }
static uint64_t *regs_of(nft_thread *t) { return (uint64_t *)(void *)(t->block + REGS); }

uint8_t *nft_mem(nft_thread *t) { return t->mem; }
uint64_t *nft_regs(nft_thread *t) { return regs_of(t); }
nf_state *nft_state(nft_thread *t) { return st_of(t); }
uint64_t nft_live_blocks(nft_sys *sys) { return sys->live_blocks; }

static nft_thread *owner(uint8_t *sb) {
    nft_thread *t;
    memcpy(&t, sb - SCRATCH, sizeof t);
    return t;
}

static void ffi_host(uint8_t *c, long clen, uint8_t *a, long alen) {
    (void)clen; (void)alen;
    nft_thread *t = owner(c);
    uint64_t r = 0;
    if (t->sys->host != NULL) r = t->sys->host(t->ctx, (uint32_t)get_le(c), get_le(c + 8), get_le(c + 16));
    put_le(a, r);
}

static void ffi_hostio(uint8_t *c, long clen, uint8_t *a, long alen) {
    nft_thread *t = owner(c);
    uint64_t r = 0, len = 0;
    if (t->sys->host_io != NULL)
        r = t->sys->host_io(t->ctx, (uint32_t)get_le(c), get_le(c + 8), c + 24, (uint64_t)clen - 24, a + 16, (uint64_t)alen - 16,
                            &len);
    put_le(a, r);
    put_le(a + 8, len);
}

static int op_of(nft_sys *sys, uint32_t cap) {
    for (int i = 0; i < sys->n_assign; i++) if (sys->assign[i].cap == cap) return sys->assign[i].op;
    return NFT_OP_NONE;
}

void nft_assign(nft_sys *sys, uint32_t cap, int op) {
    for (int i = 0; i < sys->n_assign; i++)
        if (sys->assign[i].cap == cap) { sys->assign[i].op = op; return; }
    if (sys->n_assign < 256) { sys->assign[sys->n_assign].cap = cap; sys->assign[sys->n_assign].op = op; sys->n_assign++; }
}

void nft_set_host(nft_sys *sys, nf_host_fn host, nf_host_io_fn host_io, nft_split_fn split) {
    sys->host = host;
    sys->host_io = host_io;
    sys->split = split;
}

nft_sys *nft_new(int cores, uint64_t heap_bytes) {
    if (current != NULL || cores < 1 || cores > NFT_MAX_CORES) return NULL;
    bind_all();
    for (int c = 0; c < cores; c++) if (copy_init(c, heap_bytes) != 0) return NULL;
    nft_sys *sys = calloc(1, sizeof *sys);
    if (sys == NULL) return NULL;
    sys->cores = cores;
    pthread_mutex_init(&sys->mu, NULL);
    pthread_cond_init(&sys->cv, NULL);
    for (int op = NFT_CHAN; op < NFT_NUM_OPS; op++) nft_assign(sys, NFT_CAP_BASE + (uint32_t)op, op);
    current = sys;
    return sys;
}

static int granted(const prog *p, uint32_t cap) {
    for (uint64_t i = 0; i < p->caps_len; i++) if (p->caps[i] == cap) return 1;
    return 0;
}

/* Which instructions are thread operations: host (64) or hostio (65) with the other register bytes 0, as decode asks, and a
   capability that is granted and assigned. Like thread_op, for either form. */
static void find_ops(nft_sys *sys, prog *p) {
    for (uint64_t i = 0; i < p->code_len; i++) {
        const uint8_t *b = p->code + 8 * i;
        uint32_t cap = (uint32_t)b[4] | (uint32_t)b[5] << 8 | (uint32_t)b[6] << 16 | (uint32_t)b[7] << 24;
        p->is_op[i] = 0;
        if ((b[0] == 64 || b[0] == 65) && b[1] == 0 && b[2] == 0 && b[3] == 0 && granted(p, cap))
            p->is_op[i] = (uint8_t)op_of(sys, cap);
    }
}

/* A thread's instance in VM copy core, with the program's code, the thread operations patched out. */
static nft_thread *new_thread(nft_sys *sys, prog *p, int core) {
    vmcopy *v = &copies[core];
    uint64_t sb = SCRATCH, ob = sb + words(24 + p->io_cap), tb = ob + words(16 + p->io_cap), cd = tb + p->caps_len * 8,
             mm = cd + p->code_len * 8, pt = mm + words(p->mem_size), vr = pt + p->code_len * 16, end = vr + 256;
    nft_thread *t = calloc(1, sizeof *t);
    if (t == NULL) return NULL;
    uint8_t *b = take(v, end);
    if (b == NULL) { free(t); return NULL; }
    memset(b, 0, (size_t)end);
    memcpy(b, &t, sizeof t);
    uint8_t *k = b + CTRL;
    put64(k + 32, (uint64_t)(uintptr_t)(b + REGS));
    put64(k + 40, (uint64_t)(uintptr_t)(b + mm));
    put64(k + 48, p->mem_size);
    put64(k + 56, (uint64_t)(uintptr_t)(b + cd));
    put64(k + 64, p->code_len);
    put64(k + 72, p->modules & NF_MODULES_BUILT);
    put64(k + 80, (uint64_t)(uintptr_t)(b + tb));
    put64(k + 88, p->caps_len);
    put64(k + 96, p->io_cap);
    put64(k + 104, (uint64_t)(uintptr_t)(b + sb));
    put64(k + 112, (uint64_t)(uintptr_t)(b + ob));
    put64(k + 120, (uint64_t)(uintptr_t)(b + vr));
    for (uint64_t i = 0; i < p->caps_len; i++) put64(b + tb + 8 * i, p->caps[i]);
    memcpy(b + cd, p->code, (size_t)(8 * p->code_len));
    for (uint64_t i = 0; i < p->code_len; i++) if (p->is_op[i]) b[cd + 8 * i] = 0;
    t->sys = sys;
    t->core = core;
    t->block = b;
    t->block_size = end;
    t->k = (uint64_t)(uintptr_t)k;
    t->code = b + cd;
    t->mem = b + mm;
    t->tbl = b + pt;
    t->pg = p;
    p->refs++;
    t->next_all = sys->threads;
    sys->threads = t;
    return t;
}

nft_thread *nft_root(nft_sys *sys, const uint8_t *code, uint64_t code_len, uint64_t mem_size, const uint32_t *caps,
                     uint64_t caps_len, uint64_t io_cap, uint64_t modules, uint64_t fuel, void *ctx) {
    if (code_len >= (1ULL << 40) || mem_size >= (1ULL << 46) || caps_len >= (1ULL << 40) || io_cap >= (1ULL << 32)) return NULL;
    prog *p = calloc(1, sizeof *p);
    if (p == NULL) return NULL;
    p->code = malloc((size_t)(8 * code_len + 1));
    p->is_op = malloc((size_t)(code_len + 1));
    p->caps = malloc((size_t)(4 * caps_len + 4));
    if (p->code == NULL || p->is_op == NULL || p->caps == NULL) return NULL;
    memcpy(p->code, code, (size_t)(8 * code_len));
    memcpy(p->caps, caps, (size_t)(4 * caps_len));
    p->code_len = code_len;
    p->mem_size = mem_size;
    p->caps_len = caps_len;
    p->io_cap = io_cap;
    p->modules = modules;
    find_ops(sys, p);
    nft_thread *t = new_thread(sys, p, 0);
    if (t == NULL) return NULL;
    st_of(t)->fuel = fuel;
    t->ctx = ctx;
    return t;
}

/* ---- Reading the system: the model's tx_held, rx_held, enabled ---- */

static int valid(nft_thread *t, uint64_t h) { return h < t->cnt && t->hs[h].kind != H_NONE; }

static int full(nft_chan *c) {
    uint64_t room = c->cap == 0 ? 1 : c->cap;
    return !(c->sent - c->recvd < room);
}

/* send_blocked: a held send end, a receiving end not gone, and no room. */
static int send_blocked(nft_thread *t, uint64_t h) {
    if (!valid(t, h) || t->hs[h].kind != H_TX) return 0;
    nft_chan *c = t->hs[h].chan;
    return c->tx == t && !c->rx_gone && full(c);
}

static int has_handles(nft_thread *t) {
    for (uint64_t h = 0; h < t->cnt; h++) if (t->hs[h].kind != H_NONE) return 1;
    return 0;
}

/* The operation the next instruction is, if it will run (thread_op). */
static int next_op(nft_thread *t) {
    nf_state *s = st_of(t);
    if (s->status != NF_RUNNING || s->fuel < 1 || s->pc >= t->pg->code_len) return 0;
    return t->pg->is_op[s->pc];
}

static int blocked(nft_thread *t) {
    uint64_t *r = regs_of(t);
    switch (next_op(t)) {
    case NFT_SEND: case NFT_MOVE: return send_blocked(t, r[5]);
    case NFT_SEND_SHR: return send_blocked(t, r[1]);
    case NFT_RECV:
        if (!valid(t, r[5]) || t->hs[r[5]].kind != H_RX) return 0;
        return t->hs[r[5]].chan->rx == t && !(t->hs[r[5]].chan->recvd < t->hs[r[5]].chan->sent);
    case NFT_JOIN:
        if (r[1] >= t->cnt || r[1] >= t->kcap || t->kids[r[1]] == NULL) return 0;
        /* A child another core is running may show a passing trap status at a thread operation: it is still running. */
        return t->kids[r[1]]->running || st_of(t->kids[r[1]])->status == NF_RUNNING || has_handles(t->kids[r[1]]);
    default: return 0;
    }
}

static int wait_ok(nft_thread *t) {
    nft_chan *c = t->wait;
    return c == NULL || c->tx != t || c->sent <= c->recvd || c->rx_gone;
}

static int enabled(nft_thread *t) {
    if (st_of(t)->status != NF_RUNNING) return has_handles(t);
    return wait_ok(t) && !blocked(t);
}

/* ---- Thread operations ---- */

static void go_next(nft_thread *t) {
    nf_state *s = st_of(t);
    if (s->pc + 1 < t->pg->code_len) s->pc = s->pc + 1;
    else s->status = NF_TRAP_BAD_PC;
}

static void ret(nft_thread *t, uint64_t v) { regs_of(t)[0] = v; go_next(t); }
static void ret2(nft_thread *t, uint64_t v, uint64_t u) { regs_of(t)[0] = v; regs_of(t)[1] = u; go_next(t); }

static int in_bounds(nft_thread *t, uint64_t a, uint64_t n) { return a <= t->pg->mem_size && n <= t->pg->mem_size - a; }

/* in_trap and out_trap: the status to trap with, or 0. */
static uint64_t range_trap(nft_thread *t, uint64_t a, uint64_t n) {
    if (!in_bounds(t, a, n)) return NF_TRAP_MEM_FAULT;
    if (t->pg->io_cap < n) return NF_TRAP_IO_TOO_LARGE;
    return 0;
}

static int add_handle(nft_thread *t, obj o) {
    if (t->cnt >= t->hcap) {
        uint64_t n = t->hcap ? 2 * t->hcap : 8;
        obj *h = realloc(t->hs, (size_t)(n * sizeof *h));
        if (h == NULL) abort();
        memset(h + t->hcap, 0, (size_t)((n - t->hcap) * sizeof *h));
        t->hs = h;
        t->hcap = n;
    }
    t->hs[t->cnt] = o;
    return 0;
}

static uint64_t *name_of(nft_thread *t, uint64_t n, size_t *len) {
    uint64_t *nm = malloc((t->name_len + 1) * sizeof *nm);
    if (nm == NULL) abort();
    memcpy(nm, t->name, t->name_len * sizeof *nm);
    nm[t->name_len] = n;
    *len = t->name_len + 1;
    return nm;
}

static void unref(nft_sys *sys, block *b) {
    if (--b->refs == 0) { free(b); sys->live_blocks--; }
}

static void free_msg(nft_sys *sys, msg *m) {
    if (m->blk != NULL) unref(sys, m->blk);
    free(m);
}

static void maybe_free_chan(nft_sys *sys, nft_chan *c) {
    if (!c->tx_gone || !c->rx_gone) return;
    for (nft_chan **p = &sys->chans; *p != NULL; p = &(*p)->next_all)
        if (*p == c) { *p = c->next_all; break; }
    free(c->name);
    free(c);
}

/* The receiving end goes, and the messages waiting at it with it. */
static void rx_gone(nft_sys *sys, nft_chan *c) {
    c->rx = NULL;
    c->rx_gone = 1;
    while (c->head != NULL) { msg *m = c->head; c->head = m->next; free_msg(sys, m); }
    c->tail = NULL;
    maybe_free_chan(sys, c);
}

static void tx_gone(nft_sys *sys, nft_chan *c) {
    c->tx = NULL;
    c->tx_gone = 1;
    maybe_free_chan(sys, c);
}

/* sent_side and send_eff: the message is appended; one to a receiving end that is gone is never taken. */
static void deliver(nft_thread *t, nft_chan *c, msg *m) {
    c->sent++;
    m->next = NULL;
    if (c->rx_gone) free_msg(t->sys, m);
    else {
        if (c->tail) c->tail->next = m; else c->head = m;
        c->tail = m;
    }
    if (c->cap == 0) t->wait = c;
}

static void op_chan(nft_thread *t) {
    nft_sys *sys = t->sys;
    nft_chan *c = calloc(1, sizeof *c);
    if (c == NULL) abort();
    c->name = name_of(t, t->cnt, &c->name_len);
    c->cap = regs_of(t)[1];
    c->tx = c->rx = t;
    c->next_all = sys->chans;
    sys->chans = c;
    add_handle(t, (obj){H_TX, c, NULL});
    t->cnt++;
    add_handle(t, (obj){H_RX, c, NULL});
    t->cnt++;
    ret(t, t->cnt - 2);
}

static void op_send(nft_thread *t, int mv) {
    uint64_t *r = regs_of(t), e = range_trap(t, r[1], r[2]);
    if (e) { st_of(t)->status = e; return; }
    if (!valid(t, r[5]) || t->hs[r[5]].kind != H_TX || t->hs[r[5]].chan->tx != t) { ret(t, NFT_ERR); return; }
    nft_chan *c = t->hs[r[5]].chan;
    msg *m = malloc(sizeof *m + r[2]);
    if (m == NULL) abort();
    m->blk = NULL;
    m->len = r[2];
    memcpy(m->bytes, t->mem + r[1], (size_t)r[2]);
    /* The hand-over: the sender's copy becomes the bytes of the Undefined word, 0x8000000000000000, little-endian (poison). */
    if (mv) for (uint64_t j = 0; j < r[2]; j++) t->mem[r[1] + j] = (j % 8 == 7) ? 0x80 : 0;
    r[0] = 0;
    go_next(t);
    deliver(t, c, m);
}

static void op_send_shr(nft_thread *t) {
    uint64_t *r = regs_of(t);
    if (!valid(t, r[1]) || t->hs[r[1]].kind != H_TX || !valid(t, r[2]) || t->hs[r[2]].kind != H_SHR) { ret(t, NFT_ERR); return; }
    nft_chan *c = t->hs[r[1]].chan;
    if (c->tx != t) { ret(t, NFT_ERR); return; }
    msg *m = malloc(sizeof *m);
    if (m == NULL) abort();
    m->blk = t->hs[r[2]].blk;
    m->len = 0;
    t->hs[r[2]] = (obj){H_NONE, NULL, NULL};
    ret(t, 0);
    deliver(t, c, m);
}

static void op_recv(nft_thread *t) {
    uint64_t *r = regs_of(t), e = range_trap(t, r[3], r[4]);
    if (e) { st_of(t)->status = e; return; }
    if (!valid(t, r[5]) || t->hs[r[5]].kind != H_RX || t->hs[r[5]].chan->rx != t) { ret(t, NFT_ERR); return; }
    nft_chan *c = t->hs[r[5]].chan;
    msg *m = c->head;
    if (m->blk == NULL) {
        if (r[4] < m->len) { ret2(t, 2, m->len); return; }
        memcpy(t->mem + r[3], m->bytes, (size_t)m->len);
        ret2(t, 0, m->len);
    } else {
        add_handle(t, (obj){H_SHR, NULL, m->blk});
        m->blk = NULL;  /* the reference moves to the handle */
        t->cnt++;
        ret2(t, 1, t->cnt - 1);
    }
    c->head = m->next;
    if (c->head == NULL) c->tail = NULL;
    c->recvd++;
    free(m);
}

static int can_move(nft_thread *t, const uint64_t *hl, uint64_t n) {
    for (uint64_t i = 0; i < n; i++) {
        for (uint64_t j = 0; j < i; j++) if (hl[i] == hl[j]) return 0;
        if (!valid(t, hl[i])) return 0;
        obj o = t->hs[hl[i]];
        if (o.kind == H_TX && o.chan->tx != t) return 0;
        if (o.kind == H_RX && o.chan->rx != t) return 0;
    }
    return 1;
}

static void op_spawn(nft_thread *t) {
    nft_sys *sys = t->sys;
    uint64_t *r = regs_of(t), e = range_trap(t, r[1], r[2]);
    nf_state *s = st_of(t);
    if (e) { s->status = e; return; }
    uint64_t n = r[2];
    if (n % 8 != 0 || n < 8) { ret(t, NFT_ERR); return; }
    uint64_t f = get_le(t->mem + r[1]), nh = n / 8 - 1, entry = r[5];
    uint64_t *hl = malloc((size_t)(nh * 8 + 8));
    if (hl == NULL) abort();
    for (uint64_t i = 0; i < nh; i++) hl[i] = get_le(t->mem + r[1] + 8 * (i + 1));
    if (!can_move(t, hl, nh) || s->fuel < f || t->pg->code_len <= entry) { free(hl); ret(t, NFT_ERR); return; }
    int core = sys->next_core;
    sys->next_core = (sys->next_core + 1) % sys->cores;
    nft_thread *ch = new_thread(sys, t->pg, core);
    if (ch == NULL) { free(hl); sys->no_room = 1; s->fuel += 1; s->status = NF_RUNNING; return; }
    ch->name = name_of(t, t->cnt, &ch->name_len);
    ch->ctx = sys->split ? sys->split(t->ctx) : t->ctx;
    nf_state *cs = st_of(ch);
    cs->pc = entry;
    cs->fuel = f;
    cs->status = NF_RUNNING;
    for (uint64_t i = 0; i < nh; i++) {
        obj o = t->hs[hl[i]];
        if (o.kind == H_TX) o.chan->tx = ch;
        if (o.kind == H_RX) o.chan->rx = ch;
        add_handle(ch, o);
        ch->cnt++;
        t->hs[hl[i]] = (obj){H_NONE, NULL, NULL};
    }
    free(hl);
    if (t->cnt >= t->kcap) {
        uint64_t k = t->cnt + 8;
        nft_thread **kids = realloc(t->kids, (size_t)(k * sizeof *kids));
        if (kids == NULL) abort();
        memset(kids + t->kcap, 0, (size_t)((k - t->kcap) * sizeof *kids));
        t->kids = kids;
        t->kcap = k;
    }
    t->kids[t->cnt] = ch;
    s->fuel -= f;
    add_handle(t, (obj){H_NONE, NULL, NULL});  /* a name, not a handle */
    ret(t, t->cnt);
    t->cnt++;
}

static void free_thread(nft_thread *t) {
    nft_sys *sys = t->sys;
    for (nft_thread **p = &sys->threads; *p != NULL; p = &(*p)->next_all)
        if (*p == t) { *p = t->next_all; break; }
    give_back(&copies[t->core], t->block, t->block_size);
    free(t->hs);
    free(t->kids);
    free(t->name);
    free(t);
}

static void op_join(nft_thread *t) {
    uint64_t *r = regs_of(t), n = r[1];
    if (n >= t->cnt || n >= t->kcap || t->kids[n] == NULL) { ret2(t, NFT_ERR, NFT_ERR); return; }
    nft_thread *k = t->kids[n];
    nf_state *ks = st_of(k);
    uint64_t hv = ks->status == NF_HALTED ? ks->halt_code : 0, sc = ks->status;
    t->kids[n] = NULL;
    free_thread(k);
    ret2(t, hv, sc);
}

static void op_share(nft_thread *t) {
    uint64_t *r = regs_of(t), e = range_trap(t, r[1], r[2]);
    if (e) { st_of(t)->status = e; return; }
    block *b = malloc(sizeof *b + r[2]);
    if (b == NULL) abort();
    b->refs = 1;
    b->len = r[2];
    memcpy(b->bytes, t->mem + r[1], (size_t)r[2]);
    t->sys->live_blocks++;
    add_handle(t, (obj){H_SHR, NULL, b});
    t->cnt++;
    ret(t, t->cnt - 1);
}

static void op_read(nft_thread *t) {
    uint64_t *r = regs_of(t), e = range_trap(t, r[3], r[4]);
    if (e) { st_of(t)->status = e; return; }
    if (!valid(t, r[5]) || t->hs[r[5]].kind != H_SHR) { ret(t, NFT_ERR); return; }
    block *b = t->hs[r[5]].blk;
    uint64_t off = r[1], out = off >= b->len ? 0 : b->len - off;
    if (out > r[4]) out = r[4];
    if (out) memcpy(t->mem + r[3], b->bytes + off, (size_t)out);
    ret2(t, b->len, out);
}

static void op_clone(nft_thread *t) {
    uint64_t *r = regs_of(t);
    if (!valid(t, r[1]) || t->hs[r[1]].kind != H_SHR) { ret(t, NFT_ERR); return; }
    block *b = t->hs[r[1]].blk;
    b->refs++;
    add_handle(t, (obj){H_SHR, NULL, b});
    t->cnt++;
    ret(t, t->cnt - 1);
}

static void let_go(nft_thread *t, obj o) {
    if (o.kind == H_TX && o.chan->tx == t) tx_gone(t->sys, o.chan);
    else if (o.kind == H_RX && o.chan->rx == t) rx_gone(t->sys, o.chan);
    else if (o.kind == H_SHR) unref(t->sys, o.blk);
}

static void op_drop(nft_thread *t) {
    uint64_t *r = regs_of(t);
    if (!valid(t, r[1])) { ret(t, NFT_ERR); return; }
    obj o = t->hs[r[1]];
    t->hs[r[1]] = (obj){H_NONE, NULL, NULL};
    let_go(t, o);
    ret(t, 0);
}

/* release_eff: a stopped thread lets go of everything it holds. */
static void release(nft_thread *t) {
    for (uint64_t h = 0; h < t->cnt; h++) {
        obj o = t->hs[h];
        t->hs[h] = (obj){H_NONE, NULL, NULL};
        if (o.kind != H_NONE) let_go(t, o);
    }
    t->released = 1;
}

/* The VM stopped t at a thread operation: status Illegal, fuel paid. Returns 1 if it was done, 0 if it must wait (fuel given back). */
static int do_op(nft_thread *t) {
    nf_state *s = st_of(t);
    s->status = NF_RUNNING;
    if (blocked(t)) { s->fuel += 1; return 0; }
    t->wait = NULL;
    switch (t->pg->is_op[s->pc]) {
    case NFT_CHAN: op_chan(t); break;
    case NFT_SEND: op_send(t, 0); break;
    case NFT_MOVE: op_send(t, 1); break;
    case NFT_SEND_SHR: op_send_shr(t); break;
    case NFT_RECV: op_recv(t); break;
    case NFT_SPAWN: op_spawn(t); break;
    case NFT_JOIN: op_join(t); break;
    case NFT_SHARE: op_share(t); break;
    case NFT_READ: op_read(t); break;
    case NFT_CLONE: op_clone(t); break;
    case NFT_DROP: op_drop(t); break;
    default: abort();
    }
    return 1;
}

static int at_op(nft_thread *t) {
    nf_state *s = st_of(t);
    return s->status == NF_TRAP_ILLEGAL && s->pc < t->pg->code_len && t->pg->is_op[s->pc] != 0;
}

/* ---- Running ---- */

static int any_enabled(nft_sys *sys) {
    for (nft_thread *t = sys->threads; t != NULL; t = t->next_all) if (!t->running && enabled(t)) return 1;
    return 0;
}

static int deadlocked(nft_sys *sys) {
    for (nft_thread *t = sys->threads; t != NULL; t = t->next_all) if (st_of(t)->status == NF_RUNNING) return 1;
    return 0;
}

typedef struct { nft_sys *sys; int core; } worker_arg;

static void *worker(void *arg) {
    nft_sys *sys = ((worker_arg *)arg)->sys;
    int core = ((worker_arg *)arg)->core;
    vmcopy *v = &copies[core];
    pthread_mutex_lock(&sys->mu);
    while (!sys->done) {
        nft_thread *t = NULL;
        for (nft_thread *u = sys->threads; u != NULL; u = u->next_all)
            if (u->core == core && !u->running && enabled(u)) { t = u; break; }
        if (t == NULL) {
            if (sys->busy == 0 && !any_enabled(sys)) { sys->done = 1; pthread_cond_broadcast(&sys->cv); break; }
            pthread_cond_wait(&sys->cv, &sys->mu);
            continue;
        }
        t->running = 1;
        sys->busy++;
        for (;;) {
            if (st_of(t)->status != NF_RUNNING) { release(t); break; }
            t->wait = NULL;
            pthread_mutex_unlock(&sys->mu);
            /* vm_prep runs on the thread's own core: another core may be inside this VM copy, which takes one entry at a time. */
            if (!t->prepped) { v->prep(t->k, (uint64_t)(uintptr_t)t->tbl); t->prepped = 1; }
            v->fast(t->k, (uint64_t)(uintptr_t)t->tbl);
            pthread_mutex_lock(&sys->mu);
            if (!at_op(t)) { if (has_handles(t)) release(t); else t->released = 1; break; }
            int done = do_op(t);
            pthread_cond_broadcast(&sys->cv);
            if (sys->no_room) { sys->done = 1; break; }
            if (!done || !enabled(t)) break;
        }
        t->running = 0;
        sys->busy--;
        pthread_cond_broadcast(&sys->cv);
    }
    pthread_mutex_unlock(&sys->mu);
    return NULL;
}

int nft_run(nft_sys *sys) {
    pthread_t th[NFT_MAX_CORES];
    worker_arg args[NFT_MAX_CORES];
    sys->done = 0;
    for (int c = 0; c < sys->cores; c++) {
        args[c].sys = sys;
        args[c].core = c;
        if (pthread_create(&th[c], NULL, worker, &args[c]) != 0) abort();
    }
    for (int c = 0; c < sys->cores; c++) pthread_join(th[c], NULL);
    if (sys->no_room) return NFT_NO_ROOM;
    return deadlocked(sys) ? NFT_DEADLOCK : NFT_OK;
}

static uint64_t next_rand(uint64_t *x) {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    return *x;
}

int nft_run_stepwise(nft_sys *sys, uint64_t seed) {
    uint64_t x = seed | 1;
    nft_thread **en = NULL;
    size_t cap = 0;
    for (;;) {
        size_t n = 0;
        for (nft_thread *t = sys->threads; t != NULL; t = t->next_all)
            if (enabled(t)) {
                if (n == cap) { cap = cap ? 2 * cap : 16; en = realloc(en, cap * sizeof *en); if (en == NULL) abort(); }
                en[n++] = t;
            }
        if (n == 0) break;
        nft_thread *t = en[next_rand(&x) % n];
        if (st_of(t)->status != NF_RUNNING) { release(t); continue; }
        t->wait = NULL;
        copies[t->core].step(t->k);
        if (at_op(t)) {
            if (!do_op(t)) abort();  /* t was enabled, so its operation cannot wait */
            if (sys->no_room) break;
        }
    }
    free(en);
    if (sys->no_room) return NFT_NO_ROOM;
    return deadlocked(sys) ? NFT_DEADLOCK : NFT_OK;
}

/* ---- The ending ---- */

static int name_cmp(const uint64_t *a, size_t al, const uint64_t *b, size_t bl) {
    for (size_t i = 0; i < al && i < bl; i++) if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return al < bl ? -1 : al > bl ? 1 : 0;
}

static int thread_cmp(const void *x, const void *y) {
    const nft_thread *a = *(nft_thread *const *)x, *b = *(nft_thread *const *)y;
    return name_cmp(a->name, a->name_len, b->name, b->name_len);
}

static int chan_cmp(const void *x, const void *y) {
    const nft_chan *a = *(nft_chan *const *)x, *b = *(nft_chan *const *)y;
    return name_cmp(a->name, a->name_len, b->name, b->name_len);
}

static void print_name(FILE *f, const uint64_t *n, size_t len) {
    fprintf(f, "[");
    for (size_t i = 0; i < len; i++) fprintf(f, i ? ".%llu" : "%llu", (unsigned long long)n[i]);
    fprintf(f, "]");
}

static uint64_t fnv(const uint8_t *p, uint64_t n) {
    uint64_t h = 0xcbf29ce484222325ULL;
    for (uint64_t j = 0; j < n; j++) h = (h ^ p[j]) * 1099511628211ULL;
    return h;
}

void nft_print(nft_sys *sys, void *file) {
    FILE *f = file;
    size_t n = 0, m = 0;
    for (nft_thread *t = sys->threads; t != NULL; t = t->next_all) n++;
    for (nft_chan *c = sys->chans; c != NULL; c = c->next_all) m++;
    nft_thread **ts = malloc((n + 1) * sizeof *ts);
    nft_chan **cs = malloc((m + 1) * sizeof *cs);
    if (ts == NULL || cs == NULL) abort();
    n = m = 0;
    for (nft_thread *t = sys->threads; t != NULL; t = t->next_all) ts[n++] = t;
    for (nft_chan *c = sys->chans; c != NULL; c = c->next_all) cs[m++] = c;
    qsort(ts, n, sizeof *ts, thread_cmp);
    qsort(cs, m, sizeof *cs, chan_cmp);
    for (size_t i = 0; i < n; i++) {
        nft_thread *t = ts[i];
        nf_state *s = st_of(t);
        fprintf(f, "T ");
        print_name(f, t->name, t->name_len);
        fprintf(f, " %llu %llu %llu %llu", (unsigned long long)s->status,
                (unsigned long long)(s->status == NF_HALTED ? s->halt_code : 0), (unsigned long long)s->pc,
                (unsigned long long)s->fuel);
        for (int r = 0; r < NF_NUM_REGS; r++) fprintf(f, " %llu", (unsigned long long)regs_of(t)[r]);
        fprintf(f, " %llu %llu h", (unsigned long long)fnv(t->mem, t->pg->mem_size), (unsigned long long)t->cnt);
        for (uint64_t h = 0; h < t->cnt; h++) {
            obj o = t->hs[h];
            if (o.kind == H_NONE) continue;
            fprintf(f, " %llu:", (unsigned long long)h);
            if (o.kind == H_SHR) fprintf(f, "s%llu", (unsigned long long)fnv(o.blk->bytes, o.blk->len));
            else { fprintf(f, o.kind == H_TX ? "t" : "r"); print_name(f, o.chan->name, o.chan->name_len); }
        }
        fprintf(f, "\n");
    }
    for (size_t i = 0; i < m; i++) {
        nft_chan *c = cs[i];
        fprintf(f, "C ");
        print_name(f, c->name, c->name_len);
        fprintf(f, " %llu %llu %llu ", (unsigned long long)c->cap, (unsigned long long)c->sent, (unsigned long long)c->recvd);
        if (c->tx) print_name(f, c->tx->name, c->tx->name_len); else fprintf(f, "gone");
        fprintf(f, " ");
        if (c->rx) print_name(f, c->rx->name, c->rx->name_len); else fprintf(f, "gone");
        fprintf(f, "\n");
    }
    fprintf(f, "B %llu\n", (unsigned long long)sys->live_blocks);
    free(ts);
    free(cs);
}

void nft_free(nft_sys *sys) {
    while (sys->threads != NULL) {
        nft_thread *t = sys->threads;
        for (uint64_t h = 0; h < t->cnt; h++) if (t->hs[h].kind == H_SHR) unref(sys, t->hs[h].blk);
        sys->threads = t->next_all;
        free(t->hs);
        free(t->kids);
        free(t->name);
        free(t);
    }
    while (sys->chans != NULL) {
        nft_chan *c = sys->chans;
        sys->chans = c->next_all;
        while (c->head) { msg *m = c->head; c->head = m->next; free_msg(sys, m); }
        free(c->name);
        free(c);
    }
    pthread_mutex_destroy(&sys->mu);
    pthread_cond_destroy(&sys->cv);
    free(sys);
    current = NULL;
}
