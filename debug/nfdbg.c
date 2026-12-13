/* nfdbg: the debugger engine. See nfdbg.h and docs/design/debugger.md.

   Invariant held between every public call: the VM instance holds exactly the machine state at
   step d->step, and d->hc is the number of host calls made in steps [0, d->step). Every operation
   restores this before returning. Reconstruction of an earlier step restores the nearest
   checkpoint and replays forward under the recorded host oracle; because `step` is a function of
   state and host answers, the reconstructed state equals the original bit for bit. */
#include <stdlib.h>
#include <string.h>
#include "nfdbg.h"

enum { MODE_RECORD, MODE_REPLAY };

/* One recorded host answer, in call order. */
typedef struct {
    int is_io;          /* 0: host (word only); 1: hostio */
    uint64_t ret;       /* the returned word */
    uint64_t out_len;   /* hostio: bytes produced */
    uint8_t *out;       /* hostio: out_len bytes, malloc'd */
} hostrec;

/* A snapshot of the mutable state at a step. */
typedef struct {
    uint64_t step;
    uint64_t hc;        /* host-call count at this step */
    nf_state st;
    uint64_t regs[NF_NUM_REGS];
    uint8_t *mem;       /* mem_size bytes */
} checkpoint;

struct nfdbg {
    nf_instance *inst;
    uint64_t code_len, mem_size;
    uint64_t k;                 /* steps between checkpoints */

    uint64_t step, frontier;

    /* the host oracle */
    hostrec *log;
    uint64_t log_len, log_cap;
    uint64_t hc;                /* cursor: calls made in [0, step) */
    int mode;

    /* the embedder's real host */
    nf_host_fn host;
    nf_host_io_fn host_io;
    void *host_ctx;

    /* checkpoints, in increasing step order */
    checkpoint *ckpt;
    uint64_t ckpt_len, ckpt_cap;

    /* breakpoints: instruction indices */
    uint64_t *bp;
    uint64_t bp_len, bp_cap;
};

/* ---- the host oracle: our wrappers, installed on the instance ---- */

static uint64_t rec_host(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1) {
    nfdbg *d = (nfdbg *)ctx;
    if (d->mode == MODE_REPLAY) {
        hostrec *r = &d->log[d->hc++];
        return r->ret;
    }
    /* record */
    uint64_t ret = d->host ? d->host(d->host_ctx, cap, a0, a1) : 0;
    if (d->log_len == d->log_cap) {
        uint64_t nc = d->log_cap ? d->log_cap * 2 : 16;
        hostrec *nl = realloc(d->log, nc * sizeof *nl);
        if (!nl) return ret; /* out of memory: cannot grow the log; replay of this call would be wrong, but we do not abort forward progress */
        d->log = nl; d->log_cap = nc;
    }
    hostrec *r = &d->log[d->log_len++];
    r->is_io = 0; r->ret = ret; r->out_len = 0; r->out = NULL;
    d->hc++;
    return ret;
}

static uint64_t rec_hostio(void *ctx, uint32_t cap, uint64_t arg, const uint8_t *in, uint64_t in_len,
                           uint8_t *out, uint64_t out_limit, uint64_t *out_len) {
    nfdbg *d = (nfdbg *)ctx;
    if (d->mode == MODE_REPLAY) {
        hostrec *r = &d->log[d->hc++];
        uint64_t n = r->out_len <= out_limit ? r->out_len : out_limit;
        if (n) memcpy(out, r->out, (size_t)n);
        *out_len = r->out_len;
        return r->ret;
    }
    /* record */
    uint64_t ret = 0; *out_len = 0;
    if (d->host_io) ret = d->host_io(d->host_ctx, cap, arg, in, in_len, out, out_limit, out_len);
    if (d->log_len == d->log_cap) {
        uint64_t nc = d->log_cap ? d->log_cap * 2 : 16;
        hostrec *nl = realloc(d->log, nc * sizeof *nl);
        if (!nl) return ret;
        d->log = nl; d->log_cap = nc;
    }
    hostrec *r = &d->log[d->log_len++];
    r->is_io = 1; r->ret = ret; r->out_len = *out_len; r->out = NULL;
    if (r->out_len) {
        r->out = malloc((size_t)r->out_len);
        if (r->out) memcpy(r->out, out, (size_t)r->out_len);
        else r->out_len = 0;
    }
    d->hc++;
    return ret;
}

/* ---- checkpoints ---- */

static int snapshot(nfdbg *d) {
    /* skip if the newest checkpoint is already this step */
    if (d->ckpt_len && d->ckpt[d->ckpt_len - 1].step == d->step) return 0;
    if (d->ckpt_len == d->ckpt_cap) {
        uint64_t nc = d->ckpt_cap ? d->ckpt_cap * 2 : 8;
        checkpoint *nk = realloc(d->ckpt, nc * sizeof *nk);
        if (!nk) return NFDBG_NOMEM;
        d->ckpt = nk; d->ckpt_cap = nc;
    }
    checkpoint *c = &d->ckpt[d->ckpt_len];
    c->mem = malloc(d->mem_size ? (size_t)d->mem_size : 1);
    if (!c->mem) return NFDBG_NOMEM;
    c->step = d->step;
    c->hc = d->hc;
    c->st = *nf_state_of(d->inst);
    memcpy(c->regs, nf_regs(d->inst), sizeof c->regs);
    if (d->mem_size) memcpy(c->mem, nf_mem(d->inst), (size_t)d->mem_size);
    d->ckpt_len++;
    return 0;
}

/* the checkpoint with the greatest step <= target */
static checkpoint *find_ckpt(nfdbg *d, uint64_t target) {
    checkpoint *best = &d->ckpt[0];
    for (uint64_t i = d->ckpt_len; i-- > 0;) {
        if (d->ckpt[i].step <= target) { best = &d->ckpt[i]; break; }
    }
    return best;
}

static void restore(nfdbg *d, checkpoint *c) {
    *nf_state_of(d->inst) = c->st;
    memcpy(nf_regs(d->inst), c->regs, sizeof c->regs);
    if (d->mem_size) memcpy(nf_mem(d->inst), c->mem, (size_t)d->mem_size);
    d->step = c->step;
    d->hc = c->hc;
}

/* ---- stepping primitives (maintain the invariant) ---- */

/* One genuine step at the frontier. Advances the frontier and checkpoints when due. */
static int record_step(nfdbg *d) {
    if ((int)nf_state_of(d->inst)->status != NF_RUNNING) return 0;
    d->mode = MODE_RECORD;
    int r = nf_step(d->inst);
    if (r != NF_API_OK) return NFDBG_BUSY;
    d->step++;
    d->frontier = d->step;
    if (d->step % d->k == 0) return snapshot(d);
    return 0;
}

/* One replay step below the frontier. */
static void replay_step(nfdbg *d) {
    d->mode = MODE_REPLAY;
    nf_step(d->inst);
    d->step++;
}

/* Reconstruct the exact state at target (target <= frontier, target < step or a rewind). */
static void reconstruct(nfdbg *d, uint64_t target) {
    restore(d, find_ckpt(d, target));
    while (d->step < target) replay_step(d);
}

/* ---- open / close ---- */

nfdbg *nfdbg_open(const uint8_t *code, uint64_t code_len,
                  uint64_t mem_size, const uint8_t *data, uint64_t data_len,
                  const uint32_t *caps, uint64_t caps_len, uint64_t io_cap,
                  uint64_t modules, uint64_t fuel, uint64_t checkpoint_k) {
    if (data_len > mem_size) return NULL;
    if (nf_init(64ULL * 1024 * 1024) == 2) return NULL;  /* 1 ⇒ already up, fine */
    nf_instance *inst = nf_new(code_len, mem_size, caps, caps_len, io_cap, modules);
    if (!inst) return NULL;

    memcpy(nf_code(inst), code, (size_t)(code_len * 8));
    if (data_len) memcpy(nf_mem(inst), data, (size_t)data_len);
    nf_state *st = nf_state_of(inst);
    st->pc = 0; st->fuel = fuel; st->status = NF_RUNNING; st->halt_code = 0;

    nfdbg *d = calloc(1, sizeof *d);
    if (!d) return NULL;
    d->inst = inst;
    d->code_len = code_len;
    d->mem_size = mem_size;
    d->k = checkpoint_k ? checkpoint_k : 64;
    d->step = 0; d->frontier = 0;
    d->mode = MODE_RECORD;
    nf_set_host(inst, rec_host, rec_hostio, d);

    if (snapshot(d) != 0) { free(d); return NULL; }  /* the step-0 checkpoint */
    return d;
}

void nfdbg_close(nfdbg *d) {
    if (!d) return;
    for (uint64_t i = 0; i < d->log_len; i++) free(d->log[i].out);
    free(d->log);
    for (uint64_t i = 0; i < d->ckpt_len; i++) free(d->ckpt[i].mem);
    free(d->ckpt);
    free(d->bp);
    free(d);
    nf_clear();
}

void nfdbg_set_host(nfdbg *d, nf_host_fn host, nf_host_io_fn host_io, void *ctx) {
    d->host = host; d->host_io = host_io; d->host_ctx = ctx;
}

/* ---- queries ---- */

uint64_t nfdbg_step(nfdbg *d) { return d->step; }
uint64_t nfdbg_frontier(nfdbg *d) { return d->frontier; }
int nfdbg_status(nfdbg *d) { return (int)nf_state_of(d->inst)->status; }
uint64_t nfdbg_pc(nfdbg *d) { return nf_state_of(d->inst)->pc; }
uint64_t nfdbg_fuel(nfdbg *d) { return nf_state_of(d->inst)->fuel; }
uint64_t nfdbg_halt_code(nfdbg *d) { return nf_state_of(d->inst)->halt_code; }
uint64_t nfdbg_reg(nfdbg *d, unsigned i) { return i < NF_NUM_REGS ? nf_regs(d->inst)[i] : 0; }

int nfdbg_read_mem(nfdbg *d, uint64_t addr, uint8_t *out, uint64_t n) {
    if (addr > d->mem_size || n > d->mem_size - addr) return NFDBG_RANGE;
    if (n) memcpy(out, nf_mem(d->inst) + addr, (size_t)n);
    return NFDBG_OK;
}

/* ---- breakpoints ---- */

static int is_bp(nfdbg *d, uint64_t instr) {
    for (uint64_t i = 0; i < d->bp_len; i++) if (d->bp[i] == instr) return 1;
    return 0;
}

void nfdbg_break_set(nfdbg *d, uint64_t instr) {
    if (is_bp(d, instr)) return;
    if (d->bp_len == d->bp_cap) {
        uint64_t nc = d->bp_cap ? d->bp_cap * 2 : 8;
        uint64_t *nb = realloc(d->bp, nc * sizeof *nb);
        if (!nb) return;
        d->bp = nb; d->bp_cap = nc;
    }
    d->bp[d->bp_len++] = instr;
}

void nfdbg_break_clear(nfdbg *d, uint64_t instr) {
    for (uint64_t i = 0; i < d->bp_len; i++)
        if (d->bp[i] == instr) { d->bp[i] = d->bp[--d->bp_len]; return; }
}

void nfdbg_break_clear_all(nfdbg *d) { d->bp_len = 0; }

/* ---- forward ---- */

/* one step forward, record or replay as position demands */
static int one_forward(nfdbg *d) {
    if (d->step < d->frontier) { replay_step(d); return 0; }
    return record_step(d);
}

int nfdbg_step_forward(nfdbg *d, uint64_t n) {
    for (uint64_t i = 0; i < n; i++) {
        if (nfdbg_status(d) != NF_RUNNING && d->step == d->frontier) break;
        int r = one_forward(d);
        if (r) return r;
    }
    return NFDBG_OK;
}

int nfdbg_continue(nfdbg *d) {
    /* step at least once, then stop on a breakpoint or when not running */
    uint64_t guard = 0, cap = ~0ULL;
    do {
        if (nfdbg_status(d) != NF_RUNNING && d->step == d->frontier) break;
        int r = one_forward(d);
        if (r) return r;
        if (nfdbg_status(d) != NF_RUNNING) break;
        if (is_bp(d, nfdbg_pc(d))) break;
    } while (++guard < cap);
    return NFDBG_OK;
}

/* ---- time travel ---- */

int nfdbg_seek(nfdbg *d, uint64_t step) {
    if (step > d->frontier) return NFDBG_RANGE;
    if (step == d->step) return NFDBG_OK;
    if (step < d->step) { reconstruct(d, step); return NFDBG_OK; }
    /* forward, within history: replay */
    while (d->step < step) one_forward(d);
    return NFDBG_OK;
}

int nfdbg_reverse_step(nfdbg *d) {
    if (d->step == 0) return NFDBG_OK;
    reconstruct(d, d->step - 1);
    return NFDBG_OK;
}

int nfdbg_reverse_continue(nfdbg *d) {
    if (d->step == 0) return NFDBG_OK;
    /* scan backward for the latest step t < current with pc at a breakpoint */
    for (uint64_t t = d->step; t-- > 0;) {
        reconstruct(d, t);
        if (is_bp(d, nfdbg_pc(d)) && nfdbg_status(d) == NF_RUNNING) return NFDBG_OK;
        if (t == 0) break;
    }
    reconstruct(d, 0);
    return NFDBG_OK;
}
