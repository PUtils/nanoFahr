/* nfdbg: the debugger engine. See nfdbg.h and docs/design/debugger.md.

   Invariant held between every public call: the VM instance holds exactly the machine state at
   step d->step, and d->hc is the number of host calls made in steps [0, d->step). Every operation
   restores this before returning. Reconstruction of an earlier step restores the nearest
   checkpoint and replays forward under the recorded host oracle; because `step` is a function of
   state and host answers, the reconstructed state equals the original bit for bit. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "nfdbg.h"

enum { MODE_RECORD, MODE_REPLAY };

/* Checkpoint memory is stored as deltas against a single base image (the memory at step 0): a
   checkpoint keeps only the fixed-size blocks that differ from the base, so a run that touches a
   small working set costs far less than a full copy per checkpoint. Reconstruction copies the base
   and overlays the checkpoint's changed blocks. */
#define NFDBG_BLK 4096

/* One recorded host answer, in call order. */
typedef struct {
    int is_io;          /* 0: host (word only); 1: hostio */
    uint64_t ret;       /* the returned word */
    uint64_t out_len;   /* hostio: bytes produced */
    uint8_t *out;       /* hostio: out_len bytes, malloc'd */
} hostrec;

/* A snapshot of the mutable state at a step. Memory is a delta against d->base: `blk` lists the
   indices of the NFDBG_BLK-byte blocks that differ from the base, and `data` holds their bytes
   (nblk * NFDBG_BLK; the final block of memory is clamped to mem_size on use). */
typedef struct {
    uint64_t step;
    uint64_t hc;        /* host-call count at this step */
    nf_state st;
    uint64_t regs[NF_NUM_REGS];
    uint64_t *blk;      /* nblk block indices, differing from the base */
    uint8_t  *data;     /* nblk * NFDBG_BLK bytes */
    uint64_t nblk;
} checkpoint;

struct nfdbg {
    nf_instance *inst;
    uint64_t code_len, mem_size;
    uint64_t k;                 /* steps between checkpoints */
    uint8_t *base;              /* memory at step 0; checkpoints store deltas against it */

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

    /* optional source-level debug info (.nfdbg) */
    struct dbginfo *info;
};

/* ---- source-level debug info (.nfdbg, debug/nfdbg-format.md) ---- */

typedef struct { uint64_t instr; int file, line, col, end_line, end_col; } linerow;
typedef struct { uint64_t entry, lo, hi; int file, line; char *name; } funrow;
typedef struct { uint64_t lo, hi; int is_mem, reg; int base; uint64_t off, size; char *type, *name; } varrow;
typedef struct { int id; char *path; } filerow;

struct dbginfo {
    uint64_t code_len;
    int frame_ret_reg;   /* the producer's return register, or -1 if none declared */
    filerow *files; uint64_t nfiles, cfiles;
    linerow *lines; uint64_t nlines, clines;
    funrow  *funs;  uint64_t nfuns,  cfuns;
    varrow  *vars;  uint64_t nvars,  cvars;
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
    c->step = d->step;
    c->hc = d->hc;
    c->st = *nf_state_of(d->inst);
    memcpy(c->regs, nf_regs(d->inst), sizeof c->regs);
    c->blk = NULL; c->data = NULL; c->nblk = 0;

    if (d->mem_size) {
        const uint8_t *m = nf_mem(d->inst);
        uint64_t nblocks = (d->mem_size + NFDBG_BLK - 1) / NFDBG_BLK;
        /* Pass 1: count the blocks that differ from the base. */
        uint64_t nb = 0;
        for (uint64_t b = 0; b < nblocks; b++) {
            uint64_t off = b * NFDBG_BLK;
            size_t len = d->mem_size - off < NFDBG_BLK ? (size_t)(d->mem_size - off) : NFDBG_BLK;
            if (memcmp(m + off, d->base + off, len) != 0) nb++;
        }
        if (nb) {
            c->blk = malloc(nb * sizeof *c->blk);
            c->data = malloc(nb * (size_t)NFDBG_BLK);
            if (!c->blk || !c->data) { free(c->blk); free(c->data); return NFDBG_NOMEM; }
            /* Pass 2: store them. */
            for (uint64_t b = 0; b < nblocks; b++) {
                uint64_t off = b * NFDBG_BLK;
                size_t len = d->mem_size - off < NFDBG_BLK ? (size_t)(d->mem_size - off) : NFDBG_BLK;
                if (memcmp(m + off, d->base + off, len) != 0) {
                    c->blk[c->nblk] = b;
                    memcpy(c->data + c->nblk * (size_t)NFDBG_BLK, m + off, len);
                    c->nblk++;
                }
            }
        }
    }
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
    if (d->mem_size) {
        uint8_t *m = nf_mem(d->inst);
        memcpy(m, d->base, (size_t)d->mem_size);
        for (uint64_t i = 0; i < c->nblk; i++) {
            uint64_t off = c->blk[i] * NFDBG_BLK;
            size_t len = d->mem_size - off < NFDBG_BLK ? (size_t)(d->mem_size - off) : NFDBG_BLK;
            memcpy(m + off, c->data + i * (size_t)NFDBG_BLK, len);
        }
    }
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

    /* The base image: memory at step 0, the anchor every checkpoint delta is taken against. */
    d->base = malloc(mem_size ? (size_t)mem_size : 1);
    if (!d->base) { free(d); return NULL; }
    if (mem_size) memcpy(d->base, nf_mem(inst), (size_t)mem_size);

    if (snapshot(d) != 0) { free(d->base); free(d); return NULL; }  /* the step-0 checkpoint */
    return d;
}

void nfdbg_close(nfdbg *d) {
    if (!d) return;
    for (uint64_t i = 0; i < d->log_len; i++) free(d->log[i].out);
    free(d->log);
    for (uint64_t i = 0; i < d->ckpt_len; i++) { free(d->ckpt[i].blk); free(d->ckpt[i].data); }
    free(d->ckpt);
    free(d->base);
    free(d->bp);
    if (d->info) {
        for (uint64_t i = 0; i < d->info->nfiles; i++) free(d->info->files[i].path);
        for (uint64_t i = 0; i < d->info->nfuns; i++) free(d->info->funs[i].name);
        for (uint64_t i = 0; i < d->info->nvars; i++) { free(d->info->vars[i].type); free(d->info->vars[i].name); }
        free(d->info->files); free(d->info->lines); free(d->info->funs); free(d->info->vars);
        free(d->info);
    }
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

/* ---- source level ---- */

/* append a line to a growing array; returns a pointer to the new slot or NULL */
#define GROW(arr, n, c, T) ( (n) == (c) \
    ? ( (c) = (c) ? (c) * 2 : 16, (arr) = realloc((arr), (c) * sizeof(T)) ) : (arr) )

static char *dup_rest(char *s) {  /* duplicate a trimmed rest-of-line token */
    while (*s == ' ' || *s == '\t') s++;
    size_t n = strlen(s);
    while (n && (s[n-1] == '\n' || s[n-1] == '\r' || s[n-1] == ' ' || s[n-1] == '\t')) n--;
    char *o = malloc(n + 1);
    if (o) { memcpy(o, s, n); o[n] = 0; }
    return o;
}

int nfdbg_load_debug(nfdbg *d, const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) return -1;
    struct dbginfo *g = calloc(1, sizeof *g);
    if (!g) { fclose(f); return NFDBG_NOMEM; }
    g->frame_ret_reg = -1;
    char ln[4096];
    int seen_version = 0;
    while (fgets(ln, sizeof ln, f)) {
        char *s = ln;
        while (*s == ' ' || *s == '\t') s++;
        if (*s == '#' || *s == '\n' || *s == '\r' || *s == 0) continue;
        char kw[32];
        int adv = 0;
        if (sscanf(s, "%31s%n", kw, &adv) != 1) continue;
        char *rest = s + adv;
        if (!strcmp(kw, "nfdbg")) { seen_version = 1; }
        else if (!strcmp(kw, "target")) {
            uint64_t v;
            if (sscanf(rest, " code_len %llu", (unsigned long long *)&v) == 1) g->code_len = v;
        }
        else if (!strcmp(kw, "file")) {
            int id, a = 0;
            if (sscanf(rest, " %d%n", &id, &a) == 1) {
                GROW(g->files, g->nfiles, g->cfiles, filerow);
                if (!g->files) break;
                g->files[g->nfiles].id = id;
                g->files[g->nfiles].path = dup_rest(rest + a);
                g->nfiles++;
            }
        }
        else if (!strcmp(kw, "line")) {
            linerow r; memset(&r, 0, sizeof r);
            unsigned long long instr;
            if (sscanf(rest, " %llu %d %d %d %d %d", &instr, &r.file, &r.line, &r.col, &r.end_line, &r.end_col) >= 3) {
                r.instr = instr;
                GROW(g->lines, g->nlines, g->clines, linerow);
                if (!g->lines) break;
                g->lines[g->nlines++] = r;
            }
        }
        else if (!strcmp(kw, "fun")) {
            funrow r; memset(&r, 0, sizeof r);
            unsigned long long e, lo, hi; int a = 0;
            if (sscanf(rest, " %llu %llu %llu %d %d%n", &e, &lo, &hi, &r.file, &r.line, &a) == 5) {
                r.entry = e; r.lo = lo; r.hi = hi; r.name = dup_rest(rest + a);
                GROW(g->funs, g->nfuns, g->cfuns, funrow);
                if (!g->funs) break;
                g->funs[g->nfuns++] = r;
            }
        }
        else if (!strcmp(kw, "var")) {
            varrow r; memset(&r, 0, sizeof r);
            unsigned long long lo, hi; char kind[8]; int a = 0;
            if (sscanf(rest, " %llu %llu %7s%n", &lo, &hi, kind, &a) == 3) {
                r.lo = lo; r.hi = hi;
                char *p = rest + a;
                char type[64], name[256];
                if (!strcmp(kind, "reg")) {
                    int reg, b = 0;
                    if (sscanf(p, " %d %63s%n", &reg, type, &b) == 2) {
                        r.is_mem = 0; r.reg = reg; r.type = dup_rest(type); r.name = dup_rest(p + b);
                        GROW(g->vars, g->nvars, g->cvars, varrow); if (!g->vars) break;
                        g->vars[g->nvars++] = r;
                    }
                } else if (!strcmp(kind, "mem")) {
                    int base, b = 0; unsigned long long off, size;
                    if (sscanf(p, " %d %llu %llu %63s%n", &base, &off, &size, type, &b) == 4) {
                        r.is_mem = 1; r.base = base; r.off = off; r.size = size;
                        r.type = dup_rest(type); r.name = dup_rest(p + b);
                        GROW(g->vars, g->nvars, g->cvars, varrow); if (!g->vars) break;
                        g->vars[g->nvars++] = r;
                    }
                }
                (void)name;
            }
        }
        else if (!strcmp(kw, "frame")) {
            char *p = strstr(rest, "ret_reg=");
            if (p) {
                int r = atoi(p + 8);
                if (r >= 0) g->frame_ret_reg = r;
            }
        }
        /* producer, filehash, and unknown records are ignored */
    }
    fclose(f);
    if (!seen_version) { /* not a .nfdbg */ }
    if (g->code_len && g->code_len != d->code_len) {
        /* stale sidecar for different code */
        for (uint64_t i = 0; i < g->nfiles; i++) free(g->files[i].path);
        for (uint64_t i = 0; i < g->nfuns; i++) free(g->funs[i].name);
        for (uint64_t i = 0; i < g->nvars; i++) { free(g->vars[i].type); free(g->vars[i].name); }
        free(g->files); free(g->lines); free(g->funs); free(g->vars); free(g);
        return NFDBG_RANGE;
    }
    if (d->info) { /* replace */ nfdbg *tmp = d; (void)tmp; }
    d->info = g;
    return NFDBG_OK;
}

int nfdbg_has_debug(nfdbg *d) { return d->info != NULL; }

int nfdbg_frame_ret_reg(nfdbg *d) { return d->info ? d->info->frame_ret_reg : -1; }

/* the line row governing a pc: the last row with instr <= pc */
static const linerow *line_for(nfdbg *d, uint64_t pc) {
    if (!d->info) return NULL;
    const linerow *best = NULL;
    for (uint64_t i = 0; i < d->info->nlines; i++) {
        if (d->info->lines[i].instr <= pc) best = &d->info->lines[i];
        else break;  /* rows are ascending by instr */
    }
    return best;
}

int nfdbg_src(nfdbg *d, nfdbg_span *out) {
    const linerow *r = line_for(d, nfdbg_pc(d));
    if (!r) return 0;
    out->file = r->file; out->line = r->line; out->col = r->col;
    out->end_line = r->end_line; out->end_col = r->end_col;
    return 1;
}

const char *nfdbg_file_path(nfdbg *d, int file) {
    if (!d->info) return NULL;
    for (uint64_t i = 0; i < d->info->nfiles; i++) if (d->info->files[i].id == file) return d->info->files[i].path;
    return NULL;
}

const char *nfdbg_func_name(nfdbg *d) {
    if (!d->info) return NULL;
    uint64_t pc = nfdbg_pc(d);
    const funrow *best = NULL;
    for (uint64_t i = 0; i < d->info->nfuns; i++) {
        funrow *fr = &d->info->funs[i];
        if (pc >= fr->lo && pc < fr->hi) {
            /* innermost: the one with the smallest range containing pc */
            if (!best || (fr->hi - fr->lo) < (best->hi - best->lo)) best = fr;
        }
    }
    return best ? best->name : NULL;
}

/* the (file,line) of the current pc, or (-1,-1) if none */
static void cur_fl(nfdbg *d, int *file, int *line) {
    const linerow *r = line_for(d, nfdbg_pc(d));
    if (r) { *file = r->file; *line = r->line; } else { *file = -1; *line = -1; }
}

int nfdbg_step_line(nfdbg *d) {
    int f0, l0; cur_fl(d, &f0, &l0);
    uint64_t guard = 0;
    while (nfdbg_status(d) == NF_RUNNING || d->step < d->frontier) {
        int r = nfdbg_step_forward(d, 1);
        if (r) return r;
        int f, l; cur_fl(d, &f, &l);
        if (f != f0 || l != l0) break;
        if (nfdbg_status(d) != NF_RUNNING && d->step == d->frontier) break;
        if (++guard > 1000000) break;
    }
    return NFDBG_OK;
}

int nfdbg_reverse_step_line(nfdbg *d) {
    int f0, l0; cur_fl(d, &f0, &l0);
    while (d->step > 0) {
        nfdbg_reverse_step(d);
        int f, l; cur_fl(d, &f, &l);
        if (f != f0 || l != l0) break;
    }
    return NFDBG_OK;
}

/* read `size` little-endian bytes (<= 8) of memory at addr into a word */
static uint64_t read_word(nfdbg *d, uint64_t addr, uint64_t size) {
    uint8_t buf[8] = {0};
    if (size > 8) size = 8;
    if (nfdbg_read_mem(d, addr, buf, size) != NFDBG_OK) return 0;
    uint64_t v = 0;
    for (uint64_t i = 0; i < size; i++) v |= (uint64_t)buf[i] << (8 * i);
    return v;
}

static const varrow *var_in_scope(nfdbg *d, uint64_t pc, int which) {
    int seen = 0;
    for (uint64_t i = 0; i < d->info->nvars; i++) {
        varrow *v = &d->info->vars[i];
        if (pc >= v->lo && pc < v->hi) {
            if (seen == which) return v;
            seen++;
        }
    }
    return NULL;
}

int nfdbg_local_count(nfdbg *d) {
    if (!d->info) return 0;
    uint64_t pc = nfdbg_pc(d);
    int n = 0;
    for (uint64_t i = 0; i < d->info->nvars; i++)
        if (pc >= d->info->vars[i].lo && pc < d->info->vars[i].hi) n++;
    return n;
}

int nfdbg_local_at(nfdbg *d, int i, nfdbg_local *out) {
    if (!d->info) return 0;
    const varrow *v = var_in_scope(d, nfdbg_pc(d), i);
    if (!v) return 0;
    out->name = v->name; out->type = v->type;
    if (v->is_mem) {
        uint64_t base = v->base < 0 ? 0 : nfdbg_reg(d, (unsigned)v->base);
        out->value = read_word(d, base + v->off, v->size);
        out->in_reg = 0; out->reg = -1;
    } else {
        out->value = nfdbg_reg(d, (unsigned)v->reg);
        out->in_reg = 1; out->reg = v->reg;
    }
    return 1;
}
