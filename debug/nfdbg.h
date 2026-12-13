/* nfdbg: the Fahr-family debugger engine.

   It drives the proven VM (hol/vm/vm.pnk, through the C API in hol/vm/rt/nf_vm.h) one step at a
   time, and reconstructs any earlier state by replaying from a checkpoint under a recorded host
   oracle. There is no second execution engine: everything shown is read back from the instance
   the proven step advances. See docs/design/debugger.md.

   This is the bytecode level: steps, breakpoints and inspection are in instruction indices,
   registers and memory bytes. Source-level debugging is a projection built on top from a .nfdbg
   file; it is not in this layer.

   Not thread safe, and the VM is one per process (nf_init), so one nfdbg session at a time. */
#ifndef NFDBG_H
#define NFDBG_H

#include <stdint.h>
#include "nf_vm.h"

typedef struct nfdbg nfdbg;

enum {
    NFDBG_OK = 0,
    NFDBG_NOMEM = 1,       /* out of memory, or the VM has no room for the instance */
    NFDBG_RANGE = 2,       /* a step/seek target is past the frontier, or a read is out of range */
    NFDBG_BUSY = 3         /* the underlying API refused (see nf_vm.h NF_API_*) */
};

/* Open a session from a program held in memory. The code is code_len instructions (code_len * 8
   bytes), copied in. data_len bytes of data are copied to the start of the instance's memory,
   which is mem_size bytes in all. caps/caps_len/io_cap/modules are as nf_new. Fuel starts at
   `fuel` (use a large value for interactive debugging; it is part of the reconstructed state, so
   any fixed value reconstructs faithfully). checkpoint_k is the steps between checkpoints (0 picks
   a default). Returns NULL on failure. Call nfdbg_close to free. */
nfdbg *nfdbg_open(const uint8_t *code, uint64_t code_len,
                  uint64_t mem_size, const uint8_t *data, uint64_t data_len,
                  const uint32_t *caps, uint64_t caps_len, uint64_t io_cap,
                  uint64_t modules, uint64_t fuel, uint64_t checkpoint_k);

void nfdbg_close(nfdbg *d);

/* The embedder's real host functions. They run only at the frontier (genuine forward progress);
   in the past, the engine replays their recorded answers and these are not called. Optional. */
void nfdbg_set_host(nfdbg *d, nf_host_fn host, nf_host_io_fn host_io, void *ctx);

/* Where we are, and how far the run has reached. A "step" numbers the machine states: step 0 is
   the start, step n is after n applications of step. The frontier is the furthest step reached. */
uint64_t nfdbg_step(nfdbg *d);      /* the current step number */
uint64_t nfdbg_frontier(nfdbg *d);  /* the furthest step reached so far */

/* The current state, read from the instance. */
int      nfdbg_status(nfdbg *d);    /* an NF_ status from nf_vm.h */
uint64_t nfdbg_pc(nfdbg *d);
uint64_t nfdbg_fuel(nfdbg *d);
uint64_t nfdbg_halt_code(nfdbg *d);
uint64_t nfdbg_reg(nfdbg *d, unsigned i);                 /* register i < NF_NUM_REGS */
/* Copy n bytes of the instance's memory from addr into out. NFDBG_RANGE if out of range. */
int      nfdbg_read_mem(nfdbg *d, uint64_t addr, uint8_t *out, uint64_t n);

/* Breakpoints on instruction indices. continue and reverse-continue stop where the pc equals one. */
void nfdbg_break_set(nfdbg *d, uint64_t instr);
void nfdbg_break_clear(nfdbg *d, uint64_t instr);
void nfdbg_break_clear_all(nfdbg *d);

/* Forward. Stepping or seeking at or below the frontier is exact replay (no genuine host call
   fires again); beyond it is genuine execution that advances the frontier. All stop early if the
   status leaves NF_RUNNING. */
int nfdbg_step_forward(nfdbg *d, uint64_t n);  /* step n instructions */
int nfdbg_continue(nfdbg *d);                  /* until a breakpoint or not-running */

/* Time travel. */
int nfdbg_seek(nfdbg *d, uint64_t step);       /* reconstruct the exact state at `step` (<= frontier) */
int nfdbg_reverse_step(nfdbg *d);              /* seek(current - 1); no-op at step 0 */
int nfdbg_reverse_continue(nfdbg *d);          /* to the latest breakpoint strictly before now, else step 0 */

#endif
