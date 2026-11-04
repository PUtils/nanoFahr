/* The nanoFahr VM. theories/Step.v is the specification of nf_step.

   The specification keeps code, memory, registers and the capability table apart
   by construction. In C they are pointers, so that separation is the caller's
   job, and it is a security requirement. If memory overlaps the capability table,
   a program with no capabilities can grant itself one. If it overlaps nf_state or
   nf_prog, a program can rewrite the VM's own bookkeeping.

   Rules for the caller, all required before the first nf_step:

   1. code, mem, granted, io_buf, the nf_prog and the nf_state must not overlap.
   2. Each pointer must be valid for its stated length. Exact lengths: code_len * 8
      bytes of code, mem_size bytes of mem, granted_len bytes of granted, io_cap bytes
      of io_buf.
   3. Pointers may be NULL only when their length is 0.
   4. host and host_io must not be NULL when granted_len is above 0.
   5. code_len must be at most 2^61, so that pc * 8 cannot overflow.
   6. None of this may change while the program runs. A host function must not
      touch the program's memory or VM state; the specification gives it no access.
   7. The floating point environment must be the default whenever nf_step runs: round
      to nearest, no flush-to-zero, no float traps. Otherwise float results differ from
      the specification and between machines. This cannot break isolation. A build
      with another compiler also needs -ffp-contract=off and no fast-math flags.

   nf_check tests what can be tested. It cannot see whether a length is truthful,
   nor anything a host function does later, so passing it is not sufficient. */
#ifndef NF_VM_H
#define NF_VM_H

#include <stdint.h>

enum {
    NF_RUNNING = 0,
    NF_HALTED = 1,
    NF_TRAP_BAD_PC = 2,
    NF_TRAP_ILLEGAL = 3,
    NF_TRAP_MEM_FAULT = 4,
    NF_TRAP_DIV_ZERO = 5,
    NF_TRAP_BAD_CAP = 6,
    NF_OUT_OF_FUEL = 7,
    NF_TRAP_IO_TOO_LARGE = 8,
    NF_TRAP_HOST_FAULT = 9
};

enum {
    NF_CHECK_OK = 0,
    NF_CHECK_NULL = 1,     /* a NULL pointer with a non-zero length, or no host */
    NF_CHECK_SIZE = 2,     /* code_len too large, or a range wraps the address space */
    NF_CHECK_OVERLAP = 3   /* two of the regions overlap */
};

/* Optional parts of the machine. An opcode whose module is off traps NF_TRAP_ILLEGAL. */
#define NF_MODULE_F64 1ULL
#define NF_MODULE_Q64 2ULL
#define NF_MODULES_BUILT NF_MODULE_F64

#define NF_NUM_REGS 16
#define NF_INSTR_BYTES 8

/* The host sees the capability number and two argument words, and answers with
   one word. It gets no pointer into the instance's registers or memory. */
typedef uint64_t (*nf_host_fn)(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1);

/* The byte form, for hostio. buf is io_buf, not the instance's memory: its first in_len
   bytes are the input, and the host leaves its output at the start of it. The host sets
   *out_len and returns one word. Claiming more than out_limit traps NF_TRAP_HOST_FAULT
   and writes nothing to the instance. It may use all io_cap bytes of buf, and no more. */
typedef uint64_t (*nf_host_io_fn)(void *ctx, uint32_t cap, uint64_t arg, uint8_t *buf,
                                  uint64_t in_len, uint64_t out_limit, uint64_t *out_len);

/* Everything the running program cannot change. The bytes behind mem change, but
   the pointer and size do not, so nf_step takes this as const. */
typedef struct nf_prog {
    const uint8_t *code;
    uint64_t code_len;      /* in instructions */
    uint8_t *mem;
    uint64_t mem_size;      /* in bytes */
    const uint8_t *granted; /* granted[cap] != 0 means the capability is held */
    uint64_t granted_len;
    nf_host_fn host;
    void *host_ctx;
    nf_host_io_fn host_io;
    uint8_t *io_buf;        /* the only memory a byte call shares with the host */
    uint64_t io_cap;        /* the largest input or output of one hostio, in bytes */
    uint64_t modules;       /* NF_MODULE_ bits. An opcode whose module is off traps NF_TRAP_ILLEGAL */
} nf_prog;

typedef struct nf_state {
    uint64_t regs[NF_NUM_REGS];
    uint64_t pc;
    uint64_t fuel;
    uint64_t halt_code;
    uint32_t status;
} nf_state;

/* One instance of a system. Instances share nothing the VM knows about. They can only
   affect each other through host functions, so what those functions do with their
   shared state is the caller's isolation boundary. */
typedef struct nf_instance {
    nf_prog prog;
    nf_state state;
} nf_instance;

/* Advances one step. Does nothing once status is not NF_RUNNING. */
void nf_step(const nf_prog *p, nf_state *s);

/* Advances instance i by one step, leaving every other instance untouched, as sys_step
   in Step.v. Returns 0, or 1 without doing anything if i is not below count. */
int nf_sys_step(nf_instance *insts, uint64_t count, uint64_t i);

/* Runs a whole schedule, as sys_run in Step.v. Returns 0, or 1 at the first entry naming a
   missing instance, leaving the steps before it done. */
int nf_sys_run(nf_instance *insts, uint64_t count, const uint64_t *sched, uint64_t sched_len);

/* Tests the rules above as far as possible. Returns an NF_CHECK_ value.
   Lives apart from nf_step: it compares addresses, which the specification has no
   notion of, so it is a defensive check and not part of what is being proved. */
int nf_check(const nf_prog *p, const nf_state *s);

/* nf_check for every instance, and additionally that no instance's memory or state
   overlaps anything belonging to another. Instances may share code and capability
   tables, which the VM only reads, as long as no memory or state overlaps them. */
int nf_check_system(const nf_instance *insts, uint64_t count);

#endif
