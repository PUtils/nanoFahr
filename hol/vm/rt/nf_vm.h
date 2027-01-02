/* nanoFahr's VM, for programs that embed it.

   The VM is hol/vm/vm.pnk, proved in HOL4 to implement the machine of hol/machineScript.sml (vm_step_correct, vm_run_correct), and
   hol/vm/sys.pnk for several instances (vm_sys_run_correct, vm_sys_non_interference). CakeML compiles them, with hol/vm/api.pnk's
   entry points, to the object file this header goes with. TRUST.md says what is proved about calling them from C and what is not.

   The VM can only reach its own memory, so everything it works on lives there: nf_init sets that memory up, and nf_new lays an instance
   out in it, its control block, registers, code, memory and capability table apart from every other instance's. The caller gets
   pointers to fill in, and never passes the VM a pointer of its own. That replaces the old rules about overlap, which the caller had
   to keep.

   Rules for the caller:

   1. Call nf_init once, before anything else. There is one VM per process, and it is not thread safe.
   2. Write only through the pointers nf_code, nf_mem, nf_regs and nf_state give, and within their lengths: code_len * 8 bytes of
      code, mem_size bytes of memory, NF_NUM_REGS registers and one nf_state.
   3. A host function must not call this API. One that does gets NF_API_BUSY. It must not keep or write through the pointers to its
      input and output, beyond out_limit bytes of the output, once it has returned.

   No float environment matters: the VM's floats are integer code, proved against IEEE 754 in HOL4. */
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
    NF_API_OK = 0,
    NF_API_BUSY = 1,      /* called from a host function, or before nf_init */
    NF_API_NO_INSTANCE = 2, /* nf_sys_run: a schedule entry names no instance; the steps before it are done */
    NF_API_NO_ROOM = 3      /* nf_sys_run: the VM's memory has no room for a copy of the schedule; nothing is done */
};

/* Optional parts of the machine. An opcode whose module is off traps NF_TRAP_ILLEGAL. */
#define NF_MODULE_F64 1ULL
#define NF_MODULE_V128 4ULL
#define NF_MODULES_BUILT (NF_MODULE_F64 | NF_MODULE_V128)

#define NF_NUM_REGS 16
#define NF_INSTR_BYTES 8

/* The host sees the capability number and two argument words, and answers with one word. */
typedef uint64_t (*nf_host_fn)(void *ctx, uint32_t cap, uint64_t a0, uint64_t a1);

/* The byte form, for hostio: in_len bytes of input, and room for out_limit bytes of output. The host sets *out_len and returns one
   word. Claiming more than out_limit traps NF_TRAP_HOST_FAULT and writes nothing to the instance. */
typedef uint64_t (*nf_host_io_fn)(void *ctx, uint32_t cap, uint64_t arg, const uint8_t *in, uint64_t in_len, uint8_t *out,
                                  uint64_t out_limit, uint64_t *out_len);

/* What an instance's control block starts with, as vm.pnk lays it out. The caller may set all four between steps. */
typedef struct nf_state {
    uint64_t pc;
    uint64_t fuel;
    uint64_t status;
    uint64_t halt_code;
} nf_state;

typedef struct nf_instance nf_instance;

/* Sets up the VM's memory: heap_bytes for instances, rounded up to whole MiB. Returns 0, 1 if called before, or 2 if the memory
   cannot be allocated. */
int nf_init(uint64_t heap_bytes);

/* A new instance, with code_len instructions and mem_size bytes of memory, all zero, the caps_len capabilities in caps granted, and
   at most io_cap bytes each way in a hostio. Its state is pc 0, no fuel, running, and its registers are zero. NULL if the VM's memory
   has no room, or before nf_init. Instances are freed only all at once, by nf_clear. */
nf_instance *nf_new(uint64_t code_len, uint64_t mem_size, const uint32_t *caps, uint64_t caps_len, uint64_t io_cap,
                    uint64_t modules);

/* Frees every instance, so their memory can hold new ones. Every nf_instance pointer, and every pointer into an instance, is then
   invalid. Does nothing when called from a host function. */
void nf_clear(void);

uint8_t *nf_code(nf_instance *inst);
uint8_t *nf_mem(nf_instance *inst);
uint64_t *nf_regs(nf_instance *inst);
nf_state *nf_state_of(nf_instance *inst);

/* The hosts this instance's capabilities reach. Without them, a granted capability's call answers 0, with no output. */
void nf_set_host(nf_instance *inst, nf_host_fn host, nf_host_io_fn host_io, void *ctx);

/* One step, as step in machineScript.sml. Does nothing once the status is not NF_RUNNING. Returns an NF_API_ value. */
int nf_step(nf_instance *inst);

/* Steps until the status is not NF_RUNNING, as run. Returns an NF_API_ value. */
int nf_run(nf_instance *inst);

/* A function nftr wrote from a .nfb file (docs/design/translator.md), for Arm64. It takes the instance's state and the VM's step. */
typedef void nf_native_fn(nf_state *k, void (*step)(nf_state *));

/* The same as nf_run, by fn, which must be a function nftr wrote, or NULL. nftr keeps the bytecode it translated beside the function.
   When that is not the instance's code, byte for byte, or the modules differ, this is nf_run. So changing the code through nf_code is
   safe, and only slower. Returns an NF_API_ value. */
int nf_run_native(nf_instance *inst, nf_native_fn *fn);

/* The same as nf_run, by vm.pnk's vm_run instead of the prepared interpreter: for comparing against. */
int nf_run_slow(nf_instance *inst);

/* Runs a whole schedule, one step of the instance each entry names, as sys_run. Returns an NF_API_ value. */
int nf_sys_run(nf_instance *const *insts, uint64_t count, const uint64_t *sched, uint64_t sched_len);

#endif
