/* Threads for nanoFahr: instances on separate cores that communicate only through messages, as hol/threadsScript.sml says.

   A thread is an instance with its own memory, fuel and host context. The thread operations are host and hostio instructions whose
   capability is assigned to an operation (nft_assign). Everything else a thread runs is the proved VM, hol/vm/vm.pnk with fast.pnk,
   one compiled copy per core. The runtime stops each thread at its thread operations and performs them between VM calls, so
   waiting never happens inside the VM.

   - Channels: nft_chan, a send end and a receive end. A receive waits for a message; nothing can ask whether one is there.
   - Shared blocks: frozen bytes read through a handle, freed when the last holder lets go.
   - Hand-over: the bytes go to the receiver and the sender's copy is overwritten with the Undefined word.

   Every schedule that reaches an ending reaches the same one (kahn_determinism), however many cores run the threads, provided each
   thread's host answers from that thread's own world. A host shared between threads is a channel the theorem does not cover.

   Rules for the caller: call nft_new once per system, give it the root with nft_root, write the root's memory and registers through
   nft_mem and nft_regs, then nft_run. The VM copies are the process's own: one system at a time. */
#ifndef NF_THREADS_H
#define NF_THREADS_H

#include <stdint.h>
#include "nf_vm.h"

#ifndef NFT_MAX_CORES
#define NFT_MAX_CORES 8
#endif

enum nft_op {
    NFT_OP_NONE = 0,
    NFT_CHAN,       /* host:   r1 capacity -> r0 the send end's handle; the receive end is r0 + 1 */
    NFT_SEND,       /* hostio: r5 send end, bytes [r1, r1 + r2) copied -> r0 0 */
    NFT_MOVE,       /* hostio: as NFT_SEND, and [r1, r1 + r2) is then the Undefined word over and over */
    NFT_SEND_SHR,   /* host:   r1 send end, r2 a shared block's handle, which goes with the message -> r0 0 */
    NFT_RECV,       /* hostio: r5 receive end, room [r3, r3 + r4) -> r0 0 and r1 the length for bytes; r0 1 and r1 the new
                               handle for a shared block; r0 2 and r1 the length, taking nothing, when the room is too small */
    NFT_SPAWN,      /* hostio: r5 where the child starts; words [r1, r1 + r2): its fuel, from the parent's, then handles it
                               takes over as its handles 0, 1, ... -> r0 the child's number */
    NFT_JOIN,       /* host:   r1 a child's number, once it has stopped -> r0 its halt value, r1 its status (NF_HALTED, ...) */
    NFT_SHARE,      /* hostio: bytes [r1, r1 + r2) frozen as a shared block -> r0 its handle */
    NFT_READ,       /* hostio: r5 a shared block, from offset r1, into room [r3, r3 + r4) -> r0 its length, r1 bytes copied */
    NFT_CLONE,      /* host:   r1 a shared block -> r0 another handle to it */
    NFT_DROP,       /* host:   r1 any handle, let go -> r0 0 */
    NFT_NUM_OPS
};

/* What every refused operation answers in r0 (and in r1, for a join). */
#define NFT_ERR UINT64_MAX

/* Default capability numbers: NFT_CAP_BASE + op. */
#define NFT_CAP_BASE 65536u

enum {
    NFT_OK = 0,
    NFT_DEADLOCK = 1,  /* the ending has a thread still running but waiting for something no thread will do */
    NFT_NO_ROOM = 2    /* a VM copy's memory had no room for a new thread: the run stopped, and is not an ending */
};

typedef struct nft_sys nft_sys;
typedef struct nft_thread nft_thread;

/* A child's host context, from its parent's. Called at each spawn. */
typedef void *(*nft_split_fn)(void *parent_ctx);

/* A system running on cores VM copies (1 to NFT_MAX_CORES), each with heap_bytes of memory for its threads. NULL if the copies are
   in use or cannot be set up. */
nft_sys *nft_new(int cores, uint64_t heap_bytes);
void nft_free(nft_sys *sys);

/* Makes capability cap the thread operation op, for threads granted cap. NFT_OP_NONE makes it an ordinary capability. All the
   defaults are assigned by nft_new. */
void nft_assign(nft_sys *sys, uint32_t cap, int op);

/* The host that the threads' ordinary capabilities reach, and how a child's context is made. */
void nft_set_host(nft_sys *sys, nf_host_fn host, nf_host_io_fn host_io, nft_split_fn split);

/* The first thread: a program, pc 0, the given fuel, zeroed registers and memory. NULL if there is no room. */
nft_thread *nft_root(nft_sys *sys, const uint8_t *code, uint64_t code_len, uint64_t mem_size, const uint32_t *caps,
                     uint64_t caps_len, uint64_t io_cap, uint64_t modules, uint64_t fuel, void *ctx);

uint8_t *nft_mem(nft_thread *t);
uint64_t *nft_regs(nft_thread *t);
nf_state *nft_state(nft_thread *t);

/* Runs until no thread can move, on every core at once. Returns an NFT_ value. */
int nft_run(nft_sys *sys);

/* The same, on one core, moving one instruction of a thread chosen by seed at a time: for testing that the ending does not depend on
   the schedule. */
int nft_run_stepwise(nft_sys *sys, uint64_t seed);

/* The ending, one line per thread then one per channel, in name order, and the number of shared blocks still held. */
void nft_print(nft_sys *sys, void *file);

uint64_t nft_live_blocks(nft_sys *sys);

#endif
