<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> SIMD and threads</h1>

**Status: threads levels 1 to 3 are built and proved ([what is built](#what-is-built)). The rest is a proposal for discussion:
SIMD and level 4 are not built or measured,** and no decision has been made on them.
The principle throughout is the roadmap's: a speedup may never weaken a security theorem, and a program
should give the same result on every machine.

## SIMD

### The problem CompCert leaves

**CompCert has no vector types, and neither does Clight.** So on the fully proved path, a SIMD instruction
translates to scalar code, one lane at a time. Real vector speed needs one of:

- a build through clang, with no compiler proof,
- a [validated native binary](../roadmap.md#2-speed), whose builder need not be trusted, or
- WebAssembly's SIMD, where a WebAssembly runtime does the work.

It still helps the interpreter, and that may be worth more than it looks. One dispatch doing four lanes
replaces four dispatches, which matters most where plugins can only be interpreted, as on iOS. This has
not been measured.

### Fixed at 128 bits

128-bit vectors exist on NEON, SSE2 and WebAssembly. A wider or variable width would either trap on
some CPUs or give different results on them, because a program could see the width. AVX on a CPU that has
it can still be used by a translator combining two vectors, if that can be shown to give the same answer.

### Where vectors live

| Option | New state | For | Against |
|---|---|---|---|
| **A vector register file**, 16 of 128 bits | Yes, in `State` and `nf_state` | Maps directly to hardware and to WebAssembly. Leaves ordinary registers free | Every proof that builds a `State` changes, once. Each instance grows by 256 bytes |
| Register pairs, as `q64` uses | None | No isolation argument changes | At most 8 vectors, with no registers left for counters and addresses. Poor fit for hardware |
| Memory to memory | None | No isolation argument changes | Three bounds checks per operation, and a translator would have to rediscover registers |

**Recommended: a vector register file, in a module.** Keeping floats in the ordinary registers was right
because separate ones bought nothing. Here they buy the whole point. With the module off, the registers are
unreachable, and the theorem can say so, as `run_floats_unreachable` does for floats. The state change has to be
added to `agree`, `state_wf` and `state_vals`, and the proofs should otherwise be mostly mechanical. How much
work that is has **not been estimated**.

### Instructions

The operations common to NEON, SSE2 and WebAssembly's SIMD, which is already a tested portable set:

| Family | Lanes | Operations |
|---|---|---|
| Integer | i8x16, i16x8, i32x4, i64x2 | Add, subtract, multiply where the hardware has it, shifts, compare to a mask |
| Float | f32x4, f64x2 | Add, subtract, multiply, divide, square root, compare to a mask |
| Bits | 128 | And, or, xor, select by mask |
| Moving | All | Load and store, unaligned, with a bounds check. Splat, extract, insert, shuffle |

**Opcodes are only 8 bits, and this list could use most of what is left.** So a family takes one opcode, with
the lane type and operation in `imm`, and an invalid `imm` traps `Illegal`. That also gives one proof per family.
Every operation in a family then has the same fuel cost, as fuel prices by opcode.

**The rules floats already follow apply per lane:** one canonical NaN, no fused multiply-add, and no minimum or
maximum, which hardware does not agree on. f32 lanes can be specified through f64, as scalar f32 is. Whether a
translator can use the hardware's f32 instructions then rests on double rounding being harmless, which was tested
for scalars, and would need a theorem.

### Choices left open, with recommendations

The shape above is fixed. These details are not, and each has a recommendation.

**1. Opcodes and the module bit.** Six opcodes in a fresh block, in a new module `v128`, 4 in the header's module word (1 is `f64`, 2 `q64`):

| Opcode | Family | Operands |
|---|---|---|
| 128 `vint` | Integer | `vA := vB op vC` |
| 129 `vflt` | Float | `vA := vB op vC`, square root takes `vB` only |
| 130 `vbit` | Bits | `vA := vB op vC` |
| 131 `vmov` | Moving between registers | See 4 |
| 132 `vload` | Load 16 bytes | `vA :=` memory at `rB + imm` |
| 133 `vstore` | Store 16 bytes | memory at `rB + imm := vA` |

Load and store take their own opcodes because they need `imm` for the offset, as scalar loads do. Recommended over
putting them in `vmov` with no offset, which costs an `add` in every array loop. Option: 112 and up, after `q64`.

**2. The `imm` layout.** Byte 0 the operation, byte 1 the lane type, byte 2 a lane index, shift count or shuffle
selector, byte 3 zero. Any value not listed, and any nonzero byte an operation does not use, traps `Illegal`, so every
instruction keeps one encoding. Lane types: 0 i8x16, 1 i16x8, 2 i32x4, 3 i64x2; for floats 0 f32x4, 1 f64x2.

| Family | Operations, byte 0 |
|---|---|
| `vint` | 0 add, 1 sub, 2 mul (i16x8 and i32x4 only), 3 shl, 4 shr, 5 sra (count in byte 2, below the lane width), 6 eq, 7 lt signed, 8 lt unsigned |
| `vflt` | 0 add, 1 sub, 2 mul, 3 div, 4 sqrt, 5 lt, 6 le, 7 eq |
| `vbit` | 0 and, 1 or, 2 xor, 3 andn (`vB` and not `vC`), 4 select: `vA := (vB and vA) or (vC and not vA)` |

Comparisons give all ones or all zeros per lane. Float lanes follow the scalar rules: one canonical NaN, comparisons
false on a NaN, f32 lanes computed through f64. **Recommended:** constant shift counts. Hardware takes them cheaply
everywhere, and a count in a register differs between NEON, SSE2 and WebAssembly once it reaches the lane width.
`andn` is not in the list above but is one instruction on all three targets and saves one per select built by hand.

**3. Select.** The mask is the destination, as NEON's `BSL` does, because there are only three register fields.
Option: the mask in `vC` and the destination overwriting `vB`, which reads worse in assembly.

**4. `vmov`.** Byte 0 the operation, byte 1 the lane type, byte 2 the lane:

| Operation | Meaning |
|---|---|
| 0 `vmov vA, vB` | Copy |
| 1 `splat vA, rB` | Every lane of `vA :=` the low bits of `rB` |
| 2 `extract rA, vB, lane` | `rA :=` the lane, **zero-extended**. A float lane is its bits, so an f32 lane lands as a scalar f32 does |
| 3 `insert vA, rB, lane` | That lane of `vA :=` the low bits of `rB`, the other lanes kept |
| 4 `shuf vA, vB, sel` | 32-bit lanes: lane i of `vA :=` lane `(sel >> 2i) & 3` of `vB`, as SSE2's `pshufd` |
| 5 `swz vA, vB, vC` | Byte i of `vA :=` byte `vC[i]` of `vB`, or 0 if that is 16 or more, as NEON's `TBL` and WebAssembly's swizzle |

Signed extraction is `extract` then `sext8`, `sext16` or `sext32`. **Recommended:** these two shuffles. A general
two-source byte shuffle needs 80 bits of selector, more than `imm` has. `swz` is one instruction on NEON and WebAssembly
and a short sequence on x86-64, where SSE2 has no byte shuffle.

**5. Assembler syntax.** Vector registers are `v0` to `v15`, and the lane type is a suffix: `vadd.i32x4 v1, v2, v3`,
`vsqrt.f64x2 v1, v2`, `vand v1, v2, v3`, `vsel v1, v2, v3`, `vshl.i16x8 v1, v2, 3`, `vload v1, r2, 16`,
`splat.i8x16 v1, r2`, `extract.i32x4 r1, v2, 3`, `insert.i64x2 v1, r2, 1`, `shuf v1, v2, 0x1B`, `swz v1, v2, v3`. A
vector instruction declares the module, as a float one does.

**6. Fuel.** Each costs 1, as every instruction does until [the cost table](instructions.md#fuel-costs) has values.

**7. Starting state.** The vector registers start at zero, are not in the file, and are not seen by hosts.

## Threads

### What makes shared memory hard

**Unrestricted shared mutable memory conflicts with almost everything here.** VST's C proofs and CompCert's
semantics are both sequential, and racing threads give results that differ by machine and by run. So the design
starts from what can be kept, and adds sharing only in forms that can be made safe.

### Levels

| Level | What it is | Same result everywhere | Proof position |
|---|---|---|---|
| 0, exists | Instances on one thread, on a schedule | Yes | Proved, `non_interference` |
| 1, built | Instances on separate cores, with messages | Yes, under the rule below | Proved, `kahn_determinism`. The C needs one new assumption |
| 2, built | Level 1, plus read-only shared data | Yes, while it is frozen | Proved, `unheld_stays_unheld_run` |
| 3, built | Level 1, plus handing a block between instances | Yes, under the rule below | Proved, `move_poisons` |
| 4 | Shared memory, in the safe forms below | Yes | Hard: a new semantics, and atomics are outside CompCert's |

**Recommended: build 1, then 2 and 3, then 4,** each as real programs ask for it. Raw atomics, with no rules
around them, belong behind an unsafe option that is off by default, outside the claims of `TRUST.md`.

### Level 1: instances and messages

Each thread is an instance with its own memory. They run on separate cores and communicate only through messages.

**Why the proofs mostly carry over.** Instances share nothing, so steps of different instances should commute. That
is a theorem to add to the model, with no axioms, from `instance_frame`. In C, the frame rule already says a step
touches only its own instance. The gap is that neither VST nor CompCert has a notion of threads, so "compiled
sequential code on disjoint memory runs correctly on separate cores" is a **new assumption, for `TRUST.md`**. It is
what every C program with threads and no shared data relies on.

**Same result everywhere: Kahn's rule.** A network of processes is deterministic however it is scheduled, as long as
a receive waits until a message arrives and a process cannot ask whether one is there. So `recv` blocks, and there is no
`try_recv`. Results then cannot depend on which core was faster. A program wanting to poll has to go through a host
capability, where non-determinism is at least visible.

**Fuel is per instance,** and each instance stops on its own. A blocked instance spends no fuel. The theorem needs to say
what a deadlock is: every instance blocked is an ending of the whole system, not a hang.

**Hosts need care.** Today a single world is threaded through every call. Parallel instances calling the same host need
that host to be safe under threads, or calls need to be serialised, which costs speed.

### Levels 2 and 3

**Read-only data** suits a game: freeze the world each frame, and let workers read it. The instance gets a second region
it can only read.

**Handing a block over is the chosen way to make messages cheap.** It is the hand-over between nodes in [Fahr's memory design](fahr-memory.md#crossing-between-gc-and-ngc), between instances. A block has one owner at a time, sending it transfers
authority without copying, and the sender's later use gives `Undefined` or traps. There is no race, because there is
no sharing. It is also how a parallel loop over an array can work:
split it, hand each worker a part, and take the parts back.

### What is built

Levels 1, 2 and 3 are built, proved in [`hol/threadsScript.sml`](../../hol/threadsScript.sml) and run by
[`hol/vm/rt/nf_threads.c`](../../hol/vm/rt/nf_threads.c). Level 4 and atomics are not.

**No new opcode.** A thread operation is a `host` or `hostio` instruction whose capability the embedder assigns to that operation.
A program that is not granted the capability cannot do it, as for any capability, and the machine is unchanged.

| Operation | Shape | Registers |
|---|---|---|
| `chan` | `host` | r1 the capacity. r0 the send end's handle; the receive end's is r0 + 1 |
| `send` | `hostio` | r5 a send end, bytes [r1, r1 + r2) copied into the message |
| `move` | `hostio` | as `send`, and then every aligned word of [r1, r1 + r2) reads as the Undefined word |
| `send_shared` | `host` | r1 a send end, r2 a shared block's handle, which goes with the message |
| `recv` | `hostio` | r5 a receive end, room [r3, r3 + r4). r0 0 and r1 the length for bytes; r0 1 and r1 a new handle for a shared block; r0 2 and r1 the length, taking nothing, when the room is too small |
| `spawn` | `hostio` | r5 where the child starts; words [r1, r1 + r2): its fuel, taken from the parent's, then handles it takes over as its handles 0, 1, .... r0 the child's number |
| `join` | `host` | r1 a child's number. Waits until the child has stopped and let go; r0 its halt value, r1 its status |
| `share` | `hostio` | bytes [r1, r1 + r2) frozen as a shared block. r0 its handle |
| `read` | `hostio` | r5 a shared block, from offset r1 into room [r3, r3 + r4). r0 its length, r1 the bytes copied |
| `clone` | `host` | r1 a shared block. r0 another handle to it |
| `drop` | `host` | r1 any handle, let go |

A refused operation, such as a handle that is not there, answers all ones in r0 and changes nothing else. A range outside memory, or longer
than `io_cap`, traps as `hostio` does, so a larger message goes in pieces.

**Waiting.** A send waits while the channel is full. Capacity 0 is a rendezvous: the sender waits until its message is taken. A
receive waits until a message is there. A send to a channel whose receiving end is gone does not wait, and its message is never
taken. A stopped thread lets go of what it holds in one more step, and `join` waits for that.

**Fuel and ends.** A child's fuel comes out of its parent's, so a whole system's work stays within what the root was granted, and
unused fuel is not given back at `join`. Channel ends move only at `spawn`, and a message carries bytes or a shared block, never an
end or a thread. A receive from a channel whose sending end is gone, with nothing left in it, waits for good: an ending, like a
deadlock. Dropping a receiving end discards the messages in it and later sends, which lets go of the shared blocks they carried.

**Copies for now.** `read` copies out of a shared block, and a hand-over copies into the message and overwrites the sender's copy.
The meaning is the one above; the cost is a copy. Reading a block in place, or handing it over without copying, needs the machine to
address memory that changes owner, which changes `state` and every proof about the VM, and is a speed item for later.

**Names.** A thread names what it makes, its channels, blocks and children, from its own counter, as its own name followed by the
count. No two threads ever race for a name, so nothing has to be numbered globally, and that is what lets steps commute.

**The proofs.** Steps of different threads commute because each writes only what it owns, and what it reads of another only grows
(`tstep_commute`). Kahn's rule then gives `kahn_determinism`: every schedule that reaches an ending reaches the same one, including
a deadlock, which is an ending, not a hang. `unheld_stays_unheld_run` is what makes the refcount safe: a block no handle and no
untaken message holds is never held again. `move_poisons` says what a hand-over leaves behind. [`hol/README.md`](../../hol/README.md#threads)
lists them.

**The runtime.** Each thread runs the proved VM on its own memory. At a thread operation the VM stops with `Illegal`, and the runtime
does the operation between VM calls, so waiting is never inside the VM. One copy of the compiled VM per core lets the cores run at
once. [`hol/vm/README.md`](../../hol/vm/README.md#threads) gives the details and the tests, and [`TRUST.md`](../../TRUST.md#what-threads-have-and-do-not-have)
what is assumed.

### Level 4: shared memory made safe

"Safe" means three separate things, and each has its own answer:

| Meaning | Answer | Where |
|---|---|---|
| **Cannot escape the sandbox** | Sharing inside an instance reaches nothing new. Should be the easiest to state | Machine |
| **No data races** | Rust's rule: many readers or one writer, checked by the compiler, with locks for the rest. RustBelt shows such a rule can be proved | Fahr's types |
| **Same result everywhere** | See below | Language and machine |

**Fork and join over disjoint parts.** Threads share an array, and the compiler proves each writes only its own
part. This is deterministic, needs no atomics in the program, and covers most parallel loops in an engine.

**Locks ordered by fuel.** Where threads really do contend, the winner must not depend on which core was faster.
Fuel is a clock that reads the same on every machine, so a lock can go to the thread with the lowest fuel spent, as
Kendo and similar research systems do with instruction counts. A thread may then wait for a slower one to catch up,
which costs speed by an amount that is not measured. This is the strongest reason fuel accounting matters to threads.

**What it costs in proof.** `sys_step` already takes a schedule, so the model can express shared memory, with
`non_interference` scoped to instances that share nothing. The C is the hard part: hardware reorders memory, and CompCert
has no atomics or weak memory model, so locks enter as trusted external functions until that changes.

### How this fits Fahr's memory

Each instance has its own [`gc` and `ngc` nodes](fahr-memory.md), so **a collection stops only that instance,** and
`defrag()` likewise. No stop-the-world across the program. Erlang gets much of its behaviour from the same arrangement.
A pointer means nothing in another instance, so values cross as copies or as handed-over blocks.

## With ENOUGH!

ENOUGH! runs plugins in WebAssembly, in several languages, as OpenDoctrines runs mods today. Fahr is one of those
languages and is useful elsewhere too. So this design is for Fahr in general, and ENOUGH! adds no requirement here for now.
Both parts map onto WebAssembly if needed: 128-bit vectors onto its SIMD, and instances with messages onto its workers.

## Order

Neither should come before MicroFahr, because nothing can use them yet, and the translator decides how much SIMD gains.

1. **Measure first:** a hand-written vector workload against scalar nanoFahr, in the interpreter and translated, to see what
   SIMD gains on each path.
   And a small C prototype of locks ordered by a logical clock, under low and high contention, to see how long threads
   wait for a slower one. This decides whether that design stands.
2. **Level 1 threads,** starting with the commuting theorem in the model, which is cheap and tests the idea. Built, with levels 2
   and 3.
3. **The SIMD module,** once a route to real vector speed exists.
4. **Level 4,** when a real program asks. Levels 2 and 3 are built.

## Not established

- Whether any of this meets a real engine's needs. Everything here comes from general reasoning.
- What messages cost, and how far parallel speedups go with no shared memory. Copying may rule out fine-grained work.
  Fuel can charge for messages fairly, but charging does not make them faster. Handing over blocks is what does.
- What ordering locks by fuel costs in practice.
- How much proof either needs.
- Whether blocking-only receives are too restrictive in practice.
