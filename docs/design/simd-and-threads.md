<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> SIMD and threads</h1>

**Status: a proposal for discussion. Nothing here is built or measured,** and no decision has been made.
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

## Threads

### What makes shared memory hard

**Unrestricted shared mutable memory conflicts with almost everything here.** VST's C proofs and CompCert's
semantics are both sequential, and racing threads give results that differ by machine and by run. So the design
starts from what can be kept, and adds sharing only in forms that can be made safe.

### Levels

| Level | What it is | Same result everywhere | Proof position |
|---|---|---|---|
| 0, exists | Instances on one thread, on a schedule | Yes | Proved, `non_interference` |
| 1 | Instances on separate cores, with messages | Yes, under the rule below | The model can state it. The C needs one new assumption |
| 2 | Level 1, plus read-only shared data | Yes, while it is frozen | The model needs a second memory region |
| 3 | Level 1, plus handing a block between instances | Yes, under the rule below | The model needs memory that changes owner |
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
2. **Level 1 threads,** starting with the commuting theorem in the model, which is cheap and tests the idea.
3. **The SIMD module,** once a route to real vector speed exists.
4. **Levels 2, 3 and 4,** in that order, when a real program asks.

## Not established

- Whether any of this meets a real engine's needs. Everything here comes from general reasoning.
- What messages cost, and how far parallel speedups go with no shared memory. Copying may rule out fine-grained work.
  Fuel can charge for messages fairly, but charging does not make them faster. Handing over blocks is what does.
- What ordering locks by fuel costs in practice.
- How much proof either needs.
- Whether blocking-only receives are too restrictive in practice.
