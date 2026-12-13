<h1><img src="logo/nanofahr-mark.svg" alt="" height="32"> The debugger</h1>

A debugger for the Fahr family that drives the proven VM one step at a time, so there is no
second execution engine to write or trust, and that steps **backward** as readily as forward:
because every step of the machine is a function of its state, any earlier state is exact, not
approximate.

This document sets the design: what the debugger is, how time travel works, the debug-info
format the compilers emit, the editor-facing protocol, and the theorem that says what the
debugger shows is what the VM runs. The first code lives in [`debug/`](../../debug).

## The idea

[`step`](../../hol/machineScript.sml), proved implemented by
[`vm.pnk`](../../hol/vm/vm.pnk)'s `vm_step`, takes one machine to the next. It is a total
function of the machine state and the host's answers to its calls — nothing else. The debugger
never interprets bytecode itself. It holds one VM instance and calls the C API's
[`nf_step`](../../hol/vm/rt/nf_vm.h) once per step, then reads the very bytes the VM wrote:
registers through `nf_regs`, memory through `nf_mem`, the pc, fuel, status and halt code
through `nf_state_of`. The thing on screen is the instance the proven step advances, read
back — not a model of it.

Everything the classic debugger does is built on that single move:

- **step** — one `nf_step`.
- **continue** — step until the status leaves `NF_RUNNING` or the pc reaches a breakpoint.
- **breakpoint** — an instruction index; continue checks the pc against the set before each step.
- **inspect** — read registers, a memory range, the pc/fuel/status/halt code, straight from the instance.

The machine state the debugger owns is small and explicit:

| Part | Size | From |
|---|---|---|
| pc, fuel, status, halt code | 4 words | `nf_state_of` |
| the 16 registers | 128 bytes | `nf_regs` |
| the instance's memory | `mem_size` bytes | `nf_mem` |

Code and the capability table do not change during a session (see *Determinism*, below), so
they are not part of the mutable state.

## Two levels

The core is **bytecode-level** and needs no debug info: it steps, breaks and inspects in terms
of instruction indices, registers and memory bytes. It works on any `.nfb`, hand-written
nanoFahr included.

**Source-level** debugging is a projection on top, switched on when debug info
(*Debug info*, below) is present: an instruction index becomes a `.fahr`/`.mfahr`/`.nfahr`
line and column, a register or memory slot becomes a named variable, a run of instructions
becomes a function and a logical call frame. "Step line" is "step instructions until the source
position changes"; "locals" is the variable table read against the current registers and memory.
The projection is the only part that knows about source; the engine below it does not.

## Time travel

The headline. Reverse-step and reverse-continue are first-class, not an afterthought bolted on.

Forward, the debugger runs the machine and watches. To go backward it does not undo a step —
`step` has no inverse. It **reconstructs** the earlier state by running forward again from a
known-good earlier state, which determinism makes exact.

### Record

While the machine makes genuine forward progress — past the furthest step reached so far, the
**frontier** — the debugger records two things:

- **Checkpoints.** Every `K` steps it snapshots the mutable state: the 4 state words, the 16
  registers, and the memory. Step 0 (the pristine start) is always a checkpoint, so the worst
  case is always a replay from the beginning. A checkpoint also stores the host-call count reached
  at that step (see below). Memory is stored as **block deltas** against a single base image (the
  memory at step 0): a checkpoint keeps only the fixed-size blocks that differ from the base, so a
  run that touches a small working set costs far less than a full copy per checkpoint. Restoring a
  checkpoint copies the base and overlays its changed blocks.
- **The host oracle.** `step` is a function of state *and the host's answers*. Each `host`
  answer (one word) and each `hostio` answer (a word, a length, and that many output bytes) is
  appended to a log in call order, tagged with the step it occurred at. The debugger installs
  its own `nf_set_host` wrappers; the embedder's real host functions run only at the frontier.

### Replay

To reconstruct the state at step `N` (`N` at most the frontier):

1. Find the latest checkpoint at a step `c ≤ N`.
2. Restore it: write the state words, registers and memory back into the instance, and set the
   host-call cursor to the checkpoint's recorded count.
3. Step `N − c` times with the host in **replay** mode: each `host`/`hostio` call returns the
   next recorded answer from the oracle and performs no genuine side effect.

The result is bit-for-bit the state the machine was in at step `N` of the original run
(*Proven-faithful*, below). Then:

- **reverse-step** is reconstruct `current − 1`.
- **reverse-continue** is: find the greatest step `t < current` at which the pc equals a
  breakpoint, and reconstruct `t`. The simple form scans checkpoint windows backward, replaying
  each window forward to note the hits; a later form keeps a per-window index.
- **seek** to any step is the same reconstruct, which is also how the debugger moves *forward*
  over ground already covered: stepping forward below the frontier is replay, not re-execution,
  so no genuine host call fires twice.

### Cost and responsiveness

A reverse-step or seek costs one checkpoint restore plus at most `K` steps of replay. Memory is
the base image plus, per checkpoint, the blocks it changed — `(number of checkpoints) × mem_size`
only in the worst case where every block changes every window. The two trade off through `K`:

- `K` is chosen from `mem_size` and a target replay latency (keep `K` steps well under a frame,
  ~10 ms) so a reverse-step feels instant.
- Far history need not stay dense. Checkpoints are retained **exponentially spaced** — dense
  near the frontier, sparse in the deep past — so total memory stays bounded while recent
  reverse-stepping, which is almost all of it, stays cheap. A deep seek pays a longer replay,
  acceptably rare.
- Memory is snapshotted as **block deltas** against the base image (above), so most steps, which
  touch little memory, cost little. A later refinement could track dirty blocks by copy-on-write
  rather than comparing against the base at snapshot time.

### Determinism — what it rests on, and its limits

`step` is deterministic given state and host answers. The debugger makes two things hold for a
session so that reconstruction is exact:

- **Host answers are replayed, never re-asked, in the past.** Genuine side effects happen once,
  at the frontier. A stateful or non-deterministic host is fine — its recorded answer is what
  reconstruction uses. (If the embedder's host has side effects the user wants to *see* re-run,
  that is a different mode, out of scope here.)
- **Code and capabilities are fixed.** The C API permits rewriting code through `nf_code`
  between steps; a debug session forbids it (or treats it as starting a new history). `step`
  reads code and the capability table but the debugger never changes them, so they need not be
  snapshotted.

## Debug info

`frc` and `mfc` emit a sidecar describing one `.nfb`. It is **additive** — a new emission
(`frc --emit-debug`, an `mfc` flag) writing a `.nfdbg` file next to the `.nfb`, independent of
the compilers' existing output and diagnostics. The debugger runs fully without it (bytecode
level); with it, source level switches on.

The format is **line-oriented text** — one record per line, UTF-8 — so it is trivial to emit from
C (`mfc`, `nfas`) and from `frc`, and to read in both the C engine and the JavaScript adapter with
no JSON parser. The authoritative spec is [`debug/nfdbg-format.md`](../../debug/nfdbg-format.md);
in brief:

```
nfdbg 1
producer frc 0.7
target code_len 41
file 0 sieve.fahr
line 0 0 12 3 12 20      # instruction 0 ← sieve.fahr 12:3..12:20; holds (RLE) until the next `line`
var 2 40 reg 3 u64 i     # register 3 holds `i` (u64) over instructions [2, 40)
fun 0 0 41 0 10 sieve    # the function `sieve`: entry 0, range [0,41), declared at 10
frame ret_reg=1          # how this producer makes calls
```

- **`line`** maps instruction indices to source spans, run-length encoded (a row holds until the
  next row's instruction). Many instructions may share a position and one position may recur.
- **`var`** gives each variable a location — a register, or memory at `base_reg + off` or an
  absolute data address with a size — and the instruction range over which that location holds it,
  with a type tag for rendering (`u64`/`i64`/narrower widths, `f64`, pointer, struct/enum ref).
- **`fun`** lets the adapter name the current function and bound "step over".
- **The logical call stack.** nanoFahr has no hardware stack: `jal rA, t` writes the return index
  into register `A` and calls are by convention. So the debugger **imposes no calling convention**:
  each producer declares its own in `frame` records, and the stack is reconstructed best-effort
  from the pc, the `fun` ranges and the declared convention. The engine shows a single frame when
  no frame info is present. `frc`/`mfc` own their convention and fill `frame`; the `nfas` reference
  emits `fun` records (from code labels) and a `frame` record (nanoFahr's `jal`/`jr` convention,
  with the return register when it is consistent) whenever the code makes calls.

## The protocol: DAP

The debugger speaks the **Debug Adapter Protocol**, so the editor extensions already built for
VS Code, Zed and CLion drive it with no bespoke wiring. The boundary has two parts:

- **The engine** — a C library, `libnfdbg`, over `libnfvm.a`. Sessions, checkpoints, the oracle,
  breakpoints, forward and reverse stepping, inspection. It knows nothing of DAP or of source;
  it is language- and editor-agnostic, and it is the piece that could carry a correctness proof.
- **The adapter** — translates DAP to engine calls and engine state to DAP. It owns the
  source-level projection via the `.nfdbg` file.

Mappings that matter:

| DAP | Engine |
|---|---|
| `launch` / `attach` | open a session: load the `.nfb`, `nf_new`, install host wrappers, read `.nfdbg` |
| `setBreakpoints` (source) | resolve lines to instruction indices via `lines`; `setInstructionBreakpoints` is direct |
| `continue`, `next`, `stepIn`, `stepOut` | forward engine ops; line stepping via `lines`, `next`/`stepOut` bounded by `funs` |
| **`stepBack`, `reverseContinue`** | the reverse engine ops — advertise `supportsStepBack: true` |
| `stackTrace`, `scopes`, `variables` | registers/memory read through the engine, named by `vars`/`funs` |
| `evaluate` | read a variable, register or memory expression |
| `disassemble` | render code bytes through the shared decoder (the one `nfas` prints) |
| `threads` | one per running instance; v1 threads (L1–L3) map to DAP threads later |

`supportsStepBack` is the whole point: turning it on gives every one of those editors a reverse
button for free.

**Where the adapter lives** is a decision to settle with the editor-support work, which already
wraps `frc` from a zero-dependency Node LSP. The recommendation, matching that shape: the engine
also exposes a thin **stdio wire protocol** (an `nfdbg` CLI, one JSON request/response per line),
and a small Node DAP adapter wraps it — the trusted engine in C next to the VM, the editor glue
in JS next to the LSP. A single C DAP binary is the alternative. Flagged, not fixed.

## Proven-faithful

The goal: *what the debugger shows is exactly what the VM runs.* Two parts, one easy and one a
real theorem.

**Observation faithfulness** holds by construction. The values shown are the instance's own
bytes, read through the C API the VM wrote them through. There is no second interpreter to drift.
This rests on the C API's trust story in [TRUST.md](../../TRUST.md), nothing new.

**Reconstruction faithfulness** is proved in
[`hol/debuggerScript.sml`](../../hol/debuggerScript.sml) — and it is about the machine `step`
alone, not Pancake and not the compiled code, so it needed nothing of the heavier development:

> **`reconstruct_faithful`.** For any checkpoint step `c ≤ n`, restoring the checkpoint
> `(sc, wc) = run fo host c p s w` and replaying `n − c` steps yields exactly
> `run fo host n p s w` — the state and world of running `n` steps from the start.

It rests on three facts, all discharged:

1. `step` is a function — it is a HOL function, so the result is determined by its arguments.
2. A checkpoint captures the whole machine `state` — `regs`, `mem`, `pc`, `fuel`, `stat` — which
   is exactly the argument `step` takes; there is no hidden footprint, so the snapshot is complete
   by construction (the debugger copies all five). The one further thing `step` reads is the host's
   world `w`, which the theorem threads and which the oracle stands in for.
3. The oracle replays the same answers in the same order — captured by the theorems quantifying
   over every `fo`, `host` and `w`, so they hold for the real host and a replay host alike.

The whole thing then reduces to `run` being iterated `step`: the lemma
**`run_add`** (`run fo host (n + m) = run n` then `run m`) gives reconstruction directly, and
**`reverse_step_faithful`** is the `c = n − 1` instance. The C `checkpoint`/`reconstruct` code is
outside the proof, but it is a transcription of exactly this statement, and the differential tests
(below) hold it to the proven path.

## Testing

As the rest of the VM is tested (see the [VM README](../../hol/vm/README.md)): the engine's
reconstruction is checked **differentially** against a straight forward run. For a program and
an oracle, run forward to the end recording every step's state; then, for every step `N`,
reconstruct `N` and require it equal the recorded state, bit for bit — registers, memory, and the
state words. Reverse-step and seek are the same check driven through the public API. Host-oracle
replay is checked with a host whose answers change on each call, so a wrong cursor diverges at
once.

## Layout

```
debug/
  README.md
  nfdbg.h        the engine API
  nfdbg.c        the engine: session, checkpoints, oracle, breakpoints, step/continue/reverse, inspect
  demo.c         a worked session: forward, reverse, seek, breakpoint, reverse-continue
  test/          the differential and oracle tests
```

`nfdbg_cli.c` (the stdio wire protocol) and `dap/` (the Node DAP adapter) come once the engine
settles. The engine builds on `build/libnfvm.a` (`make lib`).
