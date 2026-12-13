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
  registers, and the `mem_size` bytes of memory. Step 0 (the pristine start) is always a
  checkpoint, so the worst case is always a replay from the beginning. A checkpoint also stores
  the host-call count reached at that step (see below).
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
`(number of checkpoints) × mem_size`. The two trade off through `K`:

- `K` is chosen from `mem_size` and a target replay latency (keep `K` steps well under a frame,
  ~10 ms) so a reverse-step feels instant.
- Far history need not stay dense. Checkpoints are retained **exponentially spaced** — dense
  near the frontier, sparse in the deep past — so total memory stays bounded while recent
  reverse-stepping, which is almost all of it, stays cheap. A deep seek pays a longer replay,
  acceptably rare.
- Later: snapshot memory as **deltas** between checkpoints (most steps touch little memory), and
  copy-on-write pages, to cut both axes. The format above does not forbid it; the first slice
  takes whole-memory copies.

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

Format: one JSON object, UTF-8, easy to emit from C (`mfc`, `nfas`) and from `frc`, and to read
from the engine and from the editor side. Fields:

```jsonc
{
  "format": 1,
  "producer": "frc 0.x",            // compiler and version
  "target": { "bytes": <code_len>, "hash": "sha256:…" },  // which .nfb this describes
  "files": [ { "id": 0, "path": "sieve.fahr", "hash": "sha256:…" } ], // sources, hashed to catch staleness
  "lines": [                        // instruction index -> source span; run-length: valid until the next row
    { "instr": 0, "file": 0, "line": 12, "col": 3, "end_line": 12, "end_col": 20 }
  ],
  "vars": [                         // a variable live over a range of instructions
    { "name": "i", "type": "u64", "scope": [2, 40],
      "loc": { "kind": "reg", "reg": 3 } }                // or {"kind":"mem","base":"reg"|"abs","reg":5,"off":0,"size":8}
  ],
  "funs": [                         // for the logical call stack and step-over
    { "name": "sieve", "entry": 0, "range": [0, 41], "line": 10 }
  ],
  "frames": { "return_reg_convention": "jal-writes-ra" } // how calls are made, for stack reconstruction
}
```

- **`lines`** maps instruction indices to source spans, run-length encoded (a row holds until the
  next row's `instr`). Many instructions may share a position and one position may recur.
- **`vars`** gives each variable a location and the instruction range over which that location
  holds it, with a type tag for rendering (`u64`/`i64`/narrower widths, `f64`, pointer,
  struct/enum reference). Locations are a register, or memory at `base_reg + off` or an absolute
  data address, with a size.
- **`funs`** lets the adapter name the current function and bound "step over".
- **The logical call stack.** nanoFahr has no hardware stack: `jal` writes the return index to a
  register and calls are by convention. So a call stack is reconstructed, best-effort, from the
  call convention `frames` names and the `funs` ranges. The engine exposes one frame when no
  frame info is present. The exact convention is **owner/compiler territory** — this file
  proposes the sidecar shape and asks the Fahr/microFahr side to fill `frames`; it does not fix
  the calling convention.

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

**Reconstruction faithfulness** is the theorem to prove, and it is about `step` alone — not
Pancake, not the compiled code — so it is tractable in the existing HOL development:

> Let `f` be the host oracle of a run and `s0` its start state. For any checkpoint taken at step
> `c` and any `N ≥ c` within the run, restoring the checkpoint and applying `step` under `f`
> exactly `N − c` times yields the same machine state as applying `step` under `f` exactly `N`
> times to `s0`.

It reduces to three facts:

1. `step` is a function — already true; it is a HOL function.
2. A checkpoint captures exactly the state `step` reads and writes that can change: the control
   words, registers and memory. The dual is already in hand — the frame of
   [`vm_run`](../../hol/vm/README.md) proves a run writes only the control block, registers,
   memory and scratch. The lemma needed is the "footprint" of one `step`.
3. The oracle replays the same answers in the same order — guaranteed because (1) makes the
   intervening calls identical.

With (1) in place, (2) is the crux and (3) follows. A reference `checkpoint`/`reconstruct` pair
defined in HOL over `step`, with this theorem, would anchor the C engine: the C code is outside
the proof, but it is a transcription of exactly this statement, and the differential tests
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
