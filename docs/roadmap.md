<h1><img src="logo/nanofahr-mark.svg" alt="" height="32"> Roadmap</h1>

Security comes first. Speed is a later upgrade to the same machine, and it may never
weaken a security theorem: a speedup that would break one gets dropped.

## Rule: equivalence is a theorem

A language above nanoFahr is equivalent to what it compiles to only once that compiler has
a proof that it preserves behaviour. Self-hosting and passing tests do not provide that.
Until the proof exists, say "compiles to", not "equivalent to". Isolation does not depend on
this: a compiler bug can produce a wrong program, but not an escape from the sandbox.

## 1. Security (in progress)

- [x] Machine, semantics and encoding in Rocq
- [x] Security theorems, with no axioms
- [x] C VM and startup check, built with CompCert
- [x] Conformance tests against the extracted specification
- [x] Mutation tests of the VM, the proofs and the checks themselves
- [x] Prove the C VM implements the specification, with VST
- [x] Multi-instance layer in C, proved per step and tested for non-interference
- [x] A theorem stating `non_interference` for the C layer directly
- [x] Host calls that exchange data: see [the design](design/host-data.md)
- [x] Assembler, file format and example programs: see [the guide](assembly.md)
- [x] The file loader proved in C, and joined to the VM's starting assumption
- [x] **Rewrite nanoFahr in HOL4, with the VM in Pancake,** keeping the instructions and `.nfb` format, then retire the Rocq and C
      version: see [the plan](design/hol4-rewrite.md). Decided 2026-11-06, for licensing and so MicroFahr's proof targets the real machine.
      Done 2026-11-18: the runner's machine code is proved, and the Rocq and C version is the tag `rocq-c-final`.
- [x] A theorem for calling the VM from C, proved modulo two documented hypotheses, `cake_enter_ok` and `cake_sys_enter_ok` (`lay_ok` and re-entry are caller obligations, not counted). The two heap facts `nfrun_compiled_correct` assumed are proved (2026-11-21).
      Plan: [calling the VM from C](design/hol4-call-from-c.md) — the from-C re-entry gap becomes two explicit hypotheses,
      `cake_enter_ok` (a single VM, modelled on `vm_call_ok`) and `cake_sys_enter_ok` (the instance system), carried per entry;
      discharging them is later research.
  - [x] compile `api.pnk` in the logic (`api_pan_to_word`, `api_from_word_0`, carrying `api_bytes` and `api_syms`)
  - [x] state `cake_enter_ok` (single VM, modelled on `vm_call_ok`) and `cake_sys_enter_ok` (the instance system)
  - [x] four per-entry from-C theorems, chaining the matching re-entry hypothesis to each entry's proved Pancake theorem
  - [x] compose across a call sequence (the run from `main` establishes `cml_inv`, each entry preserves it)
  - [x] `cake_enter_ok ⇒ vm_call_ok`, retiring the native translator's call-out assumption
  - [x] shrink the TRUST.md surface to the explicit `cake_enter_ok` and `cake_sys_enter_ok` statements
  - [x] ship the proved bytes: `libnfvm.a` is linked from the in-logic `api_compiled.S`, with its export trampolines; `check-pk` structurally cross-checks the export surface (the four `nf_pk_*` trampolines byte-identical, the exported symbol table identical) against the `cake` output
- [x] Extend `hol/ref`, the specification as a program, to the float conversions, files and several instances, so new test vectors
      have an oracle again. Done 2026-11-18: `run.sh` tests against it, with the recorded answers as a cross-check

## 2. Speed

[The design](design/speed.md) has the measurements. The machine keeps per-instruction fuel,
`jr` to any instruction and its bounds checks. The runtime is the prepared interpreter, 2.2 to 3.1 ns a step, 11 to 74 times
slower than C on the four benchmarks; `vm_run`, which it replaced, took 45 to 49 ns.

- [x] Measure what each part of a step costs, and what each guarantee costs
- [x] Measure the HOL4 runtime: `bench/run.sh`, against native C, and profile where `vm_run`'s step goes
- [x] [Integer instruction additions](design/instructions.md): narrower memory, signed
      operations, extension, multiply-high
- [x] The [cost table](design/instructions.md#fuel-costs), every instruction still at 1
- [x] Modules in the `.nfb` header and the loader
- [x] The module gate in the machine
- [x] [Float instructions](design/instructions.md), as the `f64` module, with one trusted step: see [TRUST.md](../TRUST.md)
- [ ] [Exact rationals](design/instructions.md#a-second-kind-of-number), as the `q64` module
      with `Undefined`
- [x] A prepared interpreter in Pancake, `vm_prep` and `vm_fast` in `hol/vm/fast.pnk`: 16 to 21x faster than
      `vm_run`, tested against the reference and against `vm_step`
- [x] Prove `vm_fast` from `vm_prep`'s table equal to `run`, as `vm_run_implements_run` says of `vm_run`: `vm_prep_correct`,
      `vm_fast_correct`
- [x] `vm_prep` and `vm_fast` in the C API's `nf_run`: about 20x faster than `vm_run`
- [x] Then in the runner, with `nfrun_compiled_correct` redone
- [ ] Fuse common pairs in the prepared interpreter: 30% in the retired C one
- [ ] Translator from `.nfb` to Pancake, proved to simulate the machine, joined to CakeML's compiler theorem. The automated
      path (backend A, the dispatch loop) measures about 20 to 43x faster than `vm_run` on the four benchmarks, with the
      translated code checked against `nfrun` on 311 runs each. The 100 to 200x figure is the hand-translated, structured-loop
      prototype, not the automated path; closing that gap automatically is later optimisation work. The guarded
      structured-loop shape that closes more of it is emitted and proved on x86-64 (`x64LoopScript.sml`) and under way on
      Arm64 (`a64LoopScript.sml`: `fast_ins` proved, the loop-level theorem in progress)
- [ ] A proved validator for shipped native Fahr code, outside ENOUGH!, so it needs no compiler on the user's
      machine and no trust in who built it. Research-level, one architecture first
- [x] [Threads as instances with messages](design/simd-and-threads.md), levels 1 to 3: channels with a blocking
      receive, frozen shared blocks and handed-over blocks, proved in `hol/threadsScript.sml` (Kahn determinism);
      the runtime is `hol/vm/rt/nf_threads.c`
- [ ] [SIMD, as a module](design/simd-and-threads.md). Proposed, not built

### Costs

Fuel already charges every instruction a flat 1, which is a known weakness in the model:
it bounds steps, and says little about time. This milestone gives instructions
real costs. `fuel_decreases` says exactly 1 today, so it will be restated in terms of
the instruction's cost; `termination` should carry over as long as every instruction
costs at least 1.

- [x] A cost for each instruction, separate from what it does
- [ ] Costs that reflect the work: every instruction is still 1
- [x] A theorem that a run's fuel use is the sum of its instruction costs
- [x] Proven cost bounds for programs. Done 2026-12-13 (`80eb91c`): `hol/cost/costBoundsScript.sml`, a run's fuel use bounded by its cost model
- [x] Exhaustive search for the shortest sequence, up to a stated length, for small
      hot paths. Done 2026-12-12 (`1b111aa`): `hol/opt/superoptScript.sml`, bounded search with a local-optimality theorem per sequence

The labels to use are "cost-bounded" and "locally optimal up to length K under cost
model M". Nothing here proves code is the fastest possible on real hardware, which
cannot be proved. Only benchmarks can show real speed.

## 3. Above nanoFahr

- [microFahr](https://github.com/PUtils/microFahr), in its own repository, then Fahr. See the rule below. microFahr is the first thin slice: a small language with a
  plain, unverified compiler, which is safe because a compiler bug cannot escape the sandbox. It is
  for finding out what real code needs. A first count of [what it needs from nanoFahr](design/what-fahr-needs.md)
  shows nothing blocks it.
- [Memory in Fahr](design/fahr-memory.md): `gc` or `ngc` per function, memory nodes and `defrag()`.
  Proposed, not built.
- Overflow behaviour chosen per variable in Fahr, not microFahr, as part of the type: `clamp i16 x` stays at its limit, `modulo i16 x` wraps, `panic i16 x` gives
  `Undefined`, `assertive i16 x` stops with an error, and `wassertive i16 x` warns and wraps. An expression follows the mode of where it is written, so `a + b` going
  into a `clamp` clamps, whatever `a` and `b` are. Only `panic` reserves its lowest value and needs proof before use. Decided, not designed in detail.
- Inline code in Fahr, not microFahr: `lang nano { ... }`, the analog of C's `asm volatile`. An optimiser may not move or remove a block. It declares the
  registers it uses and the variables it reads and writes, and what comes out of it counts as unproved. The sandbox holds whatever a block does. No C
  blocks for now, as compiling them would need a C compiler inside Fahr's.

  `lang fahrgpu` is the second language, for [FahrGPU](design/graphics.md). Proposed; its kernel text and the channel calls are
  sketched in [graphics.md](design/graphics.md#writing-a-kernel), with examples of both halves. A kernel does not run in place: it
  runs on FahrGPU, on many threads, and only on buffers given to it through the channel, so the block declares named kernels that the
  program loads and dispatches, not inline code. The dispatch, not the kernel, says how many workgroups run and how many threads each
  has, which buffers the kernel gets, and its loop bounds. The program never waits explicitly: the channel's meaning is sequential, so
  a `download` sees every dispatch before it.

  ```
  lang fahrgpu {
      kernel scale(edit buf f32 v, bound n) {
          if (global_id < n) {
              v[global_id] = v[global_id] * 2.0;
          }
      }
  }

  kernel k = gpu.load(scale);
  gpu.dispatch(k, (n + 63) / 64, 64, [b], [n]);
  gpu.download(b, 0, data);
  ```

  The loader refuses a kernel with a barrier inside an `if` (`kernel_ok`), whatever the block says. It cannot always see a race: a
  kernel that races still touches only its buffers, and its result is defined as the fixed order's, but the GPU backend is not used
  for it until race freedom is shown. What comes out of a block counts as unproved unless Fahr proves the kernel race-free. It is the
  escape hatch, as `asm` is. Ordinary Fahr compiled to FahrGPU is step 6 of graphics.md.
- Loops in Fahr, not microFahr: a loop not proved to end is a compile error, unless it is marked `unbound`.
  ```
  while (true) {
      break;            // fine: it always leaves on the first pass
  }

  unbound while (true) {
      // ...            // fine: marked as meant to run forever
  }

  while (true) {
      if (1 == 0) {
          break;        // dead code, so it does not count
      }
  }                     // compile error: no way out, and not marked unbound
  ```
  **Decided: a loop not proved to end is a compile error,** as an index not proved in range is. Not every infinite loop can be found, which is the
  halting problem, so the rule is about proof: the compiler needs a reason the loop ends, such as a counter moving towards a bound, as the C-style
  `for` already gives it, or else `unbound`. A reachable `break` alone is not a reason, as `while (true) { if (x == 5) { break; } }` never ends
  if nothing changes `x`. Some loops that do end will be refused, and need restructuring or `unbound`. This is also what a proof of a whole
  program needs: a proof about a loop that might not end covers only the runs that do end.
- Hot reload in Fahr, so a game's developers see a change without restarting it. **Decided:** a function descriptor marks a function that can be
  replaced while the program runs, and a config file can enable it for whole files, or forbid it. The unit is a function, since calls already
  go through one point that can be redirected; a block would have to capture the locals around it. The descriptor's name is not chosen.
  The new code is checked, then runs as nanoFahr bytecode in a function's slot, inside the sandbox, so a broken reload fails without corrupting
  the program. Open: re-checking only what changed, which range types make local, since a function's proof depends only on what it calls'
  signatures; what a reload does to data whose layout changed; and **proving hot reload,** which is required, later. This is not a JIT. A JIT
  would reuse the proved native translator at runtime, and buys Fahr little, as its types are already known when it compiles.
- File extensions: `.nfahr` for nanoFahr source, `.mfahr` for microFahr source, `.fahr` for Fahr source, like `.c`, and
  `.ifahr` for what a Fahr file imports, like a header. `.fahr` is reserved for Fahr: microFahr does not use it.
- [A prover a programmer can read](design/prover.md), as a front end over HOL4. First slice built 2026-11-19 in
  [`prover/`](../prover/README.md): the surface language and its grammar, a parser and printer whose round trip is tested, and an
  elaborator to HOL4, with `isolationScript.sml` ported and checked to state exactly the same theorems. microFahr's `mfc --proofs`
  uses it since 2026-11-20, for proofs next to the code about what a function means.
- A proof checker written in Fahr. CompCert would only show it was compiled faithfully,
  so its soundness needs a proof of its own.
- A WebAssembly runtime written in Fahr and formally proven, as its own repository, later.
- ENOUGH!, a formally proven engine, later. It runs plugins in WebAssembly, in several languages, so Fahr is one
  option there and useful elsewhere too. The focus for now is Fahr.

## Portability

The goal is the same platform set as OpenDoctrines: verify what can be verified, test
the rest, and make it work everywhere. Verification is there to avoid CVEs, and is not a
reason to give up a platform.

The machine assumes no operating system, so the same bytecode can run anywhere it is
implemented. What is claimed differs by target:

| Tier | Targets | What is claimed today |
|---|---|---|
| Proved and tested | Arm64 (`aarch64-macos`) | `nfrun_compiled_correct` holds of the runner's machine code, and the tests pass |
| Proved, direct backend | RISC-V 32, 32-bit Arm, x86-64, IA-32, PowerPC, WebAssembly, MIPS 64, Thumb (ARMv6-M) | A direct backend writes the target's code, proved against the target's model — its L3 hardware model, or for WebAssembly the WebAssembly semantics — and the code runs as the VM does under emulation or a WebAssembly runtime |
| Proved through CakeML | RISC-V 64 | Backend A: a file's translation, compiled by CakeML's compiler in the logic, behaves as `nfrun` does on that file (`tr_file_correct_riscv`, for any file through `nftra.sh`), and the benchmarks' code runs as `nfrun` does under emulation |
| CakeML has a backend, not built yet | Silver | Silver is 32-bit and ag32, which Backend A cannot take ([translator.md](design/translator.md)), so it goes through a direct translator |
| No CakeML backend | native Windows, TempleOS/HolyC, Plan 9, DOS | Needs another way down from Pancake, or another implementation tested against this one |

[`backends.txt`](../backends.txt) has this table as data, for tools such as `frc version`, and `tools/backends.py`, run by `make test`,
checks that the two agree: a target that changes tier changes in both.

The branch-free `sel` instruction (opcode 40) is lowered and proved against every Backend B target it reaches — Arm64, x86-64,
IA-32, PowerPC, WebAssembly, RISC-V 32, 32-bit Arm, MIPS 64 and Thumb (ARMv6-M) — and the prepared interpreter takes it on its fast path.

WebAssembly has two routes: the proved Backend W (`wasm_run_correct` against the WebAssembly semantics, and `nfrun` as a `.wasm`
file proved to decode to that module for any memory size, `nfrun_file_correct`), and the retired C VM compiled to WebAssembly in
`web/`, tested against the machine. See [webassembly.md](design/webassembly.md). The C VM is also the runner on Plan 9; what is
tested and what is proved for both C-VM paths is in [c-vm-conformance.md](design/c-vm-conformance.md).

For FahrGPU, the channel and the VM side of the GPU capability (`gpuSys` and the `chan` theories) are proved. The vendor backends
(SPIR-V, WGSL, Metal, HLSL) are conformance-tested: HOL-printed kernels run on NVIDIA (T4) and Apple (M1) hardware and agree with
the machine. That is conformance testing of the vendor stack, kept separate from the proofs, not a proof of it.

The C version, at the tag `rocq-c-final`, also ran on CompCert's 32-bit and big-endian Linux targets under emulation.

[Optional modules](design/instructions.md#modules) exist: a module that is off traps `Illegal`,
and `f64` is the first. Compiling a module out of the binary is not built yet. Memory size is a parameter, and
a program that goes past the memory it was given traps. A `.nfb` file declares the memory,
buffer and capabilities it needs, so a host can refuse it up front.

## Deferred to the engine

Spectre-style leaks between plugins in one process are not nanoFahr's to solve. They are
a decision for the ENOUGH! plugin layer, such as using separate processes where it matters.
