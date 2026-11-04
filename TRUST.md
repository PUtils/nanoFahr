# What you are trusting

Read this before relying on nanoFahr. A proof is only as strong as the gap between
what it talks about and what actually runs.

## Established

| Claim | Evidence |
|---|---|
| The theorems in the README hold of the machine defined in `theories/`, for any float functions at all | Machine-checked by Rocq 9.2, with no axioms (`make check-axioms`). A wrong float result is a wrong number in a register, never an escape |
| `nf_step` implements `Step.step`: on memory representing a `State`, it is memory-safe, free of undefined behaviour under VST's C semantics, and leaves memory representing exactly the next `State` | Machine-checked with VST 2.17 against the Clight of `src/nf_vm.c`: `theories/vst/VmStep.v`, `Verif.v` |
| The same for the other 63 functions in `nf_vm.c`, all against one list of specifications | `all_functions_correct` in `Verif.v` |
| A program without the `f64` module cannot reach a float instruction: from opcode 96 up it traps `Illegal`, and no float function can affect the run | `module_off_traps`, `run_floats_unreachable` in `Isolation.v`, and `nf_module_on` proved against `module_on` |
| The float instructions in C compute what CompCert's IEEE 754 definition says, with NaNs replaced by one canonical NaN | `theories/vst/Float.v` against `FloatSpec.v`. `fsqrt` assumes the hypothesis below |
| `nf_sys_step` steps one instance and leaves the others alone | `System.v`. The others are not in its precondition, so the frame rule covers them |
| `nf_parse` is memory-safe on any bytes and answers as `File.parse` does, and `nf_grant` and `nf_init_mem` do what `File.v` says on an accepted file | `theories/vst/FileLoad.v` |
| What an accepted, granted file loads into meets `prog_ok`, the assumption the VM proofs start from, and its code is the file's code section | `loaded_prog_ok`, `loaded_code_vals` in `theories/vst/LoadOk.v`. These join the statements. Nothing proves your host wires them together correctly, as `tools/nfrun.c` does |
| `nf_sys_run` leaves every instance exactly as `sys_run` says, so `non_interference` holds of the C: with no other instance holding a capability, what instance i owns and the world come out the same | `body_nf_sys_run`, `c_non_interference` in `theories/vst/SysRun.v`. Same schedule and same host in both runs, and only on a schedule naming existing instances |
| `hostio` in C gives a host no access to an instance's memory, refuses bad calls before the host runs, and contains a host that lies about its output | `Io.v`. The host's specification mentions only its world, the I/O buffer and the length it reports, so the frame rule covers the rest |

The C proofs are regenerated from the current source on every build, and contain no
admitted steps. They rest on the axioms below.

## What the C proof assumes

These are hypotheses of the specifications in `theories/vst/`. If your program breaks
one, the proof says nothing about it.

- **The rules in `nf_vm.h`.** Code, memory, the capability table, the I/O buffer, `nf_prog`
  and `nf_state` must not overlap. In the proof this is the separating conjunction in the
  precondition, so it is assumed and not established. `nf_check` tests it at startup,
  and is itself not proved.
- **A faithful `prog_ok`** (`Rep.v`): sizes in range, and the model's `granted` agreeing
  with the C table.
- **`nf_sqrt_raw` returns `Float.sqrt`.** This is a hypothesis of `all_functions_correct`, the one
  function in the VM that is not proved. VST will not give an inlined builtin a real specification,
  so `src/nf_sqrt.c` holds `__builtin_fsqrt` in one line, which CompCert defines as `Float.sqrt`. If it
  were wrong, `fsqrt` would answer wrongly, and nothing else changes. On a CPU with no such instruction,
  like `qemu-ppc`'s default, it faults, so that build needs a software version of this file.
- **The default floating point environment** (rule 7 in `nf_vm.h`): round to nearest, no flush-to-zero,
  no float traps. CompCert's float model assumes it and a host can change it. Float results would then
  differ from the specification, which cannot break isolation.
- **Valid pointers, including for empty regions.** The proof does not cover `mem == NULL`
  with `mem_size == 0`, or the same for code and the table, which `nf_vm.h` allows. No
  such pointer is ever dereferenced, and the tests run the `mem` case, but it is unproved.
- **Host functions meeting `host_fn_spec` and `host_io_fn_spec`** (`Host.v`, `Io.v`). They
  may change only their own world and, for byte calls, the I/O buffer and the length they
  report. Whether yours do is yours to prove or to trust. If a C host writes outside its
  footprint, the proof says nothing about what follows. The VM can check a length a host
  claims, but it cannot stop a host writing to memory it should not.
- **Sizes**: memory and table below 2^63 bytes, code below 2^61 instructions.
- **A truthful length for the file.** `nf_parse` trusts the length it is passed, as any C
  function must. It also assumes the file does not change while being read or run.

## Trusted without evidence

| Component | Why it matters |
|---|---|
| Rocq's kernel | It checks every proof here |
| The axioms VST needs | Classical logic, propositional and functional extensionality, set extensionality, and two used by its reals library. `make check-axioms` fails if any other appears. The model theorems use none of them |
| VST's soundness proof, and its model of C | The C proofs are relative to it |
| CompCert 3.18's semantics of C and of the target | Its compiler proof is relative to them |
| CompCert's unverified parts | Preprocessing, type-checking and elaboration (about 10% of the compiler) |
| `clightgen -normalize` matching what `ccomp` compiles | The proof is about normalized Clight from `clightgen`, the binary comes from `ccomp`. They share a front end, but nothing proves the normalization preserves meaning |
| The system assembler and linker | They turn CompCert's assembly into the binary |
| The C library | `nf_step` uses none, but the test programs do |
| The CPU and OS | Below the line this project draws |

## Evidence, not proof

| Claim | Evidence | Gap |
|---|---|---|
| The binary behaves as the specification | Same final state on every generated program, in the CompCert build and a clang sanitizer build, single and multi-instance | Covers what the gaps above leave open, only on the programs tried |
| The C specifications reject these bugs | Each bug in `C_PROOF_MUTANTS` is also in `C_MUTANTS`, with the same edit. The binary then disagrees with the model on a concrete input, and the specification is an exact next state, so the theorem would be false of that code | Only those bugs, and it relies on the tests finding the input |
| The C proofs are checked against the current source | Each bug in `C_PROOF_MUTANTS` makes them fail | A harmless edit fails them too (a dead assignment in `nf_exec_hostio` did), so this alone says nothing about the specifications |
| The tests notice bugs | Each bug in `C_MUTANTS` fails a test | Only those bugs |
| The model proofs use the rules they claim | Removing each rule in `SPEC_MUTANTS` stops the named proof file compiling | Only those rules. Weak evidence: scripts can fail on form alone, and reordering the two `hostio` bounds checks, which changes nothing, also breaks `Theorems`. No mutant comes with a proof that the theorem is false of it |
| The same source works on other CompCert targets | `ci/run-all.sh` and `ci/run-rosetta.sh`: 6 Linux targets and `x86_64-macos` give the specification's answers, including 32-bit and big endian | Mostly under QEMU or Rosetta rather than real hardware, on the vectors tried. The C proofs were only checked for `aarch64-macos`, so nothing here is proved for those targets |
| Sizes above 32 bits | Sparse-memory vectors up to `2^64 - 1` | Accesses above 2^36 cannot be backed by real memory, so only their bounds checks are run |
| The loader agrees with the specification on hostile files | `tests/file.py`: valid, damaged and size-wrapping files, in the CompCert and sanitizer builds, against the extracted `parse` | Only the files tried, and the proof above is the stronger claim |
| The assembler encodes what it should | `tests/asm.py`, against an encoder written apart from it | It is not proved and does not need to be: a bug makes a wrong program, not an escape |
| `nf_check` catches overlapping regions | `tests/api_test.c` | Cannot tell whether a stated length is truthful, and it is not proved |

## Not established

- **A single theorem from source to machine code.** VST's whole-program soundness
  theorem needs a program with a `main`, and `nf_vm.c` is a library. Today the chain is
  `all_functions_correct` for the Clight, then CompCert's theorem for the compile. An
  embedder who verifies their `main` can join them. Nothing in this repository does.
- **Timing and speculation.** The theorems describe what instructions do, not how long
  they take or what the CPU does speculatively. Spectre-style attacks and timing channels
  are outside them, so two instances in one process could still leak secrets to each
  other. Separate processes are the mitigation today.
- **That your host loads a file correctly.** The loader's functions are proved, the steps
  between them are yours. `tools/nfrun.c` is not proved. In particular, the limits you pass
  to `nf_parse` decide how much a file can make you allocate.
- **The assembler and runner.** Both are tested only. The assembler is outside what you have
  to trust. The runner is an example host, and the same applies to it as to any host.
- **Host functions.** A capability is exactly as safe as the function behind it, and
  this is the likeliest place for a future CVE: a byte call can carry anything a plugin
  wants into a parser or a file path. The
  theorems show a program reaches only what it was granted, not that what you granted is
  safe. Instances sharing capabilities can communicate through the host, which may be
  what you want, and `non_interference` does not apply to them. It also fixes the
  schedule, so a scheduler that reacts to one instance while running another is outside it.
- **Whether the specification says what was meant.** Nothing proves the rules are the
  right rules. `Examples.v` and agreement with an independent C implementation are checks
  on this, not proofs of it.
- **Resource use by the VM itself. This is a known weakness in the model, to be fixed.** Fuel
  charges every instruction 1, so it bounds steps, not wall-clock time, and instructions that
  do very different amounts of work cost the same, including `fsqrt` and `fdiv` against `add`. Host calls are not bounded by it. `hostio`
  costs one unit of fuel for up to `2 * io_cap` bytes of copying, so keep `io_cap` small until
  [instruction costs](docs/design/instructions.md#fuel-costs) arrive. Those will make fuel
  fairer, not a bound on time. Stack use is not proved either.
- **Float results on real CPUs.** Float results on the Linux targets come from qemu's software
  float, not hardware. Only Apple Silicon and x86-64 through Rosetta ran real float instructions here.
- **Other targets.** The C proofs ran against one CompCert configuration, so a build for another target has CompCert's theorem for its compile, but no checked proof about the Clight for that target. Rerunning them needs VST built per target, and 32-bit targets may need proof changes.
- **Targets CompCert does not support**, including native Windows and WebAssembly. There
  the C proof still describes the source, but no verified compiler carries it down.

## A known CompCert defect on Apple Silicon

CompCert 3.18 can crash a correct program here, and upstream `master` has the same code.
In a function with stack arguments and a frame above 512 bytes, the prologue in
`aarch64/Asmexpand.ml` stores through `sp` between two adjustments while `sp` is not
16-byte aligned, and the CPU faults (`EXC_BAD_ACCESS`, on `stp x15, x30, [sp]`).
CompCert's semantics do not model `sp` alignment, so its proof does not exclude this. It
is a crash, not silently wrong code.

The VM cannot trigger it today: its largest frame is 112 bytes and it has no stack
arguments. `tests/stack_audit.py` checks the generated assembly on every test run, and
first confirms it flags a program known to fault. On macOS, `ccomp --version` reports
3.17 for this release, because upstream's `VERSION` file was not bumped: opam's package
version is the reliable one.

## CompCert's licence

CompCert's non-commercial licence covers educational, research and evaluation use.
Commercial use needs an agreement with AbsInt. Settle this before shipping anything
commercial built with it. nanoFahr's own licence, MIT, does not change that.
