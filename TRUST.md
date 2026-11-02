# What you are trusting

Read this before relying on nanoFahr. A proof is only as strong as the gap between
what it talks about and what actually runs.

## Established

| Claim | Evidence |
|---|---|
| The theorems in the README hold of the machine defined in `theories/` | Machine-checked by Rocq 9.2, no axioms (`make check-axioms`) |

## Evidence, not proof

| Claim | Evidence | Gap |
|---|---|---|
| The C VM behaves as the specification | Same final state on every generated program, in the CompCert build and a clang sanitizer build | Only shows agreement on the programs tried |
| The C VM has no undefined behaviour | CompCert's interpreter on a subset of those programs, with each memory block exactly its size, and clang's sanitizers on all of them | Same |
| The tests notice bugs | Each bug planted in `tests/mutation.py` fails a test | Only the bugs listed there. Sizes near 2^64 cannot be tested, because the harness has to allocate the memory; a bug that truncates a memory size to 32 bits would go unnoticed |
| The proofs use the rules they claim | Removing each rule listed in `tests/mutation.py` stops the named proof file compiling | Only those rules. It shows a proof used the rule, which is weaker than a theorem saying so |
| `nf_check` catches overlapping regions | `tests/api_test.c` | Cannot tell whether a stated length is truthful |

**The theorems do not yet apply to the running binary.** Closing that gap is the next
milestone. Until then, a C bug could break any theorem in practice.

## Trusted without evidence

| Component | Why it matters |
|---|---|
| Rocq's kernel | It checks the proofs |
| CompCert 3.17's semantics of C and of the target | The compiler proof is relative to them |
| CompCert's unverified parts | Preprocessing, type-checking and elaboration (about 10% of the compiler) |
| The system assembler and linker | They turn CompCert's assembly into the binary, on this platform as on every other |
| The C library | `nf_step` uses none, but the test programs do |
| The CPU and OS | Below the line this project draws |
| The host functions you provide | See below |

CompCert's proof also says little about a C program with undefined behaviour, so its
guarantee for the VM depends on the VM proof that does not exist yet.

The tests also rely on clang, OCaml, Python and Rocq's extraction. A mistake there can
only produce a wrong test result, never a wrong binary: everything in C that can reach
a build is compiled with CompCert.

## Not covered at all

- **The separation of code, memory, registers and the capability table in C.** The
  Rocq model has this by construction. In C it is a rule the caller must follow: see
  `nf_vm.h`. Breaking it breaks the sandbox.
- **Timing and speculation.** The theorems describe what instructions do, not how
  long they take or what the CPU does speculatively. Spectre-style attacks and
  timing channels are outside them, so two instances in one process could still
  leak secrets to each other. Separate processes are the mitigation today.
- **Host functions.** A capability is exactly as safe as the function behind it. The
  theorems show a program reaches only what it was granted, not that what you granted
  is safe. A host function that touches the program's memory or VM state breaks the
  rules in `nf_vm.h`.
- **Instances with capabilities.** `non_interference` requires that the other
  instances hold no capabilities. Two instances granted capabilities can communicate
  through the host, which may be what you want. It also fixes the schedule, so a
  scheduler that reacts to one instance while running another is outside it.
- **Multiple instances in C.** `instance_frame` and `non_interference` describe a
  system the C VM does not implement yet. Each `nf_state` is run on its own.
- **Whether the specification says what was meant.** Nothing proves the rules are the
  right rules. `Examples.v` and agreement with an independent C implementation are
  checks on this, not proofs of it.
- **Resource use by the VM itself.** Fuel bounds steps, not wall-clock time, and host
  calls are not bounded by it.
- **Targets CompCert does not support**, including native Windows and WebAssembly.

## Open question

During review, one test program built entirely with CompCert crashed with a bus error
on Apple Silicon, in a function that appeared to leave the stack pointer misaligned. It
was not reproduced: 52 follow-up builds across stack sizes and optimisation levels ran
correctly. The cause is unknown, so it stays listed here until it is explained.

## CompCert's licence

CompCert's non-commercial licence covers educational, research and evaluation use.
Commercial use needs an agreement with AbsInt. Settle this before shipping anything
commercial built with it.
