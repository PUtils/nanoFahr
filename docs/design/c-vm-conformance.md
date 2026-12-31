<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> The C VM runners: tested, not proved</h1>

Two runners do not run the proved CakeML code, because CakeML has no backend for their target: the web page
([webassembly.md](webassembly.md), route (a)) and Plan 9 ([plan9.md](plan9.md)). Both run `web/nf_vm.c`, the C VM of the retired
Rocq version, which implements the same machine: `hol/machineScript.sml` has not changed since. This page says, for each, exactly
what is proved, what is only tested, and why — and how the testing is kept honest.

## What is proved, and what it is about

- **A proved web runner exists, and it is not this one.** [hol/wasm](../../hol/wasm/README.md) compiles the runner's Pancake to
  WebAssembly and proves `nfrun_file_correct`: the bytes of the `.wasm` file do what the runner does, against a WebAssembly
  semantics. That is route (d), a different module from `web/nf_vm.c`. A page built with `mfc --target web` loads it; `mfc --web c`
  loads the C VM below.
- **The machine the C VM implements is proved to stay in its sandbox.** `hol/endToEndScript.sml` proves `run_memory_confinement`
  and `file_safety`: a loaded program holds only capabilities the host allowed, never touches memory outside its block, stops within
  its fuel, and, holding no capability, cannot be influenced by any host. `hol/isolationScript.sml` proves the host is unreachable
  without a capability and that a granted call is exactly the one asked for. These are theorems about the machine `nf_vm.c` is tested
  to implement; they are **not** theorems about the C code.
- **The C code itself is not proved, and cannot be here.** It is hand-written C with no CakeML path and no C semantics in HOL4, so
  nothing in the logic relates `nf_vm.c` to `step`. The guarantee for these paths is the tested equivalence below: a bug in the C is
  a divergence from the proved specification, and the tests are what catch it. It rests on the C, on the compiler for the target, and
  on the engine the code runs under — tested, none proved. The browser's sandbox, or the operating system's, is around it.

## What is tested, and against what

The C VM is checked against two oracles:

- the **HOL4 reference**, `hol/ref`: `machineScript.sml` and `fileScript.sml` translated to CakeML by a proof-producing translator,
  whose answers `hol/ref/oracle.py` checks against the retired machine's recorded ones (`tests/golden.py`) — on the vectors and on
  whole files;
- the **proved Pancake VM**, `hol/vm/test/vmtest`, proved to implement `step` — on the vectors, when a build has it.

The vectors cover every opcode, every module, every ending, and the branch-free `sel` instruction; the whole-file runs cover the
loader as well, `sel` included. Agreement on both oracles is as tight as the tested equivalence gets without a proof of the C.

| Path | Driver | In the normal flow |
|---|---|---|
| **web**, native C VM | `web/test/run.sh --native` (cc only) | yes: `make test`, after `hol/vm/test/run.sh` builds the reference |
| **web**, the `.wasm` a page runs | `web/test/run.sh` (emscripten, node) | `make web-test` |
| **Plan 9** `nfrun` | `plan9/test/run.py` (9front under QEMU) | run with an image; see below |

Plan 9's `nfrun` is the same C, built by 9front's `6c`/`7c`. `plan9/test/run.py` checks the 9front build against the native build of
that C, and, when `NFHOL_REF` points at the reference, checks the native build against the reference on the same vectors — so the
chain Plan 9 == native == reference is covered in one run.

## One place the C loader is ahead of the spec

`web/`'s loader (`tools/nf_file.c`) reads version-2 files — the region section the `reverse{}` decrypting runtime needs — which
`hol/fileScript.sml` does not model yet: the file spec is version 1. So on a file that declares version 2 the two part ways, the C
loader reading on and the reference rejecting it as a bad version. That is the loader being ahead, not a conformance failure, and it
is where `reverse{}`'s own tests belong. Whole-file conformance of the C VM is therefore compared inside the spec's version
(`--max-file-version 1`); the instruction semantics, which is what `sel` and the rest exercise, are unaffected.

## The oracle must track the spec

Both oracles are rebuilt from current source. A reference older than an instruction does not run it: one built before `sel`, for
example, rejects opcode 40 and traps, which would otherwise read as a wall of differences blaming the implementation. The harnesses
guard against this — they probe the reference with `sel` and stop with a clear message to rebuild it (`hol/vm/test/run.sh` writes
`build/hol/nfhol_ref_x64`) rather than compare against a stale oracle. Keeping the C-VM conformance in `make test` is what keeps the
C and the specification from drifting apart unnoticed.
