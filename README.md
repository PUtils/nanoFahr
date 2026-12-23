<h1><img src="docs/logo/nanofahr.svg" alt="nanoFahr" height="64"></h1>

> **Work in progress — not finished.** nanoFahr is under active development: the machine, its proofs, and the compilation to native code are still changing, there are real gaps (see [TRUST.md](TRUST.md)), and it is not ready for production use. It is public so the work can be followed and built on as it develops.

A small bytecode machine designed to be a sandbox, with its security properties proved in [HOL4](https://hol-theorem-prover.org/). It
is the foundation for the Fahr language and the ENOUGH! engine.

**Status: early.** The machine's security theorems are proved, the VM is written in [Pancake](https://cakeml.org/) and proved to
implement the machine, and the runner is carried to Arm64 machine code by CakeML's verified compiler. [TRUST.md](TRUST.md) says exactly
what that covers and what it assumes, and there are real gaps: read it before relying on this.

Until 2026-11-18 the machine was specified in Rocq and the VM was C, proved with VST and built with CompCert. That version is kept under
the tag `rocq-c-final`; [the rewrite's plan](docs/design/hol4-rewrite.md) says why it was replaced.

## The machine

- 16 registers of 64 bits, and one fixed-size, bounds-checked block of memory.
- Code is separate from memory, and no instruction can read or write it.
- Defined by a total function: every state has one successor, arithmetic wraps, and bad bytecode traps, so there is no validator to
  trust.
- The host is reached only through capabilities granted before the program starts, and never receives a pointer into an instance's
  memory. Bytes cross through a buffer the VM copies to and from, as described in [the design](docs/design/host-data.md).
- Every instruction costs at least one unit of fuel, so every run ends. Today each costs exactly 1.
- Floats are IEEE 754 binary64 and binary32, round to nearest even, with one canonical NaN, so every result is determined.

Instructions are 8 bytes: `op a b c imm32`, little endian. Fields an instruction does not use must be zero, which gives each
instruction exactly one encoding. The authoritative definition is [machineScript.sml](hol/machineScript.sml).

## What is proved

About the machine, for every program including malformed ones, any host, and any float functions. [hol/README.md](hol/README.md) has
the full list.

| Theorem | Statement |
|---|---|
| `memory_confinement` | A step never changes memory outside the instance's block |
| `read_confinement`, `run_read_confinement` | Memory outside the block cannot influence a program, over a step or a whole run |
| `out_of_bounds_traps` | An out-of-bounds access traps, with registers, memory and the world unchanged |
| `pc_stays_in_code` | A machine still running has a pc inside the code. `jr` may still reach any instruction, so this is not control-flow integrity in the usual sense |
| `capability_safety` | The host's world changes only on a granted host call |
| `host_unreachable_without_capability`, `run_host_independent` | Without a granted call, the result does not depend on the host at all |
| `granted_call_is_exact`, `ungranted_call_traps` | A granted call invokes exactly the capability named, with r1 and r2; an ungranted one traps and changes nothing else |
| `hostio_exact`, `hostio_denied`, `hostio_out_of_bounds`, `hostio_too_large`, `hostio_bad_host_writes_nothing` | A byte call gives the host exactly its input range and writes only what it returned; a refused one traps before the host runs; a host claiming too much writes nothing |
| `fuel_decreases`, `fuel_is_the_sum_of_costs`, `termination` | Every step burns what its instruction costs, and fuel bounds the length of every run |
| `encode_decode`, `decode_encode` | Every instruction has exactly one encoding |
| `instance_frame`, `non_interference` | A step of one instance leaves the others untouched; if no other instance holds a capability, nothing they hold or do can affect an instance |
| `parse_accepted`, `parse_serialize`, `serialize_parse` | An accepted file is within the host's limits, and has exactly one spelling |
| `grant_within_allowed`, `grant_only_requested`, `grant_refused` | A loaded program holds only what it requested and the host allowed |
| `file_safety` | For every file the loader accepts: only allowed capabilities, no write outside its block over a whole run, and it stops within its fuel |
| `ieee_ops_canonical` | No float operation leaves a NaN other than the canonical one |

No cheat, oracle or axiom: the build checks every theorem for them.

## The VM

[`hol/vm/`](hol/vm/README.md) is the VM in Pancake, with its proofs:

| Theorem | Statement |
|---|---|
| `vm_step_correct`, `vm_run_implements_run` | From memory representing a machine, `vm_step` and `vm_run` leave memory representing what `step` and `run` give, floats in software proved against IEEE 754 included, and write nothing else |
| `vm_sys_run_correct`, `vm_sys_non_interference` | Several instances in one memory run as `sys_run` says, and `non_interference` holds of the Pancake |
| `main_safe` | What the runner reports for a file is a refusal, or the end of a run that `file_safety` holds of |
| `nfrun_compiled_correct` | The runner's Arm64 machine code, computed in the logic by CakeML's backend, behaves as its Pancake `main` does, or stops early for lack of memory |

## Writing and running programs

```bash
make tools CAKE=path/to/cake-arm8-64
```

```bash
build/nfas examples/sieve.nfahr -o sieve.nfb
```

```bash
build/nfrun --allow 1 sieve.nfb
```

This prints the primes below 100. Without `--allow 1` the file is refused before it starts. [docs/assembly.md](docs/assembly.md) covers
the assembly language and the `.nfb` format. `build/nfrun` is the machine code `nfrun_compiled_correct` is about, linked with
[nfrt.c](hol/vm/rt/nfrt.c), which only moves bytes: reading the command line and the file, and the two hosts.

## Embedding the VM

```bash
make lib CAKE=path/to/cake-arm8-64
```

This builds `build/libnfvm.a`, with [nf_vm.h](hol/vm/rt/nf_vm.h). The VM can only reach its own memory, so instances live there:
`nf_new` lays one out apart from every other, and hands back pointers to its code, memory, registers and state to fill in. The caller
never gives the VM a pointer, so the overlap rules the C VM needed are gone. `nf_step` and `nf_sys_run` call `vm_step` and
`vm_sys_run`; `nf_run` calls `fast.pnk`'s `vm_prep` then `vm_fast`, the prepared interpreter, about 20 times faster than `vm_run`, which
`nf_run_slow` still calls. On Arm64, `nf_run_native` runs a function that [`nftr`](docs/design/translator.md) wrote from the program's
`.nfb`, 12 to 27 times faster again, and falls back to `nf_run` when the instance's code is not the code it was made from. TRUST.md
says what is proved about calling them from C, which is less than for the runner.

## Building

See [docs/setup.md](docs/setup.md) for HOL4, CakeML and `cake`, at the versions the proofs are checked with.

```bash
make proofs
```

```bash
make test CAKE=path/to/cake-arm8-64
```

`make proofs` checks every theory, a few hours the first time; use at most two jobs on a 16 GB machine. `make test` runs
[hol/vm/test/run.sh](hol/vm/test/run.sh): the VM on 20,571 conformance vectors, the runner on 12,037 whole files, several instances under
`tests/system.py`, the same through the C API, and the assembler with the compiled runner. The VM is compared with the HOL4 specification run as
a program ([hol/ref](hol/README.md#tested-against-the-rocq-machine)), whose every answer is checked against those of the retired Rocq
specification and C loader, recorded in [tests/golden](tests/golden.py) before they were removed.

**In a web page.** CakeML has no WebAssembly backend, so `make web` builds `build/web/nfweb.wasm` from [web/](web/README.md): the
retired C VM, compiled to WebAssembly. It is tested against the machine, not proved; `make web-test` runs the vectors and files on it,
and [TRUST.md](TRUST.md#what-a-web-page-has-and-does-not-have) says what that leaves. [webassembly.md](docs/design/webassembly.md)
gives the routes to a proved one.

**On Plan 9.** [plan9/](docs/plan9.md) builds the same C VM into `nfrun` with 9front's own compilers, for amd64 and arm64. It is tested,
not proved: on 9front, it gives the native build's end state on the benchmarks and the conformance vectors.

## Layout

| Path | Contents |
|---|---|
| `hol/` | The machine, its theorems, the file format and the float specification |
| `hol/vm/` | The VM and runner in Pancake, their proofs, and the compiled code in `compiled/` |
| `hol/vm/rt/` | The C each program needs: `nfrt.c` for the runner, `nf_vm.c` and `nf_vm.h` for embedding |
| `hol/gpu/` | FahrGPU, the second machine |
| `web/` | The VM for a web page, in C, tested and not proved |
| `plan9/` | That VM as a native Plan 9 program, `nfrun`, built by `mk` |
| `tools/` | The assembler |
| `examples/` | Example programs |
| `tests/` | Vector generators, the assembler's tests, and the recorded answers |
| `docs/roadmap.md` | Where this is going |

## Licence

MIT: see [LICENSE](LICENSE). HOL4 and CakeML are BSD 3-clause, and binaries built with CakeML include its runtime.
