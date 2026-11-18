# nanoFahr

A small bytecode machine designed to be a sandbox, with its security properties
proved in [Rocq](https://rocq-prover.org/). It is the foundation for the Fahr
language and the ENOUGH! engine.

**Status: early.** The machine's security theorems are proved, and the C VM is proved
to implement the machine. [TRUST.md](TRUST.md) says exactly what that covers and what it
assumes, and there are real gaps: read it before relying on this.

The machine is being moved to HOL4, with a VM in Pancake compiled by CakeML, to replace
the C VM: see [below](#the-hol4-rewrite). Until that is finished, the Rocq specification
and the C VM are what this repository runs.

## The machine

- 16 registers of 64 bits, and one fixed-size, bounds-checked block of memory.
- Code is separate from memory, and no instruction can read or write it.
- Defined by a total function: every state has one successor, arithmetic wraps, and
  bad bytecode traps, so there is no validator to trust.
- The host is reached only through capabilities granted before the program starts, and
  never receives a pointer into an instance's memory. Bytes cross through a buffer the
  VM copies to and from, as described in [the design](docs/design/host-data.md).
- Every instruction costs at least one unit of fuel, so every run ends. Today each costs
  exactly 1, from a table in [Machine.v](theories/Machine.v).

Instructions are 8 bytes: `op a b c imm32`, little endian. Fields an instruction does
not use must be zero, which gives each instruction exactly one encoding. The
authoritative definition is [Machine.v](theories/Machine.v) and
[Step.v](theories/Step.v).

## What is proved

These are about the machine as defined in Rocq. Each theorem holds for every program,
including malformed ones, and `make check-axioms` confirms none of them rests on an axiom.

| Theorem | Statement |
|---|---|
| `memory_confinement` | A step never changes a byte outside the instance's memory |
| `read_confinement`, `run_read_confinement` | Nothing outside the block can affect a program, over a step or a whole run |
| `out_of_bounds_traps` | An out-of-bounds access traps, with registers, memory and the world unchanged |
| `pc_stays_in_code` | A machine still running has a pc inside the code. `jr` may still reach any instruction, so this is not control-flow integrity in the usual sense |
| `capability_safety` | The host's world changes only on a granted host call |
| `host_unreachable_without_capability`, `run_host_independent` | Without a granted call, the result does not depend on the host at all, which rules out reads |
| `granted_call_is_exact` | A granted call invokes exactly the capability named, with r1 and r2 |
| `ungranted_call_traps` | An ungranted call traps and changes nothing else |
| `hostio_exact`, `read_bytes_exact` | A byte call gives the host exactly the input range, and its only effects are `r0`, `r1`, the output range and the world |
| `hostio_denied`, `hostio_out_of_bounds`, `hostio_too_large` | A refused byte call traps before the host runs, with memory, registers and the world unchanged |
| `hostio_bad_host_writes_nothing` | A host claiming more than the limit traps, and writes nothing to the instance |
| `hostio_write_confined` | A byte call writes only the bytes it returned |
| `fuel_decreases`, `fuel_is_the_sum_of_costs` | Every executed step burns what its instruction costs, and a run's fuel use is the sum of those |
| `termination` | Fuel bounds the length of every run |
| `initial_state_wf`, `step_preserves_wf`, `run_preserves_wf` | Registers stay in 64 bits and memory holds bytes, at all times |
| `decode_encode`, `encode_decode`, `encoding_unique`, `bytes_unique` | Every instruction has exactly one encoding |
| `imm_range` | An immediate built from bytes fits in 32 bits |
| `instance_frame` | Running one instance leaves the others untouched. Follows directly from the definition of `sys_step` |
| `non_interference` | If no other instance holds a capability, other instances cannot affect an instance. `c_non_interference` states this for `nf_sys_run` in C |
| `parse_accepted` | An accepted file is within the host's limits, its sections fill it exactly, and its data fits in its memory |
| `parse_serialize`, `serialize_parse` | Writing a file and parsing it round-trips, and an accepted file has exactly one spelling, so a hash of it identifies its meaning |
| `grant_within_allowed`, `grant_only_requested`, `grant_refused` | A loaded program holds only what it requested and the host allowed, and a refusal names a capability that was not allowed |
| `loaded_code_exact`, `loaded_mem_exact`, `loaded_state_wf` | A loaded program has the file's code, and memory starts as its data then zeros |
| `loaded_modules` | A loaded program holds only modules the host offered |

The theorems are about safety, and would hold of a machine whose `add` subtracted.
[Examples.v](theories/Examples.v) pins down what each operation computes by running
the definition inside Rocq.

## The C VM

`all_functions_correct` in [Verif.v](theories/vst/Verif.v) covers all 64 functions in
[nf_vm.c](src/nf_vm.c), proved with [VST](https://vst.cs.princeton.edu/) against the
specification above. The main result is `step_spec` in
[VmStep.v](theories/vst/VmStep.v): on memory representing a `State`, `nf_step` is
memory-safe and leaves memory representing exactly what `Step.step` computes. The
definition of "representing" is [Rep.v](theories/vst/Rep.v), and it is the file to read
first when judging these proofs.

`all_file_functions_correct` in [FileLoad.v](theories/vst/FileLoad.v) does the same for all
7 functions in [nf_file.c](src/nf_file.c): on any bytes, `nf_parse` is memory-safe and gives
the answer `File.parse` gives. `loaded_prog_ok` in [LoadOk.v](theories/vst/LoadOk.v) shows
that what a file loads into meets the assumption the VM proofs start from.

The C proofs rest on the axioms VST needs, which the model theorems do not, and on the
assumptions listed in [TRUST.md](TRUST.md).

## The HOL4 rewrite

[`hol/`](hol/README.md) restates the machine in HOL4, with the security theorems, the
file format and loader, and `file_safety`: for every file the loader accepts, the program
holds only allowed capabilities, never writes outside its block, and stops within its
fuel. No cheat, oracle or axiom, which the build checks.

[`hol/vm/`](hol/vm/README.md) is the VM in Pancake. `vm_run_implements_run` proves its
main loop does exactly what the machine's `run` does, through a theorem for each opcode
and each illegal byte, floats in software against `binary_ieee` and host calls through
Pancake's foreign calls included. `vm_sys_run_correct` does the same for several
instances in one memory against `sys_run`, and carries `non_interference` to the Pancake.
`tests/system.py` runs against it. `nfrun_compiled_correct` carries the runner's theorem
to Arm64 machine code, compiled in the logic, through CakeML's compiler correctness.
Not done yet: retiring [nf_vm.c](src/nf_vm.c).

## Writing and running programs

```bash
build/nfas examples/sieve.nfahr -o sieve.nfb
```

```bash
build/nfrun --allow 1 sieve.nfb
```

This prints the primes below 100. Without `--allow 1` the file is refused before it starts.
[docs/assembly.md](docs/assembly.md) covers the assembly language and the `.nfb` format.

A file is untrusted input, so the loader is proved as well. Parsing treats any bytes
safely, code is not validated because bad bytecode traps, and a file can only request
capabilities.

## Using the C API

`nf_step` assumes code, memory, registers and the capability table do not overlap,
which the Rocq model gets for free. **That assumption is a security requirement**:
memory overlapping the capability table lets a program with no capabilities grant
itself one, and `tests/api_test.c` shows this happening. Follow the rules at the top
of [nf_vm.h](src/nf_vm.h) and call `nf_check` before running anything.

## Building

See [docs/setup.md](docs/setup.md) for the toolchain.

```bash
eval "$(opam env --switch=nanofahr-vst)"
```

```bash
make all
```

```bash
make mutation
```

`make all` checks every proof, builds everything in C with CompCert and runs the tests,
in a few minutes. `make mutation` plants bugs one at a time and requires each to be
caught, including by the proofs about the C, and takes much longer.

## Layout

| Path | Contents |
|---|---|
| `theories/` | The specification and the proofs about it |
| `theories/vst/` | The proofs about the C |
| `hol/` | The HOL4 rewrite: the machine, its proofs, and the VM in Pancake |
| `src/` | The C VM, its startup check and the file loader |
| `tools/` | The assembler and a small runner |
| `examples/` | Example programs |
| `ref/` | Runs the specification, extracted to OCaml, as a test oracle |
| `tests/` | Conformance, multi-instance, API, loader, assembler and mutation tests |
| `docs/roadmap.md` | Where this is going |

## Licence

MIT: see [LICENSE](LICENSE). CompCert, which builds the VM, has its own terms: see
[TRUST.md](TRUST.md).
