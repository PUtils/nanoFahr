# nanoFahr

A small bytecode machine designed to be a sandbox, with its security properties
proved in [Rocq](https://rocq-prover.org/). It is the foundation for the Fahr
language and the ENOUGH! engine.

**Status: early.** The machine's security theorems are proved, and the C VM is proved
to implement the machine. [TRUST.md](TRUST.md) says exactly what that covers and what it
assumes, and there are real gaps: read it before relying on this.

## The machine

- 16 registers of 64 bits, and one fixed-size, bounds-checked block of memory.
- Code is separate from memory, and no instruction can read or write it.
- Defined by a total function: every state has one successor, arithmetic wraps, and
  bad bytecode traps, so there is no validator to trust.
- The host is reached only through capabilities granted before the program starts, and
  never receives a pointer into an instance's memory. Bytes cross through a buffer the
  VM copies to and from, as described in [the design](docs/design/host-data.md).
- Every instruction costs one unit of fuel, so every run ends.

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
| `fuel_decreases` | Every executed step burns exactly one unit of fuel |
| `termination` | Fuel bounds the length of every run |
| `initial_state_wf`, `step_preserves_wf`, `run_preserves_wf` | Registers stay in 64 bits and memory holds bytes, at all times |
| `decode_encode`, `encode_decode`, `encoding_unique`, `bytes_unique` | Every instruction has exactly one encoding |
| `imm_range` | An immediate built from bytes fits in 32 bits |
| `instance_frame` | Running one instance leaves the others untouched. Follows directly from the definition of `sys_step` |
| `non_interference` | If no other instance holds a capability, other instances cannot affect an instance |

The theorems are about safety, and would hold of a machine whose `add` subtracted.
[Examples.v](theories/Examples.v) pins down what each operation computes by running
the definition inside Rocq.

## The C VM

`all_functions_correct` in [Verif.v](theories/vst/Verif.v) covers all 32 functions in
[nf_vm.c](src/nf_vm.c), proved with [VST](https://vst.cs.princeton.edu/) against the
specification above. The main result is `step_spec` in
[VmStep.v](theories/vst/VmStep.v): on memory representing a `State`, `nf_step` is
memory-safe and leaves memory representing exactly what `Step.step` computes. The
definition of "representing" is [Rep.v](theories/vst/Rep.v), and it is the file to read
first when judging these proofs.

The C proofs rest on the axioms VST needs, which the model theorems do not, and on the
assumptions listed in [TRUST.md](TRUST.md).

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
| `src/` | The C VM and its startup check |
| `ref/` | Runs the specification, extracted to OCaml, as a test oracle |
| `tests/` | Conformance, multi-instance, API and mutation tests |
| `docs/roadmap.md` | Where this is going |

## Licence

MIT: see [LICENSE](LICENSE). CompCert, which builds the VM, has its own terms: see
[TRUST.md](TRUST.md).
