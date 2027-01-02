<h1><img src="../docs/logo/nanofahr-mark.svg" alt="" height="32"> nanoFahr in HOL4</h1>

The [rewrite](../docs/design/hol4-rewrite.md) of nanoFahr: the machine, the VM and their proofs, in HOL4 and Pancake. It replaced the Rocq
and C version, which the tag `rocq-c-final` keeps; the Rocq files named below are there.

## What is here

| File | What it is |
|---|---|
| [`machineScript.sml`](machineScript.sml) | **The machine:** state, every instruction, decoding, fuel, traps, host calls and several instances. It means what `theories/Machine.v` and `theories/Step.v` mean |
| [`theoremsScript.sml`](theoremsScript.sml) | **The security theorems,** restating `theories/Theorems.v`: see below |
| [`isolationScript.sml`](isolationScript.sml) | **What a program can learn:** the host and memory outside its block, restating `theories/Isolation.v` |
| [`encodingScript.sml`](encodingScript.sml) | **The encoding is a bijection,** restating `theories/Encoding.v` |
| [`fileScript.sml`](fileScript.sml) | **The `.nfb` format and loader,** restating `theories/File.v` |
| [`floatSpecScript.sml`](floatSpecScript.sml) | **IEEE 754 as the machine's float functions,** from HOL4's `machine_ieee`, restating `theories/FloatSpec.v` without its axioms |
| [`floatRoundScript.sml`](floatRoundScript.sml), [`floatWordScript.sml`](floatWordScript.sml) | Rounding to nearest even and the word lemmas the float routines rest on |
| [`floatOpsScript.sml`](floatOpsScript.sml) | **The VM's software floats on words,** each proved equal to `ieee_ops` |
| [`endToEndScript.sml`](endToEndScript.sml) | **From a file to a finished run:** what holds of every file the loader accepts |
| [`threadsScript.sml`](threadsScript.sml) | **Threads:** instances on separate cores with channels, shared blocks and hand-over, and Kahn's rule for them: see below |
| [`checksScript.sml`](checksScript.sml) | Fails the build if any theorem rests on an oracle or axiom, or has a free variable named like a constant |
| [`ref/refProgScript.sml`](ref/refProgScript.sml) | The machine made into a program by CakeML's proof-producing translator, with a test harness around it |
| [`ref/oracle.py`](ref/oracle.py) | The reference as the tests' oracle, `ref/nf_ref` and `ref/file_ref`, each answer checked against `tests/golden` |
| [`ref/compare.py`](ref/compare.py) | Runs it on the conformance vectors and compares every final state with the Rocq machine's, as recorded in `tests/golden` |
| [`trial/`](trial/README.md) | The two Pancake trials: one instruction, then the main loop |
| [`vm/`](vm/README.md) | **The VM in Pancake,** proved to implement `run`: see its README for what that covers |
| [`gpu/`](gpu/README.md) | **FahrGPU,** the second machine: its definition, schedule independence and the channel |

## The machine

Written for HOL4, not translated from the Rocq files. Registers and memory hold words and bytes; addresses, the pc and lengths are natural
numbers, so nothing wraps by accident. The instructions, their encoding and the order of every check are the same as in `Step.v`, so
`mfc` and existing `.nfb` files are unaffected. The float functions are a parameter, as in Rocq: everything about the machine holds for any
choice of them.

## The security theorems

`theoremsScript.sml` proves, for every program including malformed ones, any float functions and any host:

| Theorem | What it says |
|---|---|
| `memory_confinement` | A step never changes memory outside the instance's block |
| `out_of_bounds_traps` | An access outside the block traps, and changes no register, no memory and not the world |
| `pc_stays_in_code` | A machine still running after a step has its pc inside the code |
| `capability_safety` | The world changes only through a host call whose capability is granted |
| `fuel_decreases` | An executed step costs exactly what its instruction costs, a trapping one included |
| `termination` | With fuel n, n + 1 steps always leave the machine stopped |
| `fuel_is_the_sum_of_costs` | What a run leaves is the starting fuel less what each step cost |
| `instance_frame` | A step of one instance leaves every other instance as it was |
| `no_caps_keeps_world` | A program with no capability cannot change the world |
| `non_interference` | If no other instance holds a capability, nothing they hold or do can affect instance i or the world, under any schedule |
| `step_pc_fuel` | A step moves the pc only to inside the code, and never adds fuel |

No cheat, oracle or axiom; the script checks this. It builds in about a second. Six bugs planted in `machineScript.sml` each broke
the theorem that guards against it: a store with no bounds check, a host call without its capability, a jump not checked, an instruction
that costs nothing, `hostio` writing past its limit, and a step of one instance touching another.

`isolationScript.sml` bounds what a program can learn, which is a separate claim from what it can change:

| Theorem | What it says |
|---|---|
| `host_unreachable_without_capability`, `run_host_independent` | Unless the instruction is a granted host call, swapping in any other host changes nothing |
| `granted_call_is_exact` | A granted word call gives the host exactly r1 and r2, and changes only r0, the pc and the world |
| `ungranted_call_traps`, `hostio_denied` | A call without its capability traps, and the host never runs |
| `hostio_exact` | A byte call that passes its checks gives the host exactly its input range, and writes only r0, r1, the output range and the world |
| `hostio_out_of_bounds`, `hostio_too_large` | A byte call with a range outside the block, or larger than allowed, traps before the host runs |
| `hostio_bad_host_writes_nothing` | A host that answers with more than it was allowed writes nothing at all |
| `read_confinement`, `run_read_confinement` | Memory outside the block cannot influence a program, even through what it reads |
| `module_off_traps`, `step_floats_unreachable` | Without the f64 module a float opcode traps, and no float function can affect anything |
| `v128_off_traps`, `run_vregs_unreachable`, `run_vregs_unchanged` | Without the v128 module a vector opcode traps, and the vector registers are neither read nor written |

`encodingScript.sml` proves `encode_decode` (whatever decodes is the only encoding of its instruction) and `decode_encode` (every
well-formed instruction decodes from its encoding). They go opcode by opcode: for a fixed opcode the decoder collapses to one branch at
once, which takes 17 seconds for all of them, where splitting its 45 conditions symbolically takes minutes.

`fileScript.sml` defines the file format and what a file loads into, and proves:

| Theorem | What it says |
|---|---|
| `parse_accepted` | An accepted file meets every limit, its data fits its memory, its length adds up exactly, its capabilities are strictly increasing, and it needs only modules the host offers |
| `parse_serialize` | Writing any valid image and reading it back gives the same image and capabilities |
| `serialize_parse` | Every accepted file is exactly the serialization of what was parsed from it, so nothing in a file is ignored |
| `grant_within_allowed`, `grant_only_requested`, `grant_refused` | A loaded program holds a capability only if it requested it and the host allowed it, and a refused grant names the capability |
| `loaded_code_exact`, `loaded_mem_exact`, `loaded_sizes`, `loaded_modules`, `loaded_data_inside` | The loaded program is the file's code, memory, sizes and modules, and nothing else |

Bytes are `word8` here, so the hypotheses Rocq needs that every element of a file is a byte go away. Seven bugs planted in the format each
broke a theorem: unsorted capabilities, data larger than memory, a module the host lacks, trailing bytes, data read from the wrong place,
a capability granted that was not requested, and `serialize` writing one field twice.

`floatSpecScript.sml` defines the machine's float functions from HOL4's `machine_ieee`, which is built on `binary_ieee` with no axioms, where
Rocq's `FloatSpec.v` rests on CompCert's floats and theirs. binary_ieee leaves the NaN an operation gives unspecified, so every NaN result
is replaced by one canonical NaN, which is what makes float results fully determined. Proved: the bit test used for that is exactly IEEE's
NaN in 64 and 32 bits (`nan64_bits`, `nan32_bits`); the machine's own NaN test in comparisons and `ftoi` is the same test
(`f_is_nan_ieee`); and no float function leaves a NaN other than the canonical one, with an f32 result's top half zero
(`ieee_ops_canonical`).

`endToEndScript.sml` proves `file_safety`: for every file the loader accepts and the host grants, under any host and float functions, its
program holds only capabilities the host allowed, never changes memory outside its block over a whole run, always stops within its fuel,
and, holding no capability, cannot be influenced by any host. The Pancake VM is proved to implement `run` for every program, its floats
software proved against `ieee_ops` ([`vm/`](vm/README.md)), and `main_safe` in `vm/nfrunSafeScript.sml` joins the runner to this,
so it covers the code that runs.

**`checksScript.sml` audits all 590 theorems** of these seven theories on every build. Besides oracles and axioms, it looks for a free
variable named like a constant: HOL4 reads a name it does not know as a variable, so a statement mentioning a constant whose theory is not
loaded is about an arbitrary function, and can be proved while meaning nothing. That happened once, `SORTED` in `parse_serialize` before
the sorting theory was loaded; it was caught while proving, and fixed.

The invariants of `Invariants.v` that registers hold 64 bits and memory holds bytes are the types here, so they need no proof.

Six more bugs were planted for these: `hostio` reading one byte past its range, a word call showing the host r3, a load reading past its
width, `halt` accepting a non-zero field, float opcodes allowed without the module, and a jump target off by one. Each broke a theorem,
the last two in the opcode-by-opcode encoding proof, at opcodes 1 and 48.

## Threads

`threadsScript.sml` models levels 1 to 3 of [threads](../docs/design/simd-and-threads.md#threads) on top of `step`, which it does not
change. A thread is an instance with its own program, state, memory, fuel and world. A thread operation is a `host` or `hostio`
instruction whose capability the embedder assigns to that operation, so there is no new opcode. A thread names what it makes, its
channels, blocks and children, from its own counter, as its own name followed by the count, so no two threads ever race for a name. A
channel is two halves, and only the thread holding an end writes its half. It proves, for any host, float functions and assignment:

- `tstep_commute`: steps of two different threads that can both move commute, and neither stops the other from moving.
- `kahn_determinism`: every schedule that reaches an ending reaches the same one, the same threads in the same states with the same
  messages. A receive waits until a message is there and nothing can ask whether one is, so which core was faster cannot show. An
  ending where some thread still waits is a deadlock, an ending of the whole system and not a hang.
- `unheld_stays_unheld` and `unheld_stays_unheld_run`: a shared block that no handle and no message still to be taken holds, and whose
  name no thread can still make, is never held again. So the last holder to let go of it may free it.
- `move_reads_undefined` and `move_poisons`: after a block is handed over, the bytes go in the message and every aligned word of the
  sender's copy reads as the Undefined word.
- `tstep_plain`: a thread that does no thread operation steps as the machine does.

No cheat, oracle or axiom; the script checks this for the theorems above. The runtime that does the same on real cores is
[`vm/rt/nf_threads.c`](vm/rt/nf_threads.c); [`vm/`](vm/README.md#threads) says how it relates to this model.

## Tested against the Rocq machine

`ref/` translates every function of `machineScript.sml` into CakeML. The translator takes few operations on words natively, so each one it
lacks (variable shifts, multiplication, signed comparison and division, sign extension, `quot` and `rem`, indexing a list) is defined from
the ones it has and **proved equal**, and the translator is given the rewritten equations. What runs is the specification, not a second
implementation of it.

**The translation has no precondition left.** The translator first reported 20 functions that held only under side conditions, from
operations such as dividing by `2 ** n` or taking `Num` of an integer. Each is proved always true in the script and recorded with
`update_precondition`; the harness's number parsers were made total so that theirs hold too. The build stops if `run_line`, which runs a
whole vector, still has one. `iquot` and `irem` keep theirs, a non-zero divisor, and are only reached past the machine's test for one.

The runner's floats are `floatSpecScript.sml`'s `ieee_ops`, all eight, and `test_fo_ieee` proves it. Add, subtract, multiply, divide
and square root are CakeML's own floats, whose semantics is the same `machine_ieee` functions. The three conversions CakeML lacks,
opcodes 105, 107 and 108, are `floatOpsScript.sml`'s word-level versions of `float.pnk`, each proved there to compute `ieee_ops`.

On the conformance vectors of `tests/conformance.py`, with its seed, the HOL4 machine and the OCaml extracted from `Step.v` agree on the
final state of **all 20,731 vectors**, float arithmetic, comparison and all conversions included. Every ending occurs among them:
halting, all seven traps and running out of fuel.

**The reference is the tests' oracle.** Besides vectors it has the retired oracles' other modes: `--sys` runs `tests/system.py`'s
systems with `sys_run`; `--file` gives `tests/file.py` what `parse` makes of a file; `--load` runs a file as `hol/vm/test/files.py`
expects, loaded with `parse`, `grant_ok` and `loaded_state` and run with `step`. Its program is `run_prog`, proved equal to
`loaded_prog`. [`vm/test/run.sh`](vm/test/run.sh) uses it through `ref/nf_ref` and `ref/file_ref`, which call
[`ref/oracle.py`](ref/oracle.py): it runs the reference and fails if the answer differs from the one `tests/golden` recorded for the
same input. An input with no recording, from a new or changed test, is answered by the reference alone. Every mode agrees with the
recordings byte for byte.

Float bugs planted in `floatSpecScript.sml`: a different canonical NaN breaks a proof, `canon64_nan`, before anything runs; subtraction
with its operands swapped, and square root replaced by division, are each caught by the comparison.

**CakeML's Arm64 backend in v3479 cannot run float arithmetic:** a program that reaches one exits with an error. The runner is built for
x86-64 to test floats, and runs on Apple Silicon under Rosetta. This bears on the implementation: the VM's floats are
software, proved against `binary_ieee`, which rules out relying on CakeML's floats on Arm64 in any case.

The comparison was checked by planting six bugs in `machineScript.sml`, rebuilding and comparing again. Five were caught: an arithmetic
shift filling with zeros, signed division rounding down, a bad jump moving the pc, `hostio` checking sizes before bounds, and `bnz`
inverted. The sixth cannot be: treating exactly -2^63 as a number gives `i2w (-2^63)`, which is the same word as Undefined, so the change
is invisible to the machine.

What is not covered yet:

- **What the agreement is.** The translated machine is proved equal to `machineScript.sml`; the comparison with Rocq is tested. No
  theorem can join the two provers, and the Rocq machine is retired: its answers are recorded in `tests/golden`.
- **The test harness** around the machine, reading lines, flattening states into vectors and printing them, is checked only by agreeing
  with the recorded answers.

## Building

The versions are microFahr's pins: HOL4 `1fd05b5`, CakeML `v3479`, and the `v3479` release of `cake`.

```bash
export HOLDIR=path/to/HOL CAKEMLDIR=path/to/cakeml
(cd ref && $HOLDIR/bin/Holmake refProgTheory)    # about 8 minutes, writes ref/nfhol_ref.sexp
(cd ref && cake --sexp=true --target=x64 < nfhol_ref.sexp > nfhol_ref_x64.S && cc -arch x86_64 -O2 -o nfhol_ref_x64 nfhol_ref_x64.S path/to/basis_ffi.c)
python3 ref/compare.py --ref ../tests/oracle/nf_ref --hol ref/nfhol_ref_x64
```
