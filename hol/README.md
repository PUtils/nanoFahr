# nanoFahr in HOL4

The [rewrite](../docs/design/hol4-rewrite.md) of nanoFahr: the machine, and later the VM and its proofs, in HOL4 and Pancake. Until it is
finished, the Rocq and C version in `theories/` and `src/` is still the one that runs.

## What is here

| File | What it is |
|---|---|
| [`machineScript.sml`](machineScript.sml) | **The machine:** state, every instruction, decoding, fuel, traps, host calls and several instances. It means what `theories/Machine.v` and `theories/Step.v` mean |
| [`theoremsScript.sml`](theoremsScript.sml) | **The security theorems,** restating `theories/Theorems.v`: see below |
| [`ref/refProgScript.sml`](ref/refProgScript.sml) | The machine made into a program by CakeML's proof-producing translator, with a test harness around it |
| [`ref/compare.py`](ref/compare.py) | Runs it and the Rocq machine on the conformance vectors and compares every final state |
| [`trial/`](trial/README.md) | The two Pancake trials: one instruction, then the main loop |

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

No cheat, oracle or axiom; the script checks this. It builds in about a second. Six bugs planted in `machineScript.sml` each broke
the theorem that guards against it: a store with no bounds check, a host call without its capability, a jump not checked, an instruction
that costs nothing, `hostio` writing past its limit, and a step of one instance touching another.

Still to restate from Rocq: the isolation theorems of `Isolation.v` (what a host call can see and write), the invariants of
`Invariants.v`, and the encoding being unambiguous (`Encoding.v`).

## Tested against the Rocq machine

`ref/` translates every function of `machineScript.sml` into CakeML. The translator takes few operations on words natively, so each one it
lacks (variable shifts, multiplication, signed comparison and division, sign extension, `quot` and `rem`, indexing a list) is defined from
the ones it has and **proved equal**, and the translator is given the rewritten equations. What runs is the specification, not a second
implementation of it.

On the conformance vectors of `tests/conformance.py`, with its seed, the HOL4 machine and the OCaml extracted from `Step.v` agree on the
final state of all 9,189 vectors that use no float instruction. Every ending occurs among them: halting, all seven traps and running out of
fuel. The 10,084 vectors with float instructions are left out until the software floats exist.

The comparison was checked by planting six bugs in `machineScript.sml`, rebuilding and comparing again. Five were caught: an arithmetic
shift filling with zeros, signed division rounding down, a bad jump moving the pc, `hostio` checking sizes before bounds, and `bnz`
inverted. The sixth cannot be: treating exactly -2^63 as a number gives `i2w (-2^63)`, which is the same word as Undefined, so the change
is invisible to the machine.

What is not covered yet:

- **The translator's preconditions.** It reports that 20 functions, `step` among them, hold only under side conditions, from operations
  such as dividing by `2 ** n` or taking `Num` of an integer. They have to be proved always true for the translated code to be covered by the translator's theorem. Until then the
  agreement is tested, not proved.
- **The test harness** around the machine, reading vectors and printing states, is checked only by agreeing with the other runners.
- **Several instances and the file loader** have their own vectors, `tests/system.py` and `tests/file.py`, not run here yet.

## Building

The versions are microFahr's pins: HOL4 `1fd05b5`, CakeML `v3479`, and the `v3479` release of `cake`.

```bash
export HOLDIR=path/to/HOL CAKEMLDIR=path/to/cakeml
(cd ref && $HOLDIR/bin/Holmake refProgTheory)    # about 6 minutes, writes ref/nfhol_ref.sexp
(cd ref && cake --sexp=true --target=arm8 < nfhol_ref.sexp > nfhol_ref.S && cc -O2 -o nfhol_ref nfhol_ref.S path/to/basis_ffi.c)
python3 ref/compare.py --ref ../build/nf_ref --hol ref/nfhol_ref
```
