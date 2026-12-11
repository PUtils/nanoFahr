# Bounded superoptimizer (`hol/opt/`)

A bounded, exhaustive superoptimizer for the nanoFahr machine: given a target
behaviour and a length bound `K`, it searches short straight-line sequences over
a finite instruction alphabet and returns a cheapest one that computes the same
thing — with a HOL4 theorem of **equivalence** and **local optimality**, no cheat
or axiom. This is roadmap §2 Costs, "exhaustive search for the shortest sequence,
up to a stated length, for small hot paths", with the label *"locally optimal up
to length K under cost model M"*.

Read [`TRUST.md`](TRUST.md) for exactly what the optimality theorem claims and
what it rests on.

## What is here

| Name | What it is |
|---|---|
| `fragment`, `beval`, `brun` | The pure register fragment (`Li`, `Mov`, `Ext`, `Alu`, `Sel`) and its straight-line semantics, built from the machine's own `alu_eval`/`ext_eval`/`set_reg` |
| `exec_fragment`, `step_fragment` | **Bridge:** running a fragment instruction with the real `machine$exec`/`step` updates the registers by exactly `beval`, for any float functions and host, changing neither memory nor the world |
| `bequiv` | Observational equivalence on chosen output registers, universal over all inputs; with `bequiv_refl`/`sym`/`trans` |
| `block_cost`, `enum`, `locally_optimal` | Block cost under a parameter cost model, the finite enumeration of sequences up to length `K` over an alphabet, and the optimality predicate |
| `enum_length`, `enum_alphabet` | The search space is exactly bounded sequences over the alphabet |
| `locally_optimal_tac` | **The tool:** a reusable certificate tactic that proves a concrete `locally_optimal` goal from an equivalence theorem and a list of witness inputs |
| `ex1_*`, `ex2_*` | Two worked examples on small hot paths |

## The cost model is a parameter

`block_cost` and `locally_optimal` take `cost : instr -> num`. Nothing is
hardcoded to "fewest instructions". Today `machine$cost` is a flat 1, so cheapest
coincides with shortest; when roadmap item 7 gives instructions real per-opcode
costs, the tool and its theorems stay correct unchanged.

## Worked examples

- **Example 1** — the naive `r0 := r1 << 1` (load the immediate `1`, then shift;
  cost 2) is beaten by `r0 := r1 + r1` (cost 1). `ex1_equiv` proves the two agree
  on `r0` for every `r1` (by bit-blasting `r1 + r1 = r1 << 1`); `ex1_optimal`
  proves no sequence over the alphabet of length <= 2 that also computes the
  target is cheaper.
- **Example 2** — `r0 := r1 << 2` (= `r1 * 4`). No single alphabet instruction
  computes `r1 * 4` on all inputs, so the found two-instruction block is optimal
  and the certificate exhaustively rejects every cheaper (length <= 1) rival by a
  concrete distinguishing input.

## Using the tool

```
Theorem my_optimal:
  locally_optimal MY_ALPHA K [outputs] cost MY_TGT MY_FOUND
Proof
  locally_optimal_tac my_equiv [`witness_1`; `witness_2`; ...]
QED
```

Supply `my_equiv : bequiv [outputs] MY_FOUND MY_TGT` (usually `rw[...] >>
BBLAST_TAC`) and, for the candidates cheaper than `MY_FOUND`, enough witness
register-files that one of them distinguishes each cheaper rival from the target.
The tactic enumerates the search space by `EVAL`, settles every no-cheaper
candidate by cost, and re-checks each witness in the kernel — so wrong witnesses
only make the proof fail, never make a false theorem pass. See `TRUST.md`.

## Building

```
HOLDIR=.../proof-tools/pinned/HOL $HOLDIR/bin/Holmake --heap-size=4000 -j1 superoptTheory
```

Depends only on `machineTheory` and `theoremsTheory` (the parent `hol/`). Touches
nothing in `hol/tr/*` and does not change `opcode_cost`.
