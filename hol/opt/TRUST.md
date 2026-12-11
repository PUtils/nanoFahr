# Trust basis of the bounded superoptimizer

This directory builds a bounded superoptimizer for the nanoFahr machine and,
for a found sequence, a theorem labelled **"locally optimal up to length K under
cost model M"**. This note states exactly what that theorem claims and what its
soundness rests on.

## The claim

For an instruction alphabet `A`, a length bound `K`, a set of output registers
`outs`, a cost model `cost : instr -> num`, a target block `tgt` and a found
block `found`, the theorem is `locally_optimal A K outs cost tgt found`, i.e.

1. `found` is one of the sequences over `A` of length at most `K`
   (`MEM found (enum A K)`);
2. `found` computes the same values as `tgt` on the output registers, **for every
   input register file** (`bequiv outs found tgt`); and
3. **no** sequence over `A` of length at most `K` that also computes `tgt` on the
   outputs is cheaper than `found` under `cost`.

"Cost model M" is the parameter `cost`; the worked theorems instantiate it to the
machine's own `cost` (flat 1 per instruction today, so cheapest == shortest for
now — but the statement and proof are correct for any `cost`, including the real
per-opcode values of roadmap item 7). "Length K" is the bound `K`. The claim is
**over the alphabet `A`**: optimality is relative to the explicit, finite set of
instructions `A` (with its finite register and immediate choices). This is the
honest reading of a bounded, exhaustive search — it is not a claim about all
conceivable instructions or all immediates.

## What the claim does NOT say

- Nothing about real-hardware speed. Fuel cost is an abstract model; only
  benchmarks show real time (see `docs/roadmap.md`).
- Nothing outside the pure register fragment (`Li`, `Mov`, `Ext`, `Alu`, `Sel`).
  Memory, control flow, host calls, float operations and traps are excluded by
  construction (`fragment`).
- Nothing about inputs restricted by a precondition — equivalence is over *all*
  register files. A precondition form is a possible later extension.

## Why `brun` is the real machine

`beval`/`brun` are defined with the machine's own `alu_eval`, `ext_eval`,
`set_reg` and `sw2sw`. `superoptScript.sml` proves the bridge theorems
`exec_fragment` and `step_fragment`: running a fragment instruction with the real
`machine$exec` / `machine$step` updates the registers by exactly `beval`, for
every float choice and every host, and changes neither memory nor the host world.
So a statement about `brun` is a statement about the actual machine.

## Trust basis

- **The theorem is checked by the HOL4 kernel.** The equivalence (conjunct 2) is
  a single universally quantified word identity discharged by bit-blasting. The
  optimality (conjunct 3) is proved by expanding the finite `enum A K` and, for
  each candidate, either comparing `block_cost` or evaluating a concrete witness
  input on which the candidate and the target disagree.
- **The search is untrusted.** Which sequence is `found`, and which input
  distinguishes each cheaper rival, is guidance — it may come from an external
  search. It is never trusted: the kernel re-checks the found sequence's
  equivalence over all inputs and re-evaluates every witness. A wrong guess makes
  the proof fail; it cannot make a false theorem pass.
- **No cheat, oracle or axiom.** The end of `superoptScript.sml` fails the build
  if any theorem in it carries an oracle tag (other than `DISK_THM`) or an axiom.

## Feasibility and honesty about scale

Conjunct 3 is proved by evaluating over `enum A K`, whose size grows as the
alphabet size to the power `K`. The worked examples use a small alphabet and
`K = 2` (tens of candidates). Larger alphabets or bounds are limited by what
`EVAL` can handle; this is a real limit of the exhaustive method and is not
hidden by the claim. The claim is always relative to the stated `A`, `K`, `cost`
and `outs`.
