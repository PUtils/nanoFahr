# Trial: one instruction in Pancake, proved

The first step of [the HOL4 rewrite](../../docs/design/hol4-rewrite.md): can a nanoFahr instruction be written in Pancake and proved
against a HOL4 specification, before the rest is written that way?

`addTrialScript.sml` holds:

- **A specification of `add`,** written for HOL4 with 64-bit words: the instruction word's fields, decoded as `Machine.v` decodes them, and
  what `add` does to the registers.
- **`add_step` in Pancake,** in its concrete syntax, parsed by CakeML's own Pancake parser inside the script, so the theorems are about
  the program the compiler gets.
- **`add_step_correct`:** on a memory holding the 16 registers, a valid `add` word returns 0 and leaves the registers as the specification
  says.
- **`add_step_refuses`:** any other word returns 1, with memory unchanged.

Both are proved against Pancake's semantics, `panSem`, with no oracle and no axiom, which the script checks. The theory builds in about
5 seconds. Seven bugs planted in the Pancake code each made a proof fail: the wrong destination, register 16 accepted, the immediate not
checked, a field masked too narrowly, subtracting, another opcode accepted, and reading the wrong register.

`cake --pancake --target=arm8` compiles the same source for Arm64. The release's default target is x86-64.

## What it showed

**Proving Pancake code works without a program logic.** `panSem`'s `evaluate` is a HOL function, so straight-line code is proved by
evaluating it symbolically, with a few lemmas about bits. That covers decoding and every instruction's body. The main loop needs induction
on Pancake's clock, which this trial did not reach.

**Missing from this Pancake, v3479:**

- **Division.** `Div` and `Mod` are commented out of Pancake's syntax, so `divu`, `remu`, `divs` and `rems` need a software loop of up to
  64 steps.
- **The high half of a multiply,** so `mulhu` is four 32-bit products.
- **Floats.** Pancake has none. Decided 2026-11-06: the `f64` module is software floats, proved against `binary_ieee`, rather than a
  trusted call to C.
- **Being called from C.** An exported function becomes a symbol with CakeML's calling convention. So the VM's loop is the Pancake
  program, and hosts are reached through its foreign calls, the opposite of how `nf_vm.c` is embedded today.

## Building

```bash
export HOLDIR=path/to/HOL CAKEMLDIR=path/to/cakeml
(cd $CAKEMLDIR/pancake/semantics && $HOLDIR/bin/Holmake panSemTheory)
(cd $CAKEMLDIR/pancake/parser && $HOLDIR/bin/Holmake)
$HOLDIR/bin/Holmake addTrialTheory
```

The versions are microFahr's pins: HOL4 `1fd05b5`, CakeML `v3479`.
