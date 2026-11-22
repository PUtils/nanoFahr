<h1><img src="../../docs/logo/nanofahr-mark.svg" alt="" height="32"> Trial: one instruction in Pancake, proved</h1>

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

## The loop: `loopTrialScript.sml`

The second trial is a machine with two instructions, `add` and `halt`, and fuel, specified as `Step.v` specifies the real one: fuel is
checked first, a bad pc traps after fuel is spent, and an `add` whose next pc is past the code still writes its register, then traps.
`run` steps until the machine stops, and is proved to terminate. The Pancake version is one `while` loop that fetches the instruction
word from code memory, decodes it and executes it.

- **`body_correct`:** one pass of the loop body, from a state Pancake's memory and locals represent, ends in a state that represents
  `step`'s result, in all 17 cases: out of fuel, a bad pc, `add` with and without a valid next pc, `halt`, and every illegal word.
- **`loop_correct`:** with clock for every step the machine can take, the whole loop ends in a state representing what `run` gives.
  Proved by induction on `run`, from `body_correct`.

Both have no oracle and no axiom, and the theory builds in about 19 seconds. Nine planted bugs were each caught: fuel not spent (planted
twice, the same bug in two spellings), running out one step early, a pc equal to the length allowed to run, the next pc not checked, a
trapping `add` not writing its register, `halt` reading the wrong register or ignoring a field, and an illegal word reported as a bad pc.

## What it showed

**Proving Pancake code works without a program logic.** `panSem`'s `evaluate` is a HOL function, so straight-line code is proved by
evaluating it symbolically, with a few lemmas about bits. That covers decoding and every instruction's body, and the loop is induction on
the specification's `run` with Pancake's clock as the bound. Neither trial needed more than CakeML provides.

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
$HOLDIR/bin/Holmake addTrialTheory loopTrialTheory
```

The versions are microFahr's pins: HOL4 `1fd05b5`, CakeML `v3479`.

`st` is a Pancake keyword, the store statement, so it cannot name a variable. The parser's error only names the line.
