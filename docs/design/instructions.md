<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> Instruction additions</h1>

**Status: the integer additions, the [fuel cost table](#fuel-costs), the module gate and the `f64`
module are implemented and proved, with `fsqrt` resting on one stated assumption. Exact rationals,
`Undefined` and compiling a module out of the binary are decided and not started.**

The machine began with 25 opcodes and no floating point, no 16- or 32-bit memory access and no signed
integer operations. Fahr's compiler should not be built on that, because a translator cannot win
the lost speed back. This adds 25 opcodes and no new state, so no isolation argument changes.

`bench/floats/run.sh` reproduces the float measurements, and `bench/run.sh` the software float
cost.

## What is added

| Family | Opcodes | Meaning |
|---|---|---|
| Narrow memory | 36 `load16`, 37 `load32`, 38 `store16`, 39 `store32` | Little endian, loads zero-extend, trap outside memory as `load8` does |
| Extension | 4 `sext8`, 5 `sext16`, 6 `sext32`, 7 `zext32` | `rA :=` the low bits of `rB`, extended |
| Signed | 28 `slt`, 29 `sra`, 30 `divs`, 31 `rems` | See below |
| Wide multiply | 80 `mulhu` | `rA :=` the high 64 bits of the unsigned product |
| Checked arithmetic | 81 `cadd`, 82 `csub`, 83 `cmul` | `rA :=` the result, or the reserved word -2^63 if an input already is it or the result does not fit. See [Integers](#integers) |
| Select | 40 `sel` | `rA := rC` if `rB` is not zero, else `rD`; the immediate names `rD` and must be below 16. Added later, for if-conversion: [decision 6](homomorphic.md#decisions) |
| Float arithmetic | 96 `fadd`, 97 `fsub`, 98 `fmul`, 99 `fdiv`, 104 `fsqrt` | IEEE 754 binary64, round to nearest, one canonical NaN |
| Float comparison | 100 `flt`, 101 `fle`, 102 `feq` | `rA :=` 1 or 0, false if either is a NaN |
| Float conversion | 105 `itof`, 106 `ftoi`, 107 `ftos`, 108 `stof` | Signed 64-bit to f64, f64 to signed 64-bit, f64 to f32, f32 to f64 |

**Signed division.** `divs` truncates toward zero and traps `DivZero` on zero, as `divu` does.
The most negative number divided by -1 gives itself, and `rems` gives 0, so no input is undefined.

**`ftoi`.** It truncates. A NaN gives 0, and anything out of range gives the nearest
representable value, so it never traps.

**Fuel.** Each costs 1, like everything else, until [the cost table](#fuel-costs) arrives. `fsqrt`
and `fdiv` take longer, but bounded.

### Floats live in the ordinary registers

A float is the 64 bits of its IEEE encoding, in the same 16 registers. An f32 is the low 32 bits,
with the top 32 zero on output and ignored on input, and its canonical NaN is `0x7FC00000`. `load64`, `store64` and `mov` already move
floats, and a host call can pass one in a register. Separate float registers would add state to
`State`, to `nf_state` and to every proof that mentions them, and buy nothing here.

`fneg` and `fabs` are not added: each is one `xor` or `and` with a sign-bit register.

### f32 has no arithmetic of its own

An f32 sum is `stof`, `stof`, `fadd`, `ftos`, and it gives exactly the f32 answer. binary64 has more
than twice the precision, which is the known condition for double rounding to be harmless. It was
also tested: 12 million add, subtract, multiply and divide cases, and `sqrt` on every f32 value,
about 2.1 billion, with no difference outside NaNs. That removes 5 opcodes and their proofs at the
cost of 3 extra instructions per operation, and a later `fadds` can be added if an engine shows it
matters.

### Left out, on purpose

| Not added | Why |
|---|---|
| `fmin`, `fmax`, `floor` | Short sequences for now |
| `fma` | Not every CPU has it, and a software one is slow |
| `sin`, `cos`, `exp`, `log` | **Never a host call to libm**, whose answers differ by platform. A Fahr library, in the sandbox, gives the same bits everywhere |
| `clz`, `ctz`, `popcnt`, rotate | Sequences exist, not counted here. Add them when a real program needs them |
| `addi`, compare-and-branch | Fusion and translation already remove these: see [speed](speed.md) |
| 32-bit arithmetic | `add` then `zext32`. The translator folds it |
| `li` of 64 bits | `li` and `load64` from the data section, 2 instructions |

An unknown opcode traps `Illegal`, so anything here can be added later without breaking a program.
That is why the list stops where it does. Nothing has shipped, so the `.nfb` version stays 1 for now.

## Measurements

**Software floats cost 58 to 69 instructions per operation.** `bench/programs/soft_add.nfahr` and
`soft_mul.nfahr` run on today's machine, and agreed with the hardware on 2 million cases each. They
average 57.9 and 69.4 instructions, with up to 152 for addition, whose normalising loop has no `clz`
to use. They cover only ordinary numbers with ordinary results and check for nothing else, so a
real routine costs more. At the prepared interpreter's 1.7 ns per instruction, that is about 100 to
120 ns per float operation. This figure is calculated, not timed.

**Results agree across targets once NaNs are canonical.** 3 million cases per operation, including
subnormals, infinities and NaNs, compared by hash, on the 6 Linux targets, CompCert and clang on
macOS, and clang under Rosetta:

| Operation | Raw bits | With one canonical NaN |
|---|---|---|
| `fadd`, `fsub`, `fmul`, `fdiv` | 5 different answers | All agree |
| f64 to f32 and back | 2 different answers | All agree |
| `sqrt` | Not compared raw | All agree (PowerPC with `-cpu g4`, see below) |
| Comparison, signed 64-bit to f64 | All agree | No NaN results |
| f64 to signed 64-bit, C cast | **`x86_32` disagrees** | No NaN results |
| f64 to signed 64-bit, integer definition below | All agree | No NaN results |

## Four things that would have gone wrong

**1. Importing CompCert's floats into the specification adds four axioms.** `Float.add` is built on
Flocq, which uses the real numbers, so a theorem that mentions it depends on classical axioms. Today
all the model theorems use none. So the model takes the float functions as a parameter:

```coq
Record FloatOps := { f_add : Z -> Z -> Z; f_sub : Z -> Z -> Z; (* ... *) }.
```

The security theorems then hold **for any float functions at all**, with no axioms, which is also
a stronger statement. It is true for a simple reason: whatever a float operation returns, `set_reg`
wraps it into a word that lands in a register. So a wrong float result can be a wrong answer, but
never an escape. A separate file instantiates the record with CompCert's floats, for the C proofs,
whose allowlist already contains all four axioms.

**2. `v != v` does not reliably detect a NaN.** Under clang -O2, on `__builtin_sqrt`, that test
did not fire when the input was a NaN, while -O0 and CompCert were correct. It showed up as 934
wrong results in 3 million. Detecting a NaN from the bits agreed across CompCert, clang -O2 and
clang -O0 on all 3 million, so the specification and the VM both use the bits:

```c
if ((r & 0x7FFFFFFFFFFFFFFFULL) > 0x7FF0000000000000ULL) { r = 0x7FF8000000000000ULL; }
```

**3. `ftoi` through a C cast is not portable.** Under `qemu-i386` it lost precision on 372,913 cases
of the 3 million tried. CompCert's 32-bit helper leaves the x87 precision at single, which
real hardware should ignore for this instruction, so this may be a qemu bug. It was not run on a
real 32-bit x86, so that is unresolved. It does not need resolving: `ftoi` and the three comparisons
are defined as integer operations on the bits, in the model and in C. Those agreed on every target,
matched the C cast everywhere but `x86_32`, matched C comparison everywhere, and need no float axioms.

**4. `fsqrt` is not an instruction on every CPU.** CompCert emits the hardware instruction, and it
faults on `qemu-ppc`'s default CPU and on e500mc, while the G4 model runs it and agrees with everyone.
A VM for a CPU without it needs a software `fsqrt` in C, tested against the same vectors.

## What was already tried in a proof

`bench/floats/proof/` is a finished VST proof of `nf_fadd` against the specification below, in the C
subset the VM already uses:

```coq
Definition fadd_bits (x y : int64) : int64 :=
  canonical (Float.to_bits (Float.add (Float.of_bits x) (Float.of_bits y))).
```

It goes through a `union` with VST's support for reinterpreting a stored number, and uses exactly the 6
axioms already allowed for the C proofs. That is one operation on `aarch64-macos`, and not the rest.
The other float arithmetic should have the same shape.

**`fsqrt` is the exception.** It needs `__builtin_fsqrt`, which CompCert defines as `Float.sqrt`, but
VST will not give an inlined builtin a real specification. So the builtin is one line in `src/nf_sqrt.c`,
called as an ordinary external function, and `all_functions_correct` takes its behaviour as a hypothesis.
That is one more thing to trust, for this one operation's answer and not for isolation. It adds no axiom.

**`itof` is built from two halves.** VST's type checker refuses a cast from 64 bits to double, so `itof` is
`(double)hi * 2^32 + (double)lo`. CompCert's `of_long_decomp` proves that equal to the rounded value: the
multiply is exact, so the only rounding is in the add.

**The extracted specification can stay the test oracle.** Extracting CompCert's floats to OCaml
works, and it agreed with the hardware on all 60,000 cases for all 5 operations, at about 56 µs each.
That is an independent check, because Flocq's arithmetic is not the CPU's.

## A new rule for hosts

CompCert's float model assumes the default floating point environment, and a host can change it: a
game engine or an audio thread might turn on flush-to-zero, change the rounding mode, or enable float
traps. Then `fadd` no longer matches the specification, and results differ between machines. This
cannot break isolation, for the reason in item 1. `nf_vm.h` gains rule 7:

> 7. The floating point environment must be the default whenever `nf_step` runs: round to nearest, no
>    flush-to-zero, no float traps.

`nf_check` can test for this at load time as a defensive check, but it cannot see a later change.

A build with another compiler also needs `-ffp-contract=off` and no fast-math flags. CompCert does
neither of those things, and the conformance vectors would catch a build that does.

## What changes

| Layer | Change |
|---|---|
| `Machine.v` | New constructors, opcodes and `decode` cases. `width` gains `W16`, `W32` |
| `Step.v` | `exec` cases, and the `FloatOps` parameter on the semantics |
| Theorems | Statements stay the same, now for any `FloatOps` |
| New `theories/FloatSpec.v` | CompCert's floats as a `FloatOps`, with a theorem that no result is a non-canonical NaN |
| `nf_vm.c` | One function per family. `mulhu` is four 32 by 32 products, as C here has no 128-bit type |
| C proofs | One case per family where the width or operator is generic, one lemma per operation |
| `nfas`, `docs/assembly.md`, oracle, vectors | New instructions and their edge cases |
| `tests/mutation.py` | A behavioural twin for each new planted bug |
| `ci/` | Float vectors on every target, PowerPC run as `-cpu g4` |

The opcode count doubles, so the proof grows. How much is **not estimated**. It should be less than
double, because most new opcodes join a family that shares one function and one proof.

## Order

1. **Integer additions:** narrow memory, extension, signed, `mulhu`. Done.
2. **Module support and the cost table,** with every existing instruction costing 1 and in the
   core, so no program's behaviour changes. Done.
3. **`FloatOps` in the model,** with all the theorems restated and still axiom-free. Done.
4. **The `f64` module in C,** with `fsqrt` on one stated assumption. Done.
5. **The `q64` module,** limbs first, then `gcd`, then the operations.
6. **`nf_prepare` and `nf_run`,** from [the speed design](speed.md), with the new instructions in.

## A second kind of number

IEEE floats round, so comparing computed values needs an epsilon. No number type can be fixed-size,
always give an answer and always be exact, so each has to give one of those up:

| | `f64` | `q64`, an exact rational |
|---|---|---|
| A value is | 64 bits, rounded | A numerator and a denominator, never rounded |
| `0.1 + 0.2 == 0.3` | False | True |
| Gives up | Exactness | Range: a result that does not fit is `Undefined` |
| `sqrt(2)`, `sin` | An approximation | Not representable, so not offered |
| For | Physics, rendering, anything continuous | Money, game rules, ratios, tile and grid logic |

So the epsilon goes away for what is computed in rationals, and only there: `sqrt(2)` has no exact
fraction in any width.

### Modules

The machine is a core and optional modules, all of them part of nanoFahr. A program without floats
runs with no float code reachable.

| Module | Contains |
|---|---|
| Core, always on | Everything that exists today |
| `f64` | The float instructions above |
| `q64` | The rational instructions below |

**The machine enforces this, not the compiler.** A compiler can be wrong or malicious, so its check
that a program uses floats is only a convenience. The rule that matters exists already: an opcode the
machine does not recognise traps `Illegal`. With a module off, its opcodes trap, so a file that lies
about what it needs gains nothing.

- **Declaring:** the `.nfb` header lists the modules a file needs, as it lists capabilities, so a host
  can refuse it up front with a clear message. Nothing has shipped, so the version can stay 1.
- **Off per program:** the code is present and proved unreachable, per instance, so instances with
  different modules can share a host.
- **Compiled out:** the code is gone from the binary. This also serves a CPU where `fsqrt` faults
  today, which can then omit `f64` and trap `Illegal` instead.
- **Proofs:** the security theorems hold for every set of modules. Each module has its own proof, and
  each build a small dispatcher proof, so the work grows by modules and not by combinations.

The total proof work does not shrink. What shrinks is what one program depends on. This replaces
the roadmap's "one instruction set and no subset profiles".

### Rational instructions

A value takes a register pair, an even register and the odd one after it: `r(N)` is the signed
numerator and `r(N+1)` the unsigned denominator. An odd register operand traps `Illegal`. Canonical
means lowest terms, a positive denominator, zero as 0/1, and no numerator of -2^63, so negating never
overflows. There is no new state.

| Opcode | Meaning |
|---|---|
| 112 `qadd`, 113 `qsub`, 114 `qmul`, 115 `qdiv` | Exact result in lowest terms, or `Undefined` |
| 116 `qlt`, 117 `qle`, 118 `qeq` | `rA :=` 1, 0, or 2 if either input is `Undefined` |
| 119 `qnorm` | Reduces a numerator and denominator into a canonical value |
| 120 `qround` | The closest fraction with a denominator up to `rC`. **Rounds**, on request only |

**`qround` is the one inexact instruction, and only a program that names it gets rounding.** It is
what lets a loop with drag run forever, and its results are no longer exact. A tie rounds to the
fraction whose numerator is even, as `f64`'s round-to-nearest ties to even.

**Non-canonical inputs.** A program can write 2/4 into a register pair. Checking every input would
cost a `gcd` per operand. So only denominator 0 and numerator -2^63 are checked, and every input has
a defined result, specified by the algorithm itself. The exactness theorem is for canonical inputs,
and `qeq` on values that have not been through `qnorm` may say false for equal numbers.

### Undefined

`Undefined` is not undefined behaviour. It is one well-defined value that says what went wrong.
A canonical rational never has denominator 0, so that pattern is free, and the numerator holds the
reason:

| Numerator | Reason |
|---|---|
| 1 | Overflow: the exact result does not fit |
| 2 | Division by zero |
| 3 | Invalid input |

- **It spreads.** Arithmetic on `Undefined` gives `Undefined` with the first reason, reading the left
  operand first, so it cannot pass for a number.
- **Comparison has three answers.** NaN's flaw is that comparing with it quietly says false. `qlt`
  and friends return 2 instead, and the Fahr compiler refuses code that does not handle it. `bnz`
  treats 2 as true, so in hand-written assembly this is the programmer's job.
- **It replaces the trap for rationals.** `qdiv` by zero gives reason 2 and does not stop the program.
- **`f64` keeps its one canonical NaN,** as decided: IEEE says what a NaN is, and hardware disagrees
  about payloads.

The machine guarantees the value is defined and carries its reason. Making the programmer deal with
it is Fahr's job, because the machine cannot see intent.

### Integers

Machine integers have no undefined behaviour today: `add` wraps, `divu` by zero traps, `divs` of the
most negative number by -1 is defined, and VST proves the C reaches no undefined behaviour. Silent
wrapping is still a mistake waiting to happen, so Fahr's ordinary integers should detect it and give
`Undefined` as well.

The problem is space: every 64-bit pattern is already a number, so there is no free pattern as there is in a
rational. **So signed integers give one up, as floats do for NaN:** -2^63 is `Undefined`, which also leaves a
symmetric range, so negating never overflows.

`cadd`, `csub` and `cmul` work as NaN does. Each gives the result, or `Undefined` if either input already is it or the
result does not fit, so it spreads by itself and is tested once, where the value is used. Plain `add`, `sub` and `mul`
keep wrapping, for hashes, addresses and cryptography, and that stays available in Fahr as an explicit type.

A reserved word holds one reason, not three: it says only that something went wrong. An earlier version had `ovadd`,
a pure overflow test, but it let `Undefined + 1` become a number, and so needed about 11 instructions for a correct
checked add, against 1 here. These are for 64 bits. Narrower widths are not designed yet.

### Width

Width is the real limit of rationals, and going wider only buys a little time, because bits grow with
every step. `bench/floats/rational_growth.py`, bits in the larger of numerator and denominator:

| Loop | Passes 64 bits | Passes 128 bits | Size at the end |
|---|---|---|---|
| Ledger in cents, 1,000,000 entries | Never | Never | 22 |
| Ball without drag, 3,600 steps | Never | Never | 18 |
| Rotation by the 3-4-5 fraction, 1,000 steps | Step 28 | Step 56 | 2,322 |
| Sum of 1/k, 2,000 steps | Step 47 | Step 89 | 2,879 |
| Ball with drag, 600 steps | Step 8 | Step 18 | 4,005 |
| Compound interest, 1,000 steps | Step 6 | Step 12 | 10,967 |

So `q64` is for values that stay small, and `Undefined` says when one did not. Loops that keep
multiplying by a fraction need `qround`, or `f64`.

**The width is a parameter in the specification,** so a wider module could come later as a new module
with new opcodes. Programs on `q64` keep their overflow behaviour. For sizes limited only by memory,
a later module could use resumable instructions: each does a bounded slice of work per step and keeps
its progress in registers, so fuel stays accurate. That is an idea only, not tried.

### Four 32-bit limbs

Intermediate results are four `uint32_t`, not a 128-bit type. CompCert has no 128-bit integer, nor do
32-bit targets, and `mulhu` already works this way. The answer does not depend on the target, since
the specification is over mathematical integers. The limb lemmas mention no pointers, so they should
carry over to a 32-bit proof, but the rest of the proof still assumes 64-bit pointers, so **this
alone does not make any 32-bit target proved.** It helps less with `gcd` and division, which remain
loops to prove.

**Most operations do not need all of it.** `bench/floats/rational_limbs.py` ran 2 million random
pairs through the shape below, checked against exact arithmetic:

- **`qmul`:** divide `gcd(a,d)` and `gcd(c,b)` out first, and the product is already in lowest terms in
  all 2 million. If it fits it is the answer, and if it does not the result is `Undefined`, so no
  128-bit division is needed.
- **`qadd`, coprime denominators:** 1,309,945 of the 2 million, on this input mix. The result needs no
  reducing, so only the cross products and their sum need limbs, with no division.
- **`qadd`, otherwise:** the intermediate can exceed 64 bits while the answer still fits, which
  happened 732 times. It reached 126 bits here and cannot pass 128, so four limbs are enough. Only
  this case needs a 128-by-64 remainder and division, and a shift-and-subtract loop is enough, since
  it is simpler to prove and rare on this mix. Real programs may have a different mix.

So the proof splits into 32-bit limb lemmas, a `gcd` (Euclid, at most about 93 steps on 64 bits), one
128-by-64 division, and the operations on top. Its size is still **not estimated**.

### Fuel costs

**This is a known weakness in the model.** The table exists, but every instruction in it still costs
1, so fuel bounds how many steps run and says little about time: `qadd` would take far longer than `add` for the same charge, as
`fsqrt`, `fdiv` and `hostio` do. It is recorded in `TRUST.md`, and this is the plan to fix it.

- **Cost per opcode.** The model gets a `cost : instr -> Z`, at least 1 for everything, and an
  opcode says enough to look it up. A disassembler can compute a program's static costs from the same
  table, but cannot enforce them, since it is one more untrusted tool.
- **Worst case.** `qadd` is charged its worst case rather than the steps its `gcd` took, because that is
  simpler and an input cannot change the price.
- **Checked first.** With too little fuel, the instruction does not run, so a program stops at the
  same instruction on every platform.
- **Blocks.** `nf_prepare` adds up each block's costs when it prepares, proved to match running one
  step at a time.
- **Abstract units.** Costs are a table, not time on one CPU, or results would differ across machines.
  The values should come from measuring worst cases on the slowest target, and are not chosen yet.

`fuel_decreases` is restated in terms of `cost`, and `termination` should carry over, since every cost
is at least 1. This does not make fuel a bound on wall-clock time, and host calls stay outside it.

## Not established

- **`q64`:** nothing is built. The growth figures are from Python's exact fractions on loops written
  for this, and no timing or real workload exists. Its speed against `f64` is unmeasured.
- **Real CPUs.** Five of the targets were run under qemu, so their float results come from qemu's
  software float rather than hardware. Real float hardware was exercised only on Apple Silicon, and
  x86-64 through Rosetta's translation.
- **Cygwin, BSD, `rv32`, `armeb` and bare metal:** not run.
- **Speed of the new instructions:** not measured, and nothing here shows what a real engine would
  gain. A workload needs Fahr or more hand-written assembly.
- **Fahr's needs.** This list comes from what programs generally need, not from a compiler.

## Decisions

All decided:

1. **Modules:** a core plus `f64` and `q64`, enforced by `Illegal` and declared in the header, which
   replaces "no subset profiles".
2. **`q64` as instructions,** in a module, rather than a sandbox library. A library would add no proof
   to the machine, but stays unproved until Fahr has its tools, and sizes can grow in a library.
3. **`Undefined`** as above, with three-valued comparison and no trap on rationals.
4. **Checked integers in Fahr's types,** with the core still wrapping.
5. **`qround` included,** as the one instruction that rounds. Without it, `q64` cannot run a loop like
   the drag one past a few steps.
6. **The cost table** before any further instruction, charging worst cases.

7. **Floats are instructions,** rather than a host capability or software. Recommended: software
   costs at least 58 instructions per operation, and a host call brings back libm's differences.
8. **One register file,** with floats as raw bits. Recommended above.
9. **No f32 arithmetic instructions.** Recommended, unless the engine's hot paths turn out to
   be f32. Then they cost 4 instructions rather than 1, and that case would need measuring.
10. **`fsqrt` as an instruction,** with one trusted specification. The alternative is a Fahr library
   routine, which needs no trusted specification but costs far more per call.
11. **`mulhu` now.** Recommended: about 30 instructions as a sequence, as in `soft_mul.nfahr`, and
   fixed-point arithmetic and big numbers need it.
