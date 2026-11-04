# Instruction additions

**Status: approved. The integer additions (narrow memory, extension, signed, `mulhu`) are
implemented and proved. The floats are not started.**

The machine has 25 opcodes and no floating point, no 16- or 32-bit memory access and no signed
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
| Float arithmetic | 96 `fadd`, 97 `fsub`, 98 `fmul`, 99 `fdiv`, 104 `fsqrt` | IEEE 754 binary64, round to nearest, one canonical NaN |
| Float comparison | 100 `flt`, 101 `fle`, 102 `feq` | `rA :=` 1 or 0, false if either is a NaN |
| Float conversion | 105 `itof`, 106 `ftoi`, 107 `ftos`, 108 `stof` | Signed 64-bit to f64, f64 to signed 64-bit, f64 to f32, f32 to f64 |

**Signed division.** `divs` truncates toward zero and traps `DivZero` on zero, as `divu` does.
The most negative number divided by -1 gives itself, and `rems` gives 0, so no input is undefined.

**`ftoi`.** It truncates. A NaN gives 0, and anything out of range gives the nearest
representable value, so it never traps.

**Fuel.** Each costs 1, like everything else. `fsqrt` and `fdiv` take longer, but bounded, so this
stays with the existing plan for instruction costs.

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
That is why the list stops where it does. Nothing has shipped, so the `.nf` version stays 1 for now.

## Measurements

**Software floats cost 58 to 69 instructions per operation.** `bench/programs/soft_add.nfs` and
`soft_mul.nfs` run on today's machine, and agreed with the hardware on 2 million cases each. They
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
all 42 model theorems use none. So the model takes the float functions as a parameter:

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

**`fsqrt` is the exception, and was not tried.** It needs `__builtin_fsqrt`, which CompCert defines as
`Float.sqrt`, but VST sees it as an external function with a specification written by hand. That is
one more thing to trust, for this one operation's answer and not for isolation. It goes in `TRUST.md`.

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

1. **Integer additions:** narrow memory, extension, signed, `mulhu`. No axioms issue and nothing new
   to trust, so this is the safe first commit.
2. **`FloatOps` in the model,** with all 42 theorems restated and still axiom-free.
3. **Float operations in C,** then `fsqrt` last, since it is the only one with an unproved step.
4. **`nf_prepare` and `nf_run`,** from [the speed design](speed.md), with the new instructions in.

## Not established

- **Real CPUs.** Five of the targets were run under qemu, so their float results come from qemu's
  software float rather than hardware. Real float hardware was exercised only on Apple Silicon, and
  x86-64 through Rosetta's translation.
- **Cygwin, BSD, `rv32`, `armeb` and bare metal:** not run.
- **Speed of the new instructions:** not measured, and nothing here shows what a real engine would
  gain. A workload needs Fahr or more hand-written assembly.
- **Fahr's needs.** This list comes from what programs generally need, not from a compiler.

## Decisions to check

1. **Floats are instructions,** rather than a host capability or software. Recommended: software
   costs at least 58 instructions per operation, and a host call brings back libm's differences.
2. **One register file,** with floats as raw bits. Recommended above.
3. **No f32 arithmetic instructions.** Recommended, unless you already know the engine's hot paths
   are f32. Then they cost 4 instructions rather than 1, and that case would need measuring.
4. **`fsqrt` as an instruction,** with one trusted specification. The alternative is a Fahr library
   routine, which needs no trusted specification but costs far more per call.
5. **`mulhu` now.** Recommended: about 30 instructions as a sequence, as in `soft_mul.nfs`, and
   fixed-point arithmetic and big numbers need it.
