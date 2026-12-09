# Stage 3: FHE host prototype, measured on this machine

**Measurement only. Nothing here is proved and nothing ships from it.** It puts numbers under
[homomorphic.md](../../../docs/design/homomorphic.md)'s worked estimate: what the integer operations the lowered NTL emits
actually cost on one CPU, under real TFHE-rs, so the design's "ranged against `FheUint64`" claim rests on data, not a model.

## Setup

- Machine: Apple M1 Pro (MacBookPro18,1), 10 cores, macOS 26.3.
- `tfhe` 1.8 (`integer`, `shortint`, `pbs-stats`), `rustc` 1.99, `--release`.
- Parameters: the default high-level set, `MESSAGE_2_CARRY_2` with a key switch and a 2⁻¹²⁸ failure target — the same family
  the published TFHE-rs benchmarks use, so these are this laptop against their 192-core server.
- PBS counts are read from the `pbs-stats` counter (measured, not assumed). Times are the median of five runs.
- Reproduce: `cargo run --release` in this directory. Raw output: [`measured-m1pro.csv`](measured-m1pro.csv).

A single programmable bootstrap here is **23.4 ms**. Every integer op below is some number of those, run with what
parallelism the 10 cores give, so its wall time is less than its PBS count times 23.4 ms.

## Per-operation cost

Two widths: `FheUint64` is a full nanoFahr register (the worst case); `FheUint8` is the "ranged" case frc aims for, where a
proved-narrow value fits a byte. Both operands encrypted, except the `scalar_*` rows (one operand public).

| op | PBS @64 | ms @64 | PBS @8 | ms @8 | ×faster ranged |
|----|--------:|-------:|-------:|------:|---------------:|
| add        | 101  | 627   | 11 | 96  | 6.5× |
| sub        | 101  | 506   | 11 | 104 | 4.9× |
| mul        | 1772 | 8754  | 28 | 183 | **47.9×** |
| and        | 32   | 152   | 4  | 28  | 5.4× |
| or         | 32   | 174   | 4  | 30  | 5.9× |
| xor        | 32   | 162   | 4  | 27  | 6.0× |
| ltu        | 47   | 244   | 5  | 47  | 5.1× |
| eq         | 42   | 267   | 5  | 54  | 4.9× |
| select     | 96   | 428   | 12 | 69  | 6.2× |
| add, scalar| 96   | 535   | 10 | 74  | 7.2× |
| mul, scalar| 193  | 872   | 17 | 132 | 6.6× |

What the numbers say:

- **Multiply is the cliff.** A 64-bit encrypted multiply is 1772 PBS and ~8.8 s — fourteen times a 64-bit add, and sixty-three
  times an 8-bit multiply. Any protected region wants to avoid encrypted×encrypted multiplies, or keep them narrow.
- **A public operand roughly halves the work.** `scalar_add`/`scalar_mul` (one operand in the clear) cost well under the
  two-encrypted forms. frc's "which values are public" pays here directly.
- **Ranging is the single biggest lever**, 5–48× per op, largest exactly where it hurts most (multiply). This is the measured
  version of the design's bet on proved widths.
- **Bitwise and compare are the cheap ops** (4–5 PBS ranged); arithmetic and select are the dear ones.

## The four benchmark kernels

Dynamic operation mix, counted by a reference interpreter ([`nfcount.c`](nfcount.c)) and cross-checked against the HOL VM by
the halt value — sieve halts at **6542** (the primes below 65536), fib(35) at **9227465**. Each kernel runs ~0.24–0.30 billion
instructions. Only the arithmetic and compares are counted as encrypted work below; loads and stores sit at public addresses,
and `mov`, `li` and all control flow are public, so they are free under the design.

| kernel | steps | encrypted ALU/cmp ops | dominant op |
|--------|------:|----------------------:|-------------|
| fib    | 298,607,031 | 104,512,458 | add, sub, ltu |
| sieve  | 261,563,205 | 105,933,601 | add, ltu (+1.3M mul) |
| hash   | 236,333,030 | 157,552,146 | mul, add, xor, ltu |
| matmul | 255,275,182 | 152,762,500 | add, mul |

Applying the measured per-op times to those counts:

| kernel | if all encrypted @64 | @8 (ranged) | ranged speedup |
|--------|---------------------:|------------:|---------------:|
| fib    | **1.5 years** | 103 days | 5.5× |
| sieve  | **1.8 years** |  89 days | 7.4× |
| hash   | **12.2 years**| 161 days | 27.7× |
| matmul | **9.2 years** | 180 days | 18.6× |

The conclusion is the design's own, now with a number on it: **running a whole program under FHE is out of the question** —
months to years for one benchmark on this CPU, and these are small benchmarks. A multi-core server and a GPU (the published
numbers are ~4–40× this laptop) do not change the order of magnitude. FHE is for the **smallest, highest-value secret core** —
a licence check, a key derivation — not an engine. And where it is used, the two measured levers are: keep values **ranged**
(up to 48× on multiply) and keep one operand **public** wherever frc can prove it.

The 8-bit column is the per-op leverage carried through, not a claim these particular kernels fit in a byte (fib(35) and the
hash do not); it shows what proved-narrow widths are worth on this same hardware.

## Honest limits

- One laptop, one parameter set, five runs; not a sweep.
- "If all encrypted" is an upper bound: it counts every ALU/cmp op as encrypted×encrypted. A real protected region encrypts
  only its secret data, and frc decides which that is — that analysis is a later stage, not this measurement.
- `shl` (≤1801 dynamic, in hash) was not measured and is dropped; it is noise against ~10⁸ ops.
- Nothing here is proved. These are measured costs of a trusted library, to size the design — not a theorem about it.
