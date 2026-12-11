# Stage 8 (SPEED): the levers measured, on this machine

**Measurement only. Nothing here is proved and nothing ships from it.** It puts numbers under
[homomorphic.md](../../../docs/design/homomorphic.md)'s stage-8 levers, ranged against
[stage 3](RESULTS.md): what the SPEED levers — ranging, static carries, lookup fusion, multi-value
PBS — actually buy on one CPU under real TFHE-rs. The circuit-level levers are also *proved*
(semantics-, cost- and obliviousness-preserving) in `fheCarry`, `fheFuse`, `fheMvpbs` and the
split-counter `fheNoise`; this file is the cost side of that work, not the proof.

## Setup

- Machine: Apple M1 Pro (MacBookPro18,1), 10 cores, macOS 26.3. Same box as stage 3.
- `tfhe` 1.8.2 (`integer`, `shortint`, `pbs-stats`), `rustc` 1.99, `--release`.
- Parameters: the default high-level set, `MESSAGE_2_CARRY_2` with a key switch and a 2⁻¹²⁸ failure
  target — identical to stage 3, so PBS counts are directly comparable.
- PBS counts are read from the `pbs-stats` counter (measured, not assumed). Times are a median of
  three runs; the heavy dot-product rows are a single run.
- Reproduce: `cargo run --release` in this directory. Raw output:
  [`measured-m1pro-stage8.csv`](measured-m1pro-stage8.csv).

**Primary metric is PBS count** (hardware-independent, exact). Wall-ms is secondary and
machine-load-dependent: a single bootstrap measured **20.0 ms** this run against stage 3's 23.4 ms,
and the 64-bit multiply 5.19 s against 8.75 s — same PBS (1772), lighter machine. So the ms ratios
below track the PBS ratios but the absolute ms are not comparable to stage 3 run-for-run; the PBS
counts are.

## 1. The multiply across widths — the ranging lever on the cliff

| width | mul PBS | mul ms | ×faster vs 64-bit |
|------:|--------:|-------:|------------------:|
| 8     | 28      | 130    | **63×** |
| 16    | 116     | 391    | 15.3× |
| 32    | 455     | 1400   | 3.9× |
| 64    | 1772    | 5190   | 1× |

The cliff is a function of width, and it falls off fast: every halving of the proved width is
roughly a quartering of the multiply. Ranging to a byte is 63× — the stage-3 headline, re-confirmed.

## 2. The worked-estimate kernel: Σ wᵢ·xᵢ, 16 terms

The dot product the design uses as its yardstick (`w ≤ 127`, `x` a `u8`, both encrypted; the sum
fits 20 bits). Implemented twice and **decrypted-checked against the cleartext sum** both ways.

| row | form | PBS | ms |
|-----|------|----:|---:|
| A | generic `FheUint64` (16 mul + 15 add, all 64-bit) | **29,867** | 95,024 |
| B | ranged (8-bit inputs, 16-bit products, 32-bit sum) | **1,855** | 6,436 |

**Ranging alone, end to end on a real kernel, is 16.1× fewer PBS (14.8× wall).** Row B is almost
exactly 16 × `mul@16` (1,856) — the products dominate, the ranged accumulation is nearly free. This
is the measured version of the design's "ranged against `FheUint64`" claim, now on the kernel
rather than one op.

A note on the design's estimate: the design's worked estimate reads *~8,100 → ~360 PBS*. The
measured literal-`FheUint64` baseline (row A) is **29,867**, not ~8,100 — the ~8,100 figure matches
a baseline whose products are already 16-bit (16 × ~500), not full 64-bit. The ~360 target is the
*fully-fused* row B (§3's circuit levers applied inside each multiply), which row B here does not
yet include; see §4. (The design-doc number itself is the owner's call; flagged, not changed.)

## 3. The three circuit levers, each measured in isolation (shortint layer)

These attack what ranging leaves: the PBS *inside* a multiply (partial products + carry
propagation). Each is a direct `pbs-stats` count, and each matches the proved HOL statement.

| lever | without | with | proved in |
|-------|--------:|-----:|-----------|
| **static carries** — sum 4 digits: defer carry-clean to the end | 3 PBS | **1 PBS** | `fheCarry` (`eval_norm_snoc`) |
| **lookup fusion** — g∘f as one table vs f then g | 2 PBS | **1 PBS** | `fheFuse` (`fuse_two_pbs`) |
| **multi-value PBS** — k tables through one blind-rotate (k=2,3,4) | k PBS | **1 PBS** | `fheMvpbs` (`mvpbs_blind_rotate`) |

- **Static carries**: summing N ranged digits is N−1 → 1 carry-cleaning PBS, when the range proof
  shows the running sum stays inside the carry space (here N=4 under `MESSAGE_2_CARRY_2`). Linear in
  the chain length.
- **Fusion**: any two chained single-input LUTs collapse to one — a flat 2× on fused pairs.
- **Multi-value PBS**: up to **4** outputs per blind-rotate at these parameters (k=2,3,4 all cost 1
  PBS; the cap is the carry space). The blind-rotate is the expensive part of a bootstrap, so k
  digit-products (or k opcode results, for the universal machine) come out at one bootstrap's cost.

The proved cost model matches: `fheNoise`'s split counter charges a multi-value PBS **1** on the
blind-rotate budget (`blind_rotate_count`) and **k** on the failure budget (`decryptable_count`) —
exactly what the counter shows (one bootstrap, k decryptable outputs).

## 4. Projecting the fully-fused dot product toward the design's ~360

Row B (§2) is ranging only. The circuit levers (§3) apply *inside* each `mul@16` (116 PBS), whose
cost is dominated by its ~16 digit partial products and their carry accumulation:

- partial products via **multi-value PBS**: a fixed x-digit against w's digits is one blind-rotate
  for several products — up to 4× on the partial-product share;
- their accumulation via **static carries** + **fusion**: the carry chain collapses toward one
  clean.

Applied to `mul@16`, these project each term from 116 PBS toward the low tens, i.e. the 16-term
dot product from 1,855 toward the **few-hundred-PBS** range — consistent with the design's ~360
estimate. **This is a projection from the measured per-lever unit effects, not an end-to-end
measurement**: it assumes a hand-fused ranged digit-multiplier that this harness does not build.
Measuring it directly needs either that multiplier written out, or — better — the **frc front-end
on main emitting the protected region** so the measured program is the real lowered circuit, not a
hand-model. That is the one piece of this measurement that genuinely wanted stage 7 (now merged);
flagged to the coordinator.

## 5. The four benchmark kernels, re-costed

Same op mix as stage 3 (counted by [`nfcount.c`](nfcount.c); halt values cross-checked against the
HOL VM — sieve 6542, fib(35) 9227465 — and step counts unchanged). The encrypted ALU/cmp ops at the
measured ranged (`@8`) PBS costs:

| kernel | mul share of ops | PBS @8 (ranged) | stage-3 @8 wall | circuit levers help? |
|--------|-----------------:|----------------:|----------------:|----------------------|
| fib    | 0%     | 0.97 B | 103 days | no multiply — **no further gain** |
| sieve  | 4.2%   | 0.87 B |  89 days | multiply is 4% — **negligible** |
| hash   | **58.3%** | 1.89 B | 161 days | multiply-bound — **the levers bite here** |
| matmul | **35.9%** | 1.95 B | 180 days | multiply-heavy — **levers help** |

Because the circuit levers act on the multiply, they move a kernel in proportion to its multiply
share. Projected whole-kernel effect of a fused ranged multiply (multiply share reduced 2× as a
conservative floor, up to 4× as the multi-value-PBS ceiling):

| kernel | ranged | + fused mul (2×, floor) | + fused mul (4×, ceiling) |
|--------|-------:|------------------------:|--------------------------:|
| fib    | 0.97 B | 0.97 B (1.00×) | 0.97 B (1.00×) |
| sieve  | 0.87 B | 0.86 B (1.02×) | 0.84 B (1.04×) |
| hash   | 1.89 B | 1.34 B (1.41×) | 1.06 B (1.78×) |
| matmul | 1.95 B | 1.60 B (1.22×) | 1.43 B (1.37×) |

(Projection, labelled as such: ranged totals are measured per-op × counted mix; the fused columns
apply §3's measured lever effects to the multiply share only.)

## What the numbers say

- **Ranging is still the biggest single lever** (63× on the multiply, 16× on the whole dot product)
  and it is already proved. Stage 8's circuit levers attack what it leaves.
- **The circuit levers are real and each is both measured and proved**: carries N→1, fusion 2→1,
  multi-value PBS k→1 (k ≤ 4). They compound *inside the multiply*, so they pay in proportion to
  how multiply-bound the work is — a lot for a dot product or a hash, nothing for an
  add/compare loop like fib.
- **The conclusion is stage 3's, unchanged**: a whole program under FHE is out of the question —
  still months to years per benchmark here, and the levers do not change that order of magnitude.
  Their place is the **smallest, highest-value secret core** — a licence check, a key derivation, a
  dot-product scorer — where the dot product drops a measured 16× from ranging and a projected
  further ~5× from the circuit levers, into the few-hundred-PBS range the design targets.

## Honest limits

- One laptop, one parameter set, three runs (dot product one run); not a sweep. Wall-ms is not
  comparable to stage 3 run-for-run (lighter machine this run); PBS counts are.
- **Row B is ranging only.** The fully-fused ~360-PBS dot product and the "+ fused mul" kernel
  columns are **projections** from the measured per-lever unit effects, not end-to-end runs. A
  directly-measured fused multiplier — ideally from the frc-emitted region now that stage 7 is on
  main — is the next step.
- "PBS @8" counts every ALU/cmp op as encrypted at a byte; a real protected region encrypts only
  its secret data, and which that is, is frc's call, a later stage.
- `shl` (≤1801 dynamic, hash only) is dropped as noise, as in stage 3.
- Nothing here is proved. These are measured costs of a trusted library, to size the design — the
  theorems are in `fheCarry`/`fheFuse`/`fheMvpbs`/`fheNoise`, not here.
