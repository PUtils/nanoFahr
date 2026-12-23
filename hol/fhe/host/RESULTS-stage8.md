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
machine-load-dependent: a single bootstrap measured **19.9 ms** this run, and the 64-bit multiply
7.28 s against stage 3's 8.75 s — same PBS (1772), different machine load. The ms wander run to run
(this run was more loaded than stage 3); the PBS counts do not. So the tables lead with PBS; ms are
this run's, indicative only, and not comparable to stage 3 run-for-run.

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
fits 20 bits). Implemented three ways and **decrypt-checked against the cleartext sum** every way.

| row | form | PBS | ms |
|-----|------|----:|---:|
| A | generic `FheUint64` (16 mul + 15 add, all 64-bit) | **29,867** | 124,142 |
| B | ranged, hand-written (8-bit inputs, 16-bit products, 32-bit sum) | **1,855** | 9,340 |
| C | **the frc-emitted lowered circuit**, run gate-by-gate (16 `GBin(mul)` + 15 `GBin(add)`) | **1,855** | 8,259 |

**Ranging alone, end to end on a real kernel, is 16.1× fewer PBS.** Row B is almost exactly
16 × `mul@16` (1,856) — the products dominate, the ranged accumulation is nearly free.

**Row C is the faithful end-to-end measurement.** It is not a hand-written expression: a small gate
interpreter executes the exact gate list that `fheHost.lower_block` / `fheLower.lower_alu` emit for
this region — one `GBin` gate per ALU op, so 16 `GBin(mul)` then 15 `GBin(add)` chaining the
products — mapping each gate 1-1 to a TFHE-rs op, with inputs held at their cert-proved 8-bit width
and widened inside the multiply gate. `fheHost`'s `lower_correct` proves that circuit computes the
program; the run decrypt-checks the output against the cleartext sum. Row C lands at **1,855 PBS,
identical to row B** — so the ranged dot product *is* the real lowered circuit's cost, not a
hand-model. The lowering is abstract (one bootstrap per ALU op), so a multiply lowers to a single
`GBin`, never to digit-level gates; §4 explains why that caps the fusion an frc-emitted circuit can
exhibit.

A note on the design's estimate: the design's worked estimate reads *~8,100 → ~360 PBS*. The
measured literal-`FheUint64` baseline (row A) is **29,867**, not ~8,100 — the ~8,100 figure matches
a baseline whose products are already 16-bit (16 × ~500), not full 64-bit. The ~360 target is the
*fully-fused* dot product (§3's circuit levers applied inside each multiply), which rows B and C
here do not include; see §4. (The design-doc number itself is the owner's call; flagged, not
changed.)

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

## 4. The fully-fused ~360 is a projection — and why the frc-emitted circuit cannot reach it

Rows B and C (§2) are ranging only, and **row C settles what the frc-emitted region actually
costs: 1,855 PBS, the ranged circuit.** The design's ~360 is a smaller, *digit-level* target, and
it stays a **projection** — here is exactly why the real lowered circuit does not get there.

The circuit levers (§3) act on digit-level `GPbs` gates: multi-value PBS fuses several partial
products through one blind-rotate, static carries + fusion collapse the carry chain. But the proved
NTL→circuit lowering is **abstract — one bootstrap per ALU op** (`fheLower.lower_alu` emits a single
`GBin` for any ALU op; `fheHost.lower_block` emits one gate per op). A multiply therefore lowers to
*one* `GBin` gate, never to the digit-level `GPbs` partial-product gates the levers transform. So on
an frc-emitted ALU circuit **the fusion/multi-value-PBS levers have nothing to fire on** — which is
why row C, the real lowered circuit run gate-by-gate, lands at the ranged 1,855 and not below.

What the projection assumes, counted from §3's measured unit effects: *if* each `mul@16` (116 PBS)
were lowered digit-by-digit — ~16 partial products, batched up to 4× by multi-value PBS, their
carries collapsed by static carries + fusion — each term drops from 116 PBS toward the low tens, and
the 16-term dot product from 1,855 toward the **few-hundred-PBS** range, consistent with the
design's ~360.

**Reaching ~360 for real is future work, not done here.** It needs two unbuilt pieces: (1) a
*digit-level* multiply lowering in HOL that expands a ranged multiply into partial-product `GPbs`
gates and applies the carry/fusion/multi-value-PBS transforms (this includes the deferred
`fheCarry.lower_cblock` recursive correctness), and (2) a gate-list→TFHE-rs interpreter driven by
that digit-level circuit. Both are a design/scoping call for the owner; flagged to the coordinator,
not undertaken here.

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
- **Rows B and C are ranging only.** Row C confirms the frc-emitted lowered circuit costs the
  ranged 1,855 PBS — that part is now an end-to-end measurement, not a model. But the fully-fused
  ~360-PBS dot product and the "+ fused mul" kernel columns remain **projections** from the measured
  per-lever unit effects: the abstract lowering (one bootstrap per op) emits no digit-level `GPbs`
  gates for the fusion/multi-value-PBS levers to act on (§4). A directly-measured fused multiplier
  needs a digit-level lowering + a gate→TFHE-rs interpreter, both unbuilt and a design call.
- "PBS @8" counts every ALU/cmp op as encrypted at a byte; a real protected region encrypts only
  its secret data, and which that is, is frc's call, a later stage.
- `shl` (≤1801 dynamic, hash only) is dropped as noise, as in stage 3.
- Nothing here is proved. These are measured costs of a trusted library, to size the design — the
  theorems are in `fheCarry`/`fheFuse`/`fheMvpbs`/`fheNoise`, not here.
