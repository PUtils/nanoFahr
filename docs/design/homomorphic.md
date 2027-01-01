<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> Homomorphic execution</h1>

**Status: design, 2026-12-08. The HOL4 circuit language and the range-certificate checker are proved (`hol/fhe/`, stages 1–2),
and the TFHE-rs costs are measured on one CPU ([hol/fhe/host/](../../hol/fhe/host/RESULTS.md), stage 3). This page says what
homomorphic execution is for in nanoFahr, compares the schemes with measured numbers, states the honest limits, and gives the
design and a staged plan. The design decisions are in [Decisions](#decisions).**

The goal is **anti-piracy for the ENOUGH! engine**, done with real fully homomorphic encryption. A program is compiled once, on a
machine the developer controls and trusts, and ships encrypted under a key the developer keeps. It then runs on a machine whose
owner is the adversary: they can read all of memory, single-step, and run it as often as they like on inputs they choose. The
encrypted parts must run without the secret key ever being on that machine, and the result should be proved, as the rest of
nanoFahr is: the homomorphic run computes what [`machineScript.sml`](../../hol/machineScript.sml)'s `run` gives.

This is a companion to [reverse.md](reverse.md), not a replacement. `reverse{}` encrypts bytecode and decrypts it at fetch, so the
key is on the machine at run time and a tracer can recover the code; its honest ceiling is "mass piracy is not worth it". FHE
removes that one weakness: the secret key is never on the machine, so there is no key to trace and no plaintext instruction to dump.
What FHE cannot remove is the output problem ([Limits](#limits-that-no-design-removes)), and the design meets it by layering the two:
most of the protection is FHE and provable, and the small part that must reveal a result is hardened with `reverse{}`'s techniques.
As [reverse.md](reverse.md) insists: **provable correctness is not security.** HOL4 proves the protection is applied correctly and
preserves behaviour; it does not prove a motivated attacker can never win.

In Fahr source a protected region is written as a `crypt { … }` block — the FHE counterpart to `reverse{ … }`, and the entry point
to everything below. The developer marks the code to run encrypted, and the compiler lowers that region to a circuit using the
ranges and bounds frc already proved. Its grammar belongs with the other Fahr constructs; here it is enough that the region has a
name in the source.

What is new, against the FHE compilers that exist, is what frc proves about a program and hands on: the range of every integer, a
bound on every loop (`decreases`, or a C-style `for`), which values are constants, and which are public. Each removes homomorphic
work, and because it is proved it is sound for every input, not for a sampled one.

## Contents

- [Threat model](#threat-model)
- [Limits that no design removes](#limits-that-no-design-removes)
- [The schemes, measured](#the-schemes-measured)
- [What one nanoFahr instruction costs](#what-one-nanofahr-instruction-costs)
- [What known facts buy](#what-known-facts-buy)
- [The speed target, and the bootstrapper loop](#the-speed-target-and-the-bootstrapper-loop)
- [Encrypted code](#encrypted-code)
- [The schemes as options](#the-schemes-as-options)
- [The design: layered protection](#the-design-layered-protection)
- [What can be proved in HOL4](#what-can-be-proved-in-hol4)
- [Staged plan](#staged-plan)
- [Decisions](#decisions)
- [Not established](#not-established)
- [Sources](#sources)

## Threat model

| | |
|---|---|
| **Trusted** | The developer's machine at **compile time**: it holds the secret key, encrypts the program, and generates the keys. |
| **Untrusted** | The machine at **run time**, and its owner. They see all ciphertexts, the public evaluation keys, every memory byte, every step, and the public control flow. They choose the inputs and run it as often as they like. |
| **Never present** | The secret key, on the run-time machine. Only ciphertexts and public (evaluation, bootstrapping) keys ship. |
| **The code must not leave the machine.** | No network, no online check, no key holder to call. Refreshing noise by decrypt-and-re-encrypt is therefore **not available**: only on-machine bootstrapping refreshes a ciphertext. This is why a fast bootstrapper is central, not optional. |
| **Goal** | Confidentiality of the protected code and its secret constants and state; and, where a result is revealed, that a tampered run cannot forge a result that passes its check. |
| **Not a goal** | Stopping someone from copying a working encrypted binary and running it. That is a licensing concern, handled by `reverse{}`'s key providers (progressive decryption from genuine state, a licence token), not by FHE. |

Two consequences of "nothing leaves the machine" run through the whole design. First, there is no client to do a free refresh, so
every noise reset is an on-machine bootstrap, budgeted statically. Second, any value the machine is allowed to decrypt, it can
decrypt for code as well as for data; so the right to decrypt is itself a protected resource, and only one small, hardened
component holds it. Both are addressed in [the design](#the-design-layered-protection).

## Limits that no design removes

1. **Noise is the security.** Every lattice scheme here (LWE, RLWE) hides a message by adding a small random error. Each operation
   grows the error, and when it passes a threshold the ciphertext decrypts wrongly. A bootstrap resets it, at a cost of
   milliseconds (TFHE) to seconds (BGV/BFV on a CPU). Noise can be budgeted, so a program does exactly as many bootstraps as its
   operations require and no fewer; it cannot be removed, since a ciphertext without noise is a linear equation anyone can solve. A
   scheme invented to be noise-free and fast is a scheme with no security reduction, and the published noise-free proposals have
   been broken; this design stays on standard LWE/RLWE.
2. **Decryption failure is a security property, not only a correctness one.** A bootstrap fails with some probability (TFHE-rs
   targets 2^-128 per PBS). An attacker who sees whether results decrypt correctly can recover the key from failures (IND-CPA-D
   attacks, [Cheon et al. 2024](#sources); [Checri et al. 2024](#sources) for exact schemes). The attacker here owns the machine,
   which is the strongest possible setting for such an attack, so the failure bound must hold for the whole run, every bootstrap
   counted, and is part of what a proof has to cover.
3. **The machine sees everything that is not encrypted: control flow, memory addresses, the number of steps, the host calls.** A
   branch on a secret, a load at a secret address, or a loop that stops on a secret condition leaks unless it is made oblivious:
   both sides of a branch computed and one kept by an encrypted select; a secret index read by touching every slot it may hold; a
   loop run to its bound with a secret "done" flag. Oblivious code costs the sum of the paths, not the one taken.
4. **The output problem.** A result the attacker is meant to see — a rendered frame, an unlocked value — must become plaintext on
   their machine, which needs the key or a decryption path. But the evaluation keys are public, so the owner can run any
   computation on the ciphertexts, including copying a piece of the encrypted code, and send that through the same path. **Any path
   that decrypts results on the machine can decrypt the code.** Three ways out, none free: a trusted hardware enclave (trusts the
   chip vendor; a Mac's Secure Enclave runs only Apple's code); program obfuscation (exists from well-founded assumptions, but only
   at toy scale and not post-quantum); or decrypt nothing on the machine (then the result cannot be shown). [The design](#the-design-layered-protection)
   takes a fourth, pragmatic way: reveal only through one small `reverse{}`-hardened decrypter, and state plainly that the whole is
   as strong as that component.
5. **Encrypted instructions mean a universal machine.** If the code itself is secret, each step must fetch obliviously from the
   whole code, compute every opcode, and select one — roughly the sum of all opcodes per step. [Encrypted code](#encrypted-code)
   puts numbers on it: 100 to 10,000 times an encrypted-data step. Protecting *secret constants inside public code* is far cheaper
   and is where this design starts.
6. **IEEE floats are integer programs under encryption.** No scheme computes binary64 bit-exactly as one operation. CKKS computes
   approximate reals, which is not nanoFahr's semantics. An encrypted `fadd` is an integer sequence: align, add, normalise, round.

## The schemes, measured

Four families, all with open libraries.

| Scheme | Message | What a bootstrap does | Library | Best for |
|---|---|---|---|---|
| **TFHE / CGGI** | One small integer per ciphertext, 1 to 8 bits | Resets noise **and** applies any function of the message, a lookup table ("programmable bootstrapping", PBS) | [TFHE-rs](https://github.com/zama-ai/tfhe-rs) (Zama), OpenFHE `binfhe` | Branchy integer code, comparisons, low latency |
| **BGV / BFV** | A vector of thousands of integers mod t, exact | Resets noise only, slowly; mostly avoided by budgeting levels | [OpenFHE](https://github.com/openfheorg/openfhe-development), SEAL, Lattigo | Wide, shallow, exact arithmetic over many values at once |
| **CKKS** | A vector of thousands of approximate reals | Resets levels; tens of ms on a GPU | OpenFHE, Lattigo, Cheddar, HEaaN | Approximate arithmetic: ML inference, statistics |
| **CKKS as a bootstrapper for discrete data** | Bits or small integers in CKKS slots | Exact functional bootstrapping of many small values at once | Research code (Bae et al.; Alexandru et al.) | Amortised PBS over thousands of values |

### TFHE-rs, the numbers that matter most here

TFHE-rs 1.8 documentation, parameters `MESSAGE_2_CARRY_2` (each ciphertext block holds 2 message bits and 2 carry bits), T-uniform
noise, failure probability 2^-128 per PBS. CPU: two 96-core AMD EPYC 9R45 (AWS hpc8a.96xlarge). GPU: eight H100 SXM5. HPU: one AMD
Alveo V80 FPGA running Zama's TFHE processor. Latency is one operation using the whole machine.

**One PBS, by precision of the message:**

| Precision | CPU, PBS | CPU, multi-bit PBS | GPU (H100), multi-bit PBS | HPU |
|---|---|---|---|---|
| 2 bits | 4.55 ms | 2.55 ms | 0.874 ms | 0.61 to 0.85 ms latency, 14,167 PBS/s |
| 4 bits | 5.64 ms | 2.65 ms | 1.05 ms | |
| 6 bits | 52.9 ms | 21.9 ms | 10.7 ms | |
| 8 bits | 773 ms | 172 ms | not offered | |

A PBS's cost grows exponentially past 4 bits, which is why TFHE-rs represents an n-bit integer as n/2 blocks of 2 bits ("radix"),
each bootstrapped on its own, and why every bit a range proof removes is worth a block.

**Throughput, as PBS a second,** worked out from the bitwise-operation throughput (one PBS per block, 32 blocks for 64 bits): about
10,700 on the 192-core CPU, 69,000 on eight H100s, 13,500 on one HPU, 69,000 on eight. Zama reports a raw rate of 47,900 PBS a
second on one H100 and 383,200 on eight, with TFHE-rs 1.7, for batches of independent PBS; the lower, effective figures above are
what whole integer operations reach, and the estimates on this page use them.

Other TFHE implementations, for scale: OpenFHE's `binfhe` evaluates a Boolean gate in 17 to 29 ms on an Ice Lake Xeon (GINX,
LMKCDEY); Google's Jaxite bootstraps in about 4 ms on a TPU v5e. TFHE-rs is the fastest open implementation on every platform
measured, and the only one with an FPGA processor.

### BGV, BFV and CKKS

| | Figure | Conditions | Source |
|---|---|---|---|
| BGV multiplication, OpenFHE | about 0.35 s each (a chain of 20 in about 7 s) | N = 2^15, depth 20, laptop i7-8550U | [arXiv 2503.11216](https://arxiv.org/abs/2503.11216), §5.2 |
| BGV/BFV slots per ciphertext | up to N, so up to 32,768 values share that cost | depends on the plaintext modulus t | |
| BGV/BFV bootstrapping, OpenFHE | **not offered**, in any release to 1.6.1 | | [OpenFHE releases](https://github.com/openfheorg/openfhe-development/releases) |
| BGV bootstrapping, best research | under 14 minutes, from over 12 hours, for t = 65537 | | [Ma et al., Eurocrypt 2024](https://eprint.iacr.org/2024/115) |
| CKKS bootstrapping, OpenFHE, CPU | 22.1 s on one thread, 4.0 s on 36; 2^15 slots, 5 levels left, 19.9 bits | N = 2^16, Xeon 8360Y | [OpenFHE Best_Performance.md](https://github.com/openfheorg/openfhe-development/blob/main/docs/static_docs/Best_Performance.md) |
| CKKS bootstrapping, GPU | 31.2 ms on H100 (Cheddar); 23.6 ms on H100, 15.2 ms on RTX 5090 (Theodosian); 2^15 slots, 13 levels left | N = 2^16 | [Cheddar](https://arxiv.org/abs/2407.13055), [Theodosian](https://arxiv.org/abs/2512.18345) |
| CKKS bootstrapping, GPU, fewest levels | 4.82 ms for 2^14 slots, but 1 level and about 7 bits left | RTX PRO 6000 | [arXiv 2611.31335](https://arxiv.org/abs/2611.31335) |
| CKKS bootstrapping, ASICs (simulated) | CraterLake 6.33 ms, ARK 3.56 ms, SHARP 3.12 ms, WHET 0.915 ms | 2^15 slots | [WHET, Table VI](https://arxiv.org/abs/2606.11541) |
| CKKS functional bootstrapping of 8-bit tables | 0.72 ms amortised per value | single thread | [Alexandru et al., CRYPTO 2025](https://eprint.iacr.org/2024/1623) |
| Small integers through CKKS | 3.75 ms amortised per 8-bit lookup, over 4,096 TFHE ciphertexts; about 15 s per batch | single thread | [Bae et al., Asiacrypt 2024](https://eprint.iacr.org/2024/1637) |

The pattern: BGV, BFV and CKKS win on **throughput** when thousands of values take the same path, by about a thousand times per
value; TFHE wins on **latency** for one value, and on anything with comparisons. Two warnings from the literature: the "relaxed
functional bootstrapping" constructions for BGV/BFV ([Liu and Wang 2024](https://eprint.iacr.org/2024/172)) have a published key
recovery attack ([ePrint 2025/1627](https://eprint.iacr.org/2025/1627)), and the GPU CKKS figures under 5 ms keep almost no levels,
so they are not comparable with the 15 to 31 ms ones.

### Hardware

| Device | Figure | Status |
|---|---|---|
| Zama HPU, AMD Alveo V80 FPGA, about 200 W | about 14,000 PBS/s, 0.6 to 0.85 ms latency | Available, open source, supported by TFHE-rs |
| Eight H100 GPUs, TFHE-rs | 383,200 raw PBS/s; 64-bit add 9.5 ms | Available |
| Strix, Morphling, MATCHA (TFHE ASICs) | 10,000 to 148,000 PBS/s, by parameter set | Research designs ([Strix](https://arxiv.org/abs/2305.11423), [PHAT's table](https://arxiv.org/abs/2609.11613)) |
| CraterLake, ARK, SHARP, WHET (CKKS ASICs) | CKKS bootstrapping in 0.9 to 6.3 ms | Simulated research designs |
| Intel Heracles (DARPA DPRIVE), 3 nm | 1,074 to 5,547 times a 24-core Xeon on seven operations | Research demonstrator, ISSCC 2026, no product ([IEEE Spectrum](https://spectrum.ieee.org/fhe-intel)) |
| Niobium, Fabric, Optalysys, Cornami | no published figures | Announced |

For anti-piracy, this hardware runs on **the player's** machine, not a datacentre's, so the realistic target is one consumer CPU or
GPU, not eight H100s. The eight-H100 figures are an upper reference; a CPU is 30 to 70 times slower. That makes a fast on-machine
bootstrapper the whole game, and it is why the design keeps the protected regions small.

### FHE compilers

| Compiler | Schemes | How it handles noise and widths | Proved? |
|---|---|---|---|
| [Concrete](https://docs.zama.org/concrete) (Zama) | TFHE | An optimiser picks parameters from a noise model and a target failure probability, one set per bit width in multi-parameter mode ([Bergerat et al., JoC 2023](https://eprint.iacr.org/2022/704)). **Bit widths come from running the program on a supplied input set**; the default whole-circuit failure probability is 1/100,000 | No |
| [HEIR](https://heir.dev/) (Google, MLIR) | BGV, BFV, CKKS, CGGI; emits OpenFHE, Lattigo, TFHE-rs, Jaxite; targets FPGAs, TPUs, Heracles | Worst-case, average-case and variance noise models for BGV, checked by testing; integer programming for relinearisation; greedy and loop-aware CKKS bootstrap placement ([arXiv 2508.11095](https://arxiv.org/abs/2508.11095)) | No |
| Google's transpiler (2021) | TFHE gates, from C++ through XLS | Every value at its declared width, gate by gate | No; archived, succeeded by HEIR |
| EVA, Hecate, ELASM, HECO, Fhelipe, DaCapo, HALO, Orion, Orbit | CKKS mostly | Scale, level and bootstrap placement, by search, ILP or types | No |
| Scytale (2026) | TFHE with circuit bootstrapping | Lookup tables to 12 bits | No |

None uses ranges proved from the source language, and none has a machine-checked proof that its circuits compute the program, or
that its noise bounds hold. The only machine-checked FHE result found is a proof in Rocq that noise flooding gives IND-CPA-D
security ([ePrint 2026/1671](https://eprint.iacr.org/2026/1671)), which is about the scheme, not about compiled programs.

## What one nanoFahr instruction costs

TFHE-rs 1.8, same parameters and machines as above. "Ranged" is the cost when frc's range makes the value fit 8 bits, as
`i64 in 0..200` does; "public operand" is the cost when one operand is a known constant or a public value.

| nanoFahr | 64-bit, both encrypted: CPU / GPU / HPU | Ranged to 8 bits: CPU / GPU / HPU | 64-bit, public operand: CPU / GPU / HPU |
|---|---|---|---|
| `add`, `sub` | 61.3 / 9.52 / 8.48 ms | 25.4 / 5.09 / 2.76 ms | 55.0 / 9.75 / 8.67 ms |
| `mul` | 262 / 31.9 / 121 ms | 44.6 / 9.88 / 3.45 ms | 159 / 22.7 / 122 ms |
| `mulhu` (as a 128-bit multiply) | 778 / 73.6 / 487 ms | — | — |
| `cadd`, `csub` | an add and an overflow test, about twice `add` | | |
| `and`, `or`, `xor` | 17.8 / 2.14 / 3.24 ms | 8.42 / 1.54 / 1.35 ms | — |
| `eq` | 41.3 / 7.68 / 7.02 ms | 15.1 / 3.51 / 2.75 ms | 28.2 / 6.41 / — ms |
| `ltu`, `slt` | 49.7 / 9.08 / 7.05 ms | 15.1 / 4.85 / 2.70 ms | 35.4 / 9.93 / — ms |
| `shl`, `shr`, `sra` | 119 / 29.4 / 26.1 ms | 26.7 / 17.3 / 2.75 ms | 16.8 / 2.17 / 26.1 ms |
| `divu`, `remu`, `divs`, `rems` | 3.36 s / 529 / 494 ms | 214 / 52.5 / 21.2 ms | 321 / 37.0 / 949 ms (div) |
| A branch made oblivious: `select` | 38.5 / 5.24 / 5.85 ms | 17.4 / 3.37 / 1.37 ms | — |
| `load`, `store` at a public address | no encrypted work | no encrypted work | — |
| `load` at a secret index, 16 slots | 150 ms (CPU) | 101 ms (CPU) | — |
| `load` at a secret index, 1,024 slots | 3.66 s (CPU) | 1.33 s (CPU) | — |
| `fadd`, `fmul` | not offered; estimated 0.1 to 0.2 s on GPU as an integer sequence | | |
| A public instruction: branch, jump, fuel, address arithmetic on public values | native speed, nanoseconds | | |

Three things follow.

- **Public is nearly free and encrypted is milliseconds.** A program where only the data is secret, and every counter, address and
  branch is public, does encrypted work only on the data. That is the shape every useful protected region has, and why only small
  regions are protected.
- **Width is the biggest lever after publicness.** From 64 to 8 bits: 2.4 to 3 times on `add`, 6 to 35 times on `mul`, 10 to 23
  times on division, in latency; in work (throughput) more, since the work of a multiply grows with the square of the blocks.
- **A public operand turns some operations into linear ones.** A shift by a constant is a renaming of blocks plus at most one PBS
  per block (7 times faster on CPU, 13.5 on GPU); division by a constant is 10 to 14 times faster. The HPU has not yet optimised
  these, which shows in its column.

## What known facts buy

Each fact frc proves, what it saves, and why it is sound only because it is proved.

| Fact | What it buys | Size of the gain |
|---|---|---|
| **A value is public** (a constant, a loop counter, a length, an address) | No ciphertext at all. Branches on it stay branches. Addresses computed from it are plain addresses | From milliseconds to nanoseconds per instruction |
| **A value's range** `lo..hi` | Fewer radix blocks: ⌈log2(hi − lo + 1) / 2⌉ instead of 32. Carry propagation only where the static maximum of a block would overflow its 4 bits, not after every operation. A value within 4 bits fits one block, and any function of it is one PBS | 2 to 35 times per operation (table above); more for chains of operations on small values, which fuse |
| **A loop's bound** (`decreases`, C-style `for`) | A loop that stops on a secret condition can run obliviously to the bound, which is known and finite. The total number of PBS in a run is bounded, so the failure probability of the whole run is bounded: n PBS × 2^-128 | Makes secret-exit loops possible at all; makes the run's failure bound provable |
| **No overflow** (`Undefined` excluded, checked arithmetic) | Exact integers equal wrapped 64-bit ones. In BGV/BFV this allows a prime plaintext modulus t larger than the range, which is what SIMD packing needs: wrapping mod 2^64 forbids it | Makes BGV/BFV usable for nanoFahr arithmetic at all |
| **A secret index's range** | An oblivious array read touches only the slots the index can reach, not the whole array | Linear in the range: 16 slots is 25 times cheaper than 1,024 |
| **A constant** | Plaintext-ciphertext operations: multiply by a constant is linear (no PBS if the result fits), a shift by a constant is block renaming | 7 to 14 times on shifts and divisions |

**Why proved matters.** Zama's Concrete compiler already picks bit widths and parameters per program, and its optimiser chooses
cryptographic parameters from a noise model and a target failure probability ([Bergerat et al.](#sources)). But Concrete learns the
bit width of each value by running the program on a supplied *input set*: an input outside what the set showed overflows silently
and decrypts to a wrong answer. frc's ranges are proved for every input. A narrow width chosen from them is never wrong, and the
noise budget computed from them holds for every run. Against an attacker who owns the machine and chooses inputs, a width that can
be overflowed is an attack surface, not just a bug. That is the difference this design can claim, with a machine-checked proof that
the circuit computes the program.

### A worked estimate

A protected region computes `s = Σ w[i] × x[i]` for 16 terms, with `w` a secret constant at most 127 and `x` an input, `u8`. frc
proves `s ≤ 16 × 127 × 255`, 20 bits.

| | How | PBS | M1 Pro, one core |
|---|---|---|---|
| Every value `FheUint64`, as a generic transpiler would | 16 multiplies by a constant, 15 adds, all 64-bit | 29,867, measured | 95 s |
| Widths from ranges | 8-bit inputs, 16-bit products, a 32-bit sum | 1,855, measured | 6.4 s |
| … and carries placed statically with a multi-value PBS for each `w × digit` | 64 small lookups and a carry-save sum over 10 blocks | about 360, projected | — |

Ranging the widths alone is about 16 times fewer PBS, measured end to end and decrypt-checked
([hol/fhe/host/](../../hol/fhe/host/RESULTS.md)). The three circuit levers — static carries, lookup fusion, and a multi-value PBS
per digit — each cut their step to one PBS in isolation, matching their HOL proofs (`eval_norm_snoc`, `fuse_two_pbs`,
`mvpbs_blind_rotate`); composed over the multiply they project to about 360 PBS, roughly 80 times fewer than the generic case.
That fully-fused figure is a projection from the measured per-lever effects; the end-to-end run of the lowered frc-emitted region
measures it directly. The generic first row keeps every value 64-bit and measures 29,867; holding products to 16 bits instead
would be the roughly 8,100 an earlier count assumed.

## The speed target, and the bootstrapper loop

My target is **at least half of Python's speed** for a protected program. In [speed.md](speed.md) Python runs the benchmarks
at 2.7 to 17 ns a nanoFahr step, so half of Python is about 5 to 35 ns a step. The honest position is that **no FHE technique
reaches that for a step that does encrypted work**: the cheapest encrypted operation is microseconds even with heavy batching, a
hundred to a million times short. So the target is met the only way it can be — by keeping almost every step public and native, and
spending FHE only on small protected regions:

- A program at half of Python overall may run a few thousand to a few million encrypted operations per second-of-play budget, no
  more. The compiler reports the budget a region uses, so a developer sees the cost before shipping.
- Within that budget, the levers are the proved ones above: fewer bits, public operands, fused lookups, and batching equal runs.

**The bootstrapper feedback loop.** A bootstrap is arithmetic on public data: polynomial multiplications on the ciphertext and the
public bootstrapping key, neither secret. So the bootstrapper can itself be a nanoFahr program (or a Fahr one), proved like the
rest, and then **every speedup to nanoFahr's backends speeds up the bootstrapper**: the SIMD work in [simd-and-threads.md](simd-and-threads.md),
the [GPU backends](gpu-testing.md), and backend B's native code. Faster execution makes a faster bootstrapper, which makes the
encrypted execution faster, which makes the next bootstrapper faster. The loop compounds once, to the machine's limit for those
multiplications; it does not break the per-operation floor above, but it is how this design chases the hardware ceiling without
new cryptography. A proved bootstrapper is also a thing no FHE library offers today.

## Encrypted code

The strongest anti-piracy form is to keep the **instructions** secret, not only the constants. Then the machine runs a universal
machine: an interpreter whose program counter, registers and memory are all encrypted, which at every step

- fetches the instruction at an encrypted pc from the whole code (an oblivious read over L instructions),
- reads two registers obliviously (16-way selects of 64-bit values), and writes one,
- computes the result of **every** opcode and selects the one the opcode field names,
- does an oblivious memory access over all of memory if the opcode is a load or a store,
- and runs for a public number of steps, the fuel, since stopping early would show when the program halted.

Estimated cost of one step, in PBS, from TFHE-rs's 64-bit throughputs on 8 × H100 (a consumer GPU is 10 to 30 times slower):

| Part | PBS per step | 8 × H100 |
|---|---|---|
| Every integer opcode at 64 bits, the four divisions included | about 59,000 (divisions 47,000) | 0.85 s |
| The same without division and `mulhu` | about 7,000 | 0.10 s |
| Fetch from 1,024 instructions | about 50,000 | 0.7 s |
| Register reads and the write | about 2,200 | 0.03 s |
| Memory access over 4 KB | about 50,000 | 0.7 s |
| **Total, full ISA, 1,024 instructions, 4 KB** | **about 160,000** | **2.3 s a step** |
| **Total, no division, 64 instructions, no memory** | **about 12,000** | **0.17 s a step** |

Against an encrypted-data `add` at 64 bits (about 135 PBS) or ranged (10 to 20 PBS), that is 100 to 10,000 times per step. For
comparison, the fastest published encrypted processor, VSP, runs its own small RISC-style ISA on TFHE at under one second a clock
cycle on a GPU ([Matsuoka et al., USENIX Security 2021](https://arxiv.org/abs/2010.09410)); Juliet ([ePrint
2024/1089](https://eprint.iacr.org/2024/1089)) is a configurable processor of the same kind. Both touch all of memory on every
access, as this one must. So fully encrypted code is for the smallest, highest-value secret (a licence check, a key derivation, an
anti-tamper core), not a whole game. Between full secrecy and none there are cheaper middles, in rising cost:

- **Secret constants, public code.** The immediates, tables and state are encrypted, the instructions are not. This is encrypted
  data, at the per-instruction costs above, and it is where the design starts.
- **A secret choice among k public programs.** All k run on the same input and the result is selected obliviously. Cost: k times one
  program.
- **A reduced universal machine.** Few opcodes, no division, a small code size: an order of magnitude cheaper than the full ISA
  above, and the honest form of a fully-encrypted secret core.

The universal machine need not be a separate engine. It is itself a nanoFahr program with public control flow (a fixed loop over
fuel, every opcode computed), so once encrypted data works, compiling a constant-time nanoFahr interpreter with the same backend
gives encrypted code, with the same proofs.

## The schemes as options

Which scheme a protected region uses, with the measured trade-offs. These are building blocks for [the design](#the-design-layered-protection),
not rival whole systems.

| | T: TFHE radix | B: BGV/BFV | C: CKKS | U: universal machine |
|---|---|---|---|---|
| Exact nanoFahr semantics | Yes | Yes, with ranges | No | Yes |
| Per-op latency | 1.4 to 262 ms, division more | ms, shared by a batch | ms, approximate | 0.2 to 2.3 s a step |
| Branches, comparisons | Good | Poor | Approximate | Everything every step |
| Batching equal runs | By scheduling PBS | Native, thousands | Native | By scheduling |
| What ranges buy | Blocks, carries, fusion | Prime t, levels | Precision | Little |
| Proof size | Moderate | Small (levels) to moderate | Not applicable | T's, plus an interpreter |
| Role here | The default for a protected region | A batch mode for wide arithmetic | Only as a bootstrapper for discrete values (C′) | The secret-code core |

**T (TFHE radix)** is the default: nanoFahr is a branchy 64-bit integer machine, TFHE is the scheme for that, and radix arithmetic is
any width, so frc's ranges apply directly. **B (BGV/BFV)** is faster per value only when thousands of equal runs are batched, and is
poor at the comparisons most code needs; a later batch mode. **C (CKKS)** cannot compute the exact semantics, so it appears only as
**C′**, a functional-bootstrapping engine for discrete values (Bae et al., Alexandru et al.), a throughput mode for T or B. **U** is
option T applied to a constant-time interpreter, for a secret-code core.

## The design: layered protection

**A protected region lowers its secret operations to calls on an FHE capability, with static range-driven widths and noise
accounting, and public control flow; a result is revealed only through one small `reverse{}`-hardened decrypter.** Six pieces:

1. **Secrecy and ranges travel with the bytecode.** frc emits, per pc, which registers and memory regions are secret and the proved
   range of each, as a certificate. A proved checker on NTL accepts it or refuses the file. The protected region must already be
   oblivious: no branch, address, host call or loop exit depends on a secret. frc makes it so (if-conversion to selects, loops to
   their bound, secret indexing to range-bounded scans), so the bytecode's own semantics, fuel included, are those of the encrypted
   run.
2. **The backend is a lowering from NTL to NTL.** Every secret operation becomes a `host` call on an FHE capability, with ciphertext
   handles in registers in place of values. Everything public stays as it is. So a protected program runs on **every** nanoFahr
   backend already built — Arm64, x86-64, RV64, Wasm and the interpreters — with no FHE code in any of them: the FHE library is the
   host. This is how it works in every implementation, by construction, and it is how the [bootstrapper loop](#the-speed-target-and-the-bootstrapper-loop)
   carries backend speedups into the crypto.
3. **The FHE host is lazy.** It records the encrypted operations as a graph between public decisions and runs them at the next one,
   so it can fuse lookups, batch PBS across the graph, and use a GPU if the machine has one. Control flow is public, so nothing is
   lost by waiting.
4. **Revealing is one small, hardened component.** The only thing that turns a ciphertext into plaintext on the machine is a tiny
   decrypter, protected by [reverse.md](reverse.md)'s techniques (a key provider, progressive decryption from genuine state, a
   licence token). FHE shrinks the attack surface from the whole program to this one component; `reverse{}` hardens it; and the
   design states, as [reverse.md](reverse.md) requires, that the whole is **as strong as this component and no stronger**. What FHE
   adds over `reverse{}` alone: everything *around* the decrypter has no key to trace and no plaintext to dump, so the attacker
   cannot read the protected logic even by single-stepping — only the one revealed result, which is what they were going to see
   anyway.
5. **Parameters and the noise plan are computed at compile time** from the certificate's ranges and the loop bounds, written into
   the file as data, and checked by the proved checker: block counts, carry placements, which PBS each value needs, the parameter
   set, and the run's failure bound. The secret key is the developer's and never ships.
6. **The proof chain** is the translator's, extended: `.nfb` to NTL (proved), NTL plus certificate to lowered NTL (proved: the
   lowered program, under the host's plaintext model, computes what the original does, and is oblivious), and the host's model
   against TFHE-rs (assumed, with the noise plan proved).

Where this can beat the state of the art: against generic encrypted integers, as fhEVM-style code uses them, by the widths,
publicness and fusion only proofs make safe, an estimated 5 to 40 times per region; against Concrete, by soundness (proved widths
instead of a sampled input set) and a checked noise plan; against every FHE compiler, by a machine-checked theorem that the
encrypted run computes the program and leaks only its public trace; and against `reverse{}` alone, by removing the key from the
run-time machine. It does not beat the PBS itself: that speed is TFHE-rs's and the hardware's, and this design inherits each
improvement they make, plus whatever the bootstrapper loop wins.

## What can be proved in HOL4

In the repository's style: a theorem about every program, not tests.

1. **Obliviousness.** For a program accepted by the secrecy checker, the public trace (control flow, addresses, host calls, fuel)
   is a function of the public inputs only. A non-interference theorem over `run`, of the kind `non_interference` already is, and
   the security-relevant one: it is what makes the encrypted run leak nothing but its public trace, even to an attacker who
   single-steps.
2. **The circuit computes the program.** The FHE circuit language with its plaintext meaning (being defined now in `hol/fhe/`): a
   block is a number with a proved maximum, linear operations add and scale, a PBS applies a table, a select chooses. Then: running
   the circuit the backend writes, on the plaintext meaning, gives the state `run` gives. The same shape as `translate_run` for NTL,
   and it builds on NTL.
3. **The noise stays under the bound.** For the chosen parameters, every block's noise, before every PBS and at every output, is
   under the decryption threshold. Two forms:
   - **Worst case.** TFHE-rs's T-uniform noise is bounded, so a deterministic bound exists: decryption never fails. Simple to state
     and to prove, but it needs larger parameters, so slower.
   - **Variance model.** The standard model of TFHE-rs and Concrete: each ciphertext's noise variance is a sum the circuit
     determines, and the failure probability per PBS follows from a tail bound. Proving the sum is arithmetic; proving the tail
     bound needs HOL4's probability theory. The run's bound is then the number of PBS times the per-PBS bound, and the number of PBS
     is bounded because the loops are.

   Because of the IND-CPA-D attacks in [the limits](#limits-that-no-design-removes), and because the attacker owns the machine, the
   bound is a security claim, and a model that underestimates noise is a vulnerability: HEIR's own paper says its variance model may
   underestimate. A proved bound, of either form, closes that gap; the worst-case form closes it without any probabilistic
   assumption about the model.
4. **Range and secrecy certificates.** frc's ranges and secrecy labels arrive with the bytecode as a certificate, and a proved
   checker accepts or refuses it, per program, as [the translator](translator.md#optimisations-ntl-to-ntl) validates optimisations.
   Nothing frc says has to be trusted.

What stays assumed, and goes in [TRUST.md](../../TRUST.md): that the LWE parameters are secure (an estimate from the lattice
estimator, not a theorem); that TFHE-rs implements its operations as specified; and that the revealing decrypter's protection is
hardening, not a proof (see [reverse.md](reverse.md)). A verified FHE library is a separate, large project; nothing here depends on
it.

## Staged plan

Each stage ends in something measured or proved. The heavy, measured work (stage 3) has been run once on an Apple M1 Pro
([hol/fhe/host/](../../hol/fhe/host/RESULTS.md)); the HOL4 stages do not need a download.

| Stage | What | Ends with |
|---|---|---|
| 1 | **(started)** The FHE circuit language and its plaintext semantics in HOL4, `hol/fhe/`: handles with a proved maximum, linear ops, PBS, select; an evaluator; a bound-accounting function proved to over-approximate every value | `circuit_eval` total; `eval_in_bounds` |
| 2 | The secrecy and range certificate format, and its checker on NTL, for integer operations and public memory; the lowering of one ALU op to a circuit, proved against `exec` | `cert_check_sound`; `lower_alu_correct` for `add`, `sub`, `and`, `or`, `xor` |
| 3 | **(measured)** A prototype FHE host on TFHE-rs's shortint and integer layers, on the worked estimate and the four benchmark kernels, with the per-op PBS counts and times on one CPU in [hol/fhe/host/](../../hol/fhe/host/RESULTS.md) | Measured PBS counts and times on this machine's CPU, ranged against `FheUint64` |
| 4 | **(started)** The lowering proved in general: lowered NTL under the host's plaintext model equals the original; the obliviousness theorem. The straight-line ALU fragment is proved in `hol/fhe/fheHostScript.sml` — a whole block of register ALU ops lowers to a circuit that computes the same registers the machine's own NTL semantics do (`lower_correct`, with `nops_eval_alu` tying the block to `nop_eval`), and the operation trace a run performs is the same for every input (`lower_oblivious`). Memory and control ops extend this | `lower_correct`, `lower_oblivious` |
| 5 | **(started)** The noise plan: a model in HOL4, the parameter check, the run's failure bound from the loop bounds. The worst-case (deterministic) form is proved in `hol/fhe/fheNoiseScript.sml` — a noise recurrence over the stage-1 circuit (fresh input, additive linear growth, scalar scaling, bootstrap reset), a decidable per-gate check, and `noise_plan_sound`: a checked plan keeps every handle's noise below the threshold (so every bootstrap input and output decrypts correctly) and bounds the run's decryption-failure probability by `budget * pfail`, the budget being the static bootstrap count the loop bounds supply. That the real T-uniform noise stays under this recurrence is the cryptographic assumption, as in TRUST.md; the variance-model form (decision 2) proves a tail bound instead and needs probability in HOL4 | `noise_plan_sound` |
| 6 | **(started)** The revealing decrypter and its `reverse{}` integration; the "as strong as this component" statement in TRUST.md. For the ALU fragment it is proved in `hol/fhe/fheRevealScript.sml` — the plaintext-model decrypter (`decrypt`, a left inverse of `encrypt`), the single-result `reveal`, and `reveal_end_to_end`: the original NTL program runs without stopping and the one value a region reveals from the lowered encrypted run is exactly its output register. The decrypter's own hardening (key provider, licence token) is `reverse{}`'s, stated as assumed in [TRUST.md](../../TRUST.md) — the whole is as strong as that component and no stronger | A protected region runs and reveals one result end to end |
| 7 | **(proved)** frc: secret values (a `secret` type qualifier, decision 5), if-conversion (to the new `sel` instruction, decision 6), oblivious loops, range-bounded secret indexing; targeting secret constants in public code first (decision 3). The language calls are settled in [Decisions](#decisions). The obliviousness theorems are proved in `hol/fhe/`. `fheObliviousScript.sml`, for the register-ALU and unconditional-control fragment, `oblivious_non_interference`: a run's public trace (pc, fuel, whether it is running) and final public state depend only on the public state. `fheObliviousMemScript.sml` adds the register secrecy labelling (the `secret` qualifier) and with it admits public-addressed loads and stores, bounds and zero checks on public registers, and branches and jumps on public registers — `secrecy_non_interference`: for a well-labelled program, two states that differ only in their secret registers and memory run to states that still differ only there, and make the same memory-access trace (addresses and sizes). Secret data reaches neither the control the machine performs nor the addresses it touches. The frc front-end that emits such programs is proved in `hol/fhe/fheIfConvScript.sml`, `fheObLoopScript.sml` and `fheObIndexScript.sml`: a secret constant lowers to `NSetReg`, secret ALU to `NAlu`, and a secret branch if-converts to one `NSel` (the `sel` instruction), carried to compiled regions by `compile_correct`, `compile_wl` and `region_non_interference`; a secret-exit loop lowers to public control over a range-cert bound with a masked body (`loop_wl_prog`, `loop_non_interference`); and a secret index scans only the public slots its proved range reaches (`index_wl_prog`, `index_non_interference`). Non-interference and functional correctness are both proved for all four passes. The masked loop is `loop_correct` — it iterates the body exactly as many times as the public range bound and clears its counter; the range-bounded index scan is `idx_correct` (it runs exactly the bounded number of rounds) with `idx_scan_reads` (after a scan covering the secret index, the secret result register holds the very datum the machine would load directly at the slot the secret index names). The `sel` instruction is in the ISA — machine, encoding and NTL — and every on-main backend builds with it present. The proofs carry only the standard built-theory tag, with no cheat and no added axiom | Fahr programs with protected regions |
| 8 | **(started)** Speed. Three circuit levers are proved in HOL4 and each measured in isolation on TFHE-rs: static carries fold a value-preserving bootstrap chain (`hol/fhe/fheCarryScript.sml`, `eval_norm_snoc`; 3 bootstraps → 1), and the carry-aware lowering of a straight-line ALU block is now proved functionally correct for every carry-placement policy (`lower_cblock_correct`) and value-and-noise sound within budget (`lower_cblock_sound`), lookup fusion composes two bootstraps into one (`fheFuseScript.sml`, `fuse_two_pbs`; 2 → 1), and a multi-value PBS shares one blind-rotate across `k` tables (`fheMvpbsScript.sml`, `mvpbs_blind_rotate`; `k` → 1, cap 4 outputs at these params) — the noise counter is split so the blind-rotate cost is charged once and the decryption-failure count `k` times, re-proving `noise_plan_sound` (`fheNoiseScript.sml`). The worked estimate and the four kernels are re-measured on M1 Pro ([hol/fhe/host/RESULTS-stage8.md](../../hol/fhe/host/RESULTS-stage8.md)): the generic 64-bit dot product is 29,867 PBS, ranging the widths brings it to 1,855 (16× fewer), and a gate interpreter running the exact frc-emitted lowered circuit reproduces that 1,855 and decrypt-checks it, so the ranged figure is the real lowered circuit's cost (`lower_correct` proves the circuit computes the program). The fully-fused ~360-PBS target stays a labeled digit-level projection: the proved NTL→circuit lowering is abstract (one bootstrap per op), so the fusion and multi-value-PBS levers have no digit-level gates to act on in an frc-emitted ALU circuit — reaching ~360 for real needs a digit-level multiply lowering and a gate→TFHE-rs interpreter driven by it, both unbuilt (the carry-aware recursive correctness such a lowering relies on is now proved — `lower_cblock_correct`/`lower_cblock_sound`). The bootstrapper-in-Fahr loop and the GPU backend are not yet done | `eval_norm_snoc`, `lower_cblock_correct`/`lower_cblock_sound`, `fuse_two_pbs`, `mvpbs_blind_rotate`; measured 29,867 generic → 1,855 ranged vs stage 3 |
| 9 | Encrypted code: a constant-time nanoFahr interpreter through the same backend, for a secret core | Steps per second, measured |
| Later | BGV/BFV or CKKS-based bootstrapping as a batch mode | When a workload needs it |

## Decisions

Fahr-family syntax and semantics are the project's call; the language rows here are proposals. Decisions 1–7 are all settled
(marked **Decided** below).

1. **The revealing boundary.** **Decided: reveal only through the `reverse{}`-hardened decrypter.** The alternatives — a trusted
   enclave where one exists (Mac has none programmable) or obfuscation for a secret core (toy scale today) — are not taken. This
   decides item 4 of the design.
2. **The noise proof:** **Decided: the worst-case (deterministic) bound** — simpler, never fails, at the cost of larger parameters
   and the slowdown stage 5 measures. It is already proved in `hol/fhe/fheNoiseScript.sml` as `noise_plan_sound`. The variance model
   (what the libraries use, faster parameters) is sound too, but proves a tail bound and needs probability in HOL4; it is not taken.
3. **How much is encrypted:** **Decided: start with secret constants in public code** — immediates, tables and state encrypted,
   instructions public, at the per-op costs already measured. A secret choice among k programs and a fully encrypted secret core on
   the universal machine are later, higher-cost scopes the same mechanisms extend to.
4. **Delivery:** **Decided: lowering to host calls on an FHE capability, so every backend runs it.** The alternative — a separate
   whole-circuit compiler that emits TFHE-rs code directly — schedules better, but the lazy host gets most of that back; it is not
   taken.
5. **What the language says about secrecy.** **Decided: a `secret` qualifier on types** (e.g. `secret u64`) — local, explicit, and
   the form the proved secrecy checker verifies most directly against frc's labels. A secret capability for inputs and secrecy
   inferred from which inputs are encrypted are not taken.
6. **Whether nanoFahr gains a `select` instruction.** **Decided: add a `sel rA, rB, rC, rD` instruction** — one encrypted select
   (5 ms at 64 bits on GPU) and one cheap instruction on every other backend, the direct target of if-conversion. It changes the
   ISA, so the machine, the encoding, every backend and their proofs must cover it; mask arithmetic (a multiply or `and`s) is no
   longer the only way to write an oblivious branch.
7. **Whether to batch bootstraps and vectorize the arithmetic, and whether the lowering plans for it from the start.** A
   programmable bootstrap dominates every op; three levers spread or share that cost, and they differ in what they help — latency
   (a single secret runs faster) or throughput (many items for the price of one):
   - **VM-level SIMD over the math (latency).** A bootstrap is overwhelmingly polynomial and NTT arithmetic, the most vectorizable
     code there is. nanoFahr's own SIMD instructions ([simd-and-threads.md](simd-and-threads.md)) applied there cut the per-op
     work by about the lane width — a constant, call it 4–16× — and this helps *even a single scalar secret*, because it speeds the
     math, not the item count. That is the right property for a lone licence check, which has nothing to batch.
   - **Multi-value PBS (latency).** One blind-rotate, several lookup tables on the same input, so a step of the universal machine
     computes many opcode results per bootstrap. Also helps a single secret.
   - **Packing (throughput).** Thousands of plaintext slots in one ciphertext, one op over all of them — the field's biggest lever,
     ~1000×, but it shortens nothing: it does N items' work at once, so the per-item cost is `work/N` only when there are N items
     wanting the same op (many entities, a vectorized loop). For one lone check it does nothing.

   The last two are already stage-8 speed items ([lookup fusion, multi-value PBS](#the-speed-target-and-the-bootstrapper-loop)); the
   measured 64-bit multiply at 1772 PBS ([hol/fhe/host/](../../hol/fhe/host/RESULTS.md)) is the cliff they attack. None touches
   correctness or obliviousness — the proofs (`lower_correct`, `lower_oblivious`) are over the plaintext circuit, and sharing or
   vectorizing the work computes the same circuit — but each adds noise the stage-5 plan must carry.

   **Decided: bolt on after the scalar host, as lemmas.** The circuit stays scalar; each lever attaches as a
   semantics-preserving lemma that computes the same scalar circuit — packing as N lifted copies (noise stays per-ciphertext, so
   packing only simplifies the accounting), multi-value PBS as `k` bootstraps sharing one blind-rotate with scalar as `k = 1` — so
   the lazy host (decision 4) batches them freely by composition, with no pre-generalized interface. Two things are stated from the
   start, both cheap: the obliviousness side-condition that a lowering is a function of the public program only, which
   `lower_oblivious` already supplies through `run_trace_const`, and the per-ciphertext noise accounting, already in force.
   VM-level SIMD over the bootstrap math is not part of this decision — it speeds the bootstrapper-in-Fahr loop below the gate and
   is a stage-8 backend item. A single unified vector circuit (scalar as width-1) is not taken: it would reopen every proved scalar
   theorem, and if packing ever becomes the dominant workload it is the BGV/BFV batch mode of the Later row.

## Not established

- Every TFHE-rs figure is Zama's own, from its documentation's charts, on datacentre hardware. The anti-piracy target is one
  consumer machine; stage 3 measures there.
- The worked estimate and the universal machine's table are counts, not measurements.
- The float estimates are guesses from the integer costs; no encrypted binary64 has been measured here.
- The revealing decrypter's security is hardening, not a theorem. Only its correct application is proved.

## Sources

Security of decryption failures: Li and Micciancio, [IND-CPA-D, Eurocrypt 2021](https://eprint.iacr.org/2020/1533); Cheon, Choe,
Passelègue, Stehlé, Suvanto, [attacks on BGV, BFV and CGGI, ePrint 2024/127](https://eprint.iacr.org/2024/127); Checri, Sirdey,
Boudguiga, Bultel, [CPA-D key recovery, CRYPTO 2024](https://eprint.iacr.org/2024/116); TFHE-rs's
[parameters page](https://docs.zama.org/tfhe-rs/fhe-computation/compute/parameters) on targeting 2^-128 for this reason.

TFHE techniques: Bergerat et al., [Parameter Optimization and Larger Precision for (T)FHE, JoC 2023](https://eprint.iacr.org/2022/704);
Chillotti, Ligier, Orfila, Tap, [Improved programmable bootstrapping, Asiacrypt 2021](https://eprint.iacr.org/2021/729) (many lookup
tables in one PBS); Carpov, Izabachène, Mollimard, [multi-value bootstrapping, CT-RSA 2019](https://eprint.iacr.org/2018/622); Liu and
Wang, [amortised bootstrapping, Asiacrypt 2023](https://eprint.iacr.org/2023/910); Wang et al., [circuit bootstrapping, Eurocrypt
2024](https://eprint.iacr.org/2024/323), with corrections in [ePrint 2024/1318](https://eprint.iacr.org/2024/1318).

Bootstrapping through CKKS: Bae, Cheon, Kim, Stehlé, [Bootstrapping Bits with CKKS, Eurocrypt 2024](https://eprint.iacr.org/2024/767)
and [Bootstrapping Small Integers with CKKS, Asiacrypt 2024](https://eprint.iacr.org/2024/1637); Alexandru et al., [General
functional bootstrapping using CKKS, CRYPTO 2025](https://eprint.iacr.org/2024/1623); Drucker et al., [BLEACH, JoC
2024](https://eprint.iacr.org/2022/1298); Geelen et al., [faster BGV/BFV bootstrapping, Eurocrypt 2023](https://eprint.iacr.org/2022/1364).

Oblivious execution and encrypted processors: Zama fhEVM, [conditions as selects](https://docs.zama.org/protocol/solidity-guides/smart-contract/logics/conditions)
and [bounded loops](https://docs.zama.ai/fhevm/smart-contract/loop); Chen, Chillotti, Ren, [Onion Ring ORAM, CCS
2019](https://eprint.iacr.org/2019/736); Matsuoka et al., [VSP, USENIX Security 2021](https://arxiv.org/abs/2010.09410); Gouert et
al., [Juliet, ePrint 2024/1089](https://eprint.iacr.org/2024/1089).

TFHE-rs: [benchmarks, CPU](https://docs.zama.org/tfhe-rs/get-started/benchmarks/cpu/cpu-integer-operations),
[GPU](https://docs.zama.org/tfhe-rs/get-started/benchmarks/gpu/gpu-integer-operations),
[HPU](https://docs.zama.org/tfhe-rs/get-started/benchmarks/hpu/hpu-integer-operations),
[PBS on CPU](https://docs.zama.org/tfhe-rs/get-started/benchmarks/cpu/cpu-programmable-bootstrapping),
[PBS on GPU](https://docs.zama.org/tfhe-rs/get-started/benchmarks/gpu/gpu-programmable-bootstrapping),
[PBS on HPU](https://docs.zama.org/tfhe-rs/get-started/benchmarks/hpu/hpu-programmable-bootstrapping),
[KVStore](https://docs.zama.org/tfhe-rs/get-started/benchmarks/cpu/cpu-kvstore), documentation version 1.8, read 2026-12-07;
[TFHE-rs v1.4 release notes](https://www.zama.org/post/tfhe-rs-v1-4-gpu-performance-breakthrough-and-more).
