<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> reverse{} — provable code protection for Fahr</h1>

Status: design. Depends on the nanoFahr VM (the decrypting variant below is a small
extension of `vm_step`) and on the Fahr language, which does not exist yet. This
records the design and, as importantly, its honest limits. The concrete runtime —
the file format, the decrypting step, the key table and the theorems — is specified
in [reverse-runtime.md](reverse-runtime.md); the settled Fahr surface is in
[Fahr's reverse(){}](https://github.com/PUtils/Fahr/blob/main/docs/reverse.md).

## The one sentence to never forget

**Provable correctness is not security.** Everything here is *mathematically safe* —
the encryption is correctly applied and the program's behaviour is provably
preserved — but that is **not** *foolproof* safety against a motivated attacker. The
two words must stay apart in every doc and every UI string. A verified toolchain
proves the code does what it says; it cannot prove that a human who owns the machine
can never recover the plaintext. Anyone who conflates the two is lying the way DRM
vendors lie.

## What reverse{} is for

`reverse{ … }` is compiler-level protection for the code inside it: the body is
compiled, encrypted, and only decrypted as it runs. The intended audience is the
game developer who will **not** stand up a DRM stack — for good reasons: cost,
user-hostility, the false positives that make anti-cheat/anti-tamper kill the game
for honest players running a VM, Wine, or a legit debugger. Those developers ship
plaintext today; assets unzip and logic reads straight off disk. `reverse{}` is a
one-line "encrypt the game" with sane defaults that moves them from *unzip the
folder* to *crack the key or trace the VM*.

The realistic threat model is **mass piracy and asset ripping** — one person cracks,
a torrent shares — not the determined individual. That reframing governs the whole
design: the goal is never "they can't get it" (impossible, see below) but "what they
get does not generalise and is not worth the effort for one copy."

## Mechanism: encrypted bytecode on the verified VM

The cleanest "encrypted but executable" form is an encrypted-bytecode VM — exactly
what commercial protectors (VMProtect, Themida) do by hand, except here it is nearly
free and *provable*, because nanoFahr already is a verified VM.

```
reverse(keysrc){ code }
  → compile code to .nfb
  → encrypt the bytecode
  → ship the ciphertext
  → at runtime the VM decrypts each instruction at fetch, runs it,
    and re-zeroes that plaintext before fetching the next
```

`fetch` already loads 8 bytes per instruction; a **decrypting fetch** decrypts those
bytes before decode. The theorem is the same shape as the ones already being proved:

> ∀ K, the decrypting VM under key K running `Enc(K, B)` has the same observable
> behaviour as the plain VM running `B` — which is already tied to the source
> semantics.

**The immovable fact:** the VM holds the key at runtime. It must — you cannot execute
ciphertext without decrypting it, and decryption needs the key. There is no "run
without the key" (that would be fully homomorphic encryption: a different,
astronomically slow beast that hides data, not code). So at some instant the
plaintext and the key exist in memory on the attacker's machine. Everything useful is
about shrinking that window and controlling where the key comes from, never about
eliminating the window.

**Re-zero after execute** keeps the plaintext window to one instruction. This is a
provable property — "at most one instruction's plaintext exists in VM memory at any
step" — and it defeats a naive **snapshot dump** (a dump yields ~one instruction, not
the program). It does **not** defeat a **tracer** that records each instruction as it
decrypts.

## Keys: providers and provenance

Security rests on the key, by **Kerckhoffs's principle** — assume the attacker knows
the whole design, because the language and VM are public (see below). So hiding the
key's length or encoding buys nothing: the attacker brute-forces the passphrase with
a cheap **validity oracle** ("did this key decrypt to valid, non-trapping
bytecode?"). A passphrase runs through a KDF (argon2; its cost parameter is the real
brute-force throttle). Warn on low **entropy**, never on character count — `password`
is eight characters and worthless; prefer multi-word.

`reverse(keysrc)` takes a **key provider**, not a key, and the compiler types the
provider by *provenance*, because provenance is the threat model:

| Provider | Where the key is at runtime | Strength |
|---|---|---|
| inline literal `"…"` | **in the shipped binary** | none (LOUD warning) — key co-ships with the lock |
| env / file / prompt | supplied at launch | real confidentiality |
| server secret | released on server-validated state | strongest vs forcing; needs online |
| state-derived (stage chaining) | `KDF(genuine prior state)` | offline; see progressive decryption |
| hardware / license token | bound to owner | anti-sharing |

`reverse(N)` with a number means *generate an N-length key at compile time*. The
footgun: if the generated key is **embedded** so the program self-decrypts, N is
near-theatre — a strong key shipped next to the lock is not security (its only gain is
not being trivially `strings`-greppable, plus per-build uniqueness). It is real
confidentiality only if the key is **emitted** (keyfile / stdout) and supplied at
runtime from outside. So key generation is a separate, auditable step — `frc keygen
N` — not something silently baked into a build.

**Entropy source: the OS CSPRNG** (`getrandom`, `BCryptGenRandom`, `RDRAND`), never
scavenged "garbage values" (uninitialised memory, ASLR offsets, allocation addresses,
timing). Those are weak and predictable and have caused real disasters (the Debian
OpenSSL break). Compiler-injected randomness would also break reproducible builds and
the purity of the verified toolchain — a second reason keygen is its own step.

**Determinism contract:** a build is bit-reproducible **iff** it generated no fresh
key during it. `reverse{}` against a pre-generated keyfile (or literal) compiles
deterministically — `reverse{}` does not cost determinism; only inline `reverse(N)`
generation does, and that lives in `frc keygen`.

## Per-region keyed decryption and progressive decryption

The per-instruction key generalises to **per-region keys**: a region of code stays
encrypted until *its* key is available, and the "trigger" is just which provider
supplies that key. This is the key-provider abstraction applied per block, not a new
feature.

The valuable instance is **progressive decryption**: level N's code and assets
decrypt only from the honest completion-state of level N−1 (`key = KDF(genuine prior
state)`, the way some packers derive stage N's key from correctly running stage N−1).
This turns "rip everything on day one" into "play the whole game to extract it" — real
launch-window protection.

Two rules keep this from degenerating:
- **Gate on a value the attacker cannot produce, never on one they control.** Chance
  is the classic mistake: `if (rng()==K)` with K one-in-billions does nothing, because
  the attacker runs the VM in their own emulator and *sets* the roll — they inject K
  in one shot, and the visible guard is a flare marking exactly where to force. Chance,
  timing, and local state are all attacker-controlled in emulation. A server secret or
  a state-derived key works because forcing the branch does not yield the key; only
  genuinely producing the state does.
- **The gate state must be high-entropy.** Deriving a key from "finished level 1" is
  one bit — a slow, brute-forceable chance-gate. Derive from something genuinely
  produced *and* unguessable.

**Fahr's determinism guarantee is a prerequisite here**, not a nicety: if the state a
key derives from is not bit-deterministic across machines (float drift, version
skew), honest players compute the wrong key and are locked out of content they paid
for. A deterministic engine makes "the correct run is the key" safe.

## Verification scope

reverse{} is verifiable end to end; the mistake to avoid is demanding a proof of
something no theorem prover can give.

- **Proven (in HOL4):** `compile(src, K)` is a pure, deterministic function of
  (source, key) producing `C` with `Dec(K, C)` the correct `.nfb`; ∀ K the decrypting
  VM on `C = Enc(K, B)` behaves as the plain VM on `B`; `frc keygen` faithfully
  conveys N entropy bytes. A key is an **input**, so the theorems are quantified over
  it — randomness never enters a proof, it only selects which instance runs. Region
  triggers are simply more key inputs.
- **Assumed (the trust boundary, small and standard):** the OS CSPRNG produces good
  randomness; the cipher is cryptographically secure. HOL4 proves the cipher's
  *functional* correctness (`Dec(K, Enc(K, m)) = m`, implementation matches spec),
  never its *hardness* — secrecy is not a functional property and no prover proves
  cipher security. Plus the usual: the CPU, the OS, the unverified runtime/FFI.

Keeping keygen a separate step is what *preserves* the proof: the compiler stays a
pure function, so its theorem stays clean. Folding entropy into compile would force
modelling the entropy source inside the compiler's semantics and wreck purity. The
separation is how reverse{} gets in verified, not a concession.

## Anti-reverse-engineering: what is real

A public, fixed, verified VM means that *with* the key the decrypted bytecode is
standard, readable nanoFahr — hard to **decrypt**, not hard to **read** once
decrypted. To restore read-resistance, randomise the instruction encoding **per
build** (the VMProtect move), kept provable via a **verified VM-generator** that emits
a fresh randomised-but-proven-equivalent VM and matching bytecode each compile. Each
build is unique (obscurity restored) yet proven equivalent to canonical nanoFahr
(provability kept). Compile-time keying composes with this: it turns "break once, run
everywhere" into "break each copy".

### The stealth tracer

Against a tracer you cannot detect — one that runs the whole VM in its own emulator
and records every decrypted instruction — the honest answer is a hard no wrapped in a
useful yes.

- **Iron limit:** a full trace of a correct execution *is* the computation. You cannot
  deny the recorder what the CPU had. "Useless to the person who recorded it, for
  their own run" is impossible (the analog hole). Stop trying to beat it.
- **Reframe "useless" into three achievable senses:**
  - **non-reusable** — the trace cracks only that key/build. Per-build encoding
    randomisation. *The highest-leverage move; it kills mass piracy.*
  - **non-generalisable / incomplete** — a trace shows only the paths the attacker
    exercised; for a game they must drive every branch and rare state to record the
    whole program. "The trace" ≠ "the program".
  - **non-liftable** — environmental binding (correct operation depends on the key,
    hardware IDs, server replies, checksums of other code) so a *lifted fragment*
    computes garbage out of context. Defeats extracting the function, not replaying the
    whole observed run.
- **Brutal truth:** tracing **linearises away static obfuscation** — control-flow
  flattening, opaque predicates, dead code all evaporate under a concrete trace. The
  tracer is the strongest attack and static tricks are weakest against it. Do not
  over-invest in static obfuscation as anti-trace.
- **Weak, cost-raising axis:** white-box-style encoded computation (compute on encoded
  values, decode at the boundary — the trace shows arithmetic on gibberish; real but
  expensive, repeatedly broken) and oblivious/data-independent control flow.
- **Theoretical ceiling:** indistinguishability obfuscation could in principle leak
  nothing beyond I/O behaviour, but it is wildly impractical. Do not build on it.

Every one of these is **semantics-preserving**, so each is expressible as a
proven-equivalent transform in the same framework. The protection never costs the
proof.

## Tracer detection is not reliable

You can detect only the lazy, common tools (ptrace self-attach, `IsDebuggerPresent`,
timing anomalies, `0xCC` breakpoint bytes), all defeated by patching the check out or
using a stealth tracer. At the limit the attacker runs your whole VM inside their
emulator and observes from outside your program's reality — indistinguishable from
normal execution. So detection cannot be reliable, by argument, not just engineering.

Abort-on-detection is therefore exposed as an **opt-in** companion block, never a
built-in forced behaviour, because false positives hurt honest players (antivirus,
VMs, Wine) — exactly the user-hostility the no-DRM audience is fleeing:

```
reverse(N){ … }
trace{
    // runs only if the best-effort detector trips a lazy tracer;
    // the programmer chooses the response.
    panic exit();
}
```

The `trace{}` body's *logic* is provable; its *detection reliability* is not. The
handler is itself in the binary, so a tracer-aware attacker NOPs it — it raises cost
against casual tools and is removed by determined ones. Never build the security story
on it.

## exit quantifiers

The natural `trace{}` response is `panic exit`, one of two shutdown disciplines (used
throughout Fahr, not only here):

- **panic exit** — drops everything on the executing instruction: no finalizers, no
  flush, no destructors. The OS reclaims process-local resources (memory, fds), but
  external / in-flight state (a save file mid-write, a socket, a DB transaction, a
  held lock) can be left torn. Use when you must not trust or run the normal cleanup
  path — tamper detected, corruption, security panic. ≈ `_exit`/`abort`. Models as an
  immediate `Halt` in the VM.
- **lazy exit** — graceful, identical to returning from main: runs finalizers, flushes,
  closes. Models as "run cleanup, then `Halt`".

Note vs Rust: Rust `panic` unwinds and runs destructors by default, so "panic exit"
meaning "drop everything now" may surprise Rust users. And `panic exit` deliberately
leaks `ngc`-managed resources (relies on the OS to reap the process) — fine for
process-local, dangerous for anything external. For odseal: `panic exit` on a tampered
seal avoids limping on attacker-influenced state, but weigh the torn-save risk.

## Relationship to fast{}

`fast{}` is the opposite block: aggressive optimisation, accepting edge-case data loss
under stated preconditions, still proven. `reverse{}` lives on the interpreted,
decrypting VM — a decrypt per fetch — so it is inherently slow and is the wrong home
for a hot path. The two never belong on the same code.

## Summary doctrine

Against the realistic enemy (mass piracy), the levers that actually win, strongest
first:

1. **A strong, runtime-supplied key** — turns "expensive" into infeasible for anyone
   without it. Program size does nothing here; key entropy is everything.
2. **Per-build encoding randomisation** — "break once, run everywhere" becomes "break
   each copy".
3. **Progressive / state-keyed decryption** — "rip day one" becomes "play the whole
   game to extract".
4. **Program size / static obfuscation** — a minor amplifier of (2), never a
   substitute for (1), and nearly worthless against a tracer.

Reach for the key first, and never instead of it. And ship the honest line with it:
mathematical safety, not foolproof safety.
