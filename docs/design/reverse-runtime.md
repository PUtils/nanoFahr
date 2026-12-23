<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> reverse{} — the decrypting runtime</h1>

Status: spec, 2026-12-10. The design is in [reverse.md](reverse.md); the Fahr side, settled, is in
[Fahr's reverse(){}](https://github.com/PUtils/Fahr/blob/main/docs/reverse.md). This page makes the runtime concrete enough to build and to prove: the
file format, the decrypting step in `vm_step`, how a wrong key is told, the new capabilities, `nfkeygen`, and the theorems. frc refuses `reverse` until
this exists.

It is deliberately small. The plaintext of a region never reaches memory: `vm_step` already decodes an instruction into locals (`op`, `a`, `b`, `cc`,
`imm` in [vm.pnk](../../hol/vm/vm.pnk)) and never writes it back, so decrypting at fetch, into those same locals, keeps the code section ciphertext at
all times. That is the whole mechanism, and the source of the "one instruction's plaintext" property.

## The file, version 2

Version 1's header is 56 bytes: magic (le32 at 0), version (le32 at 4), then le64 code length in instructions, memory size, io limit, capability count,
and data length, then eight bytes of modules; the capability table (le32 each) follows at byte 56, then the code, then the data. See
[nf_file.h](../../tools/nf_file.h) and [fileScript.sml](../../hol/fileScript.sml).

Version 2 adds a **region section** and bumps the version to 2. A version-1 file is a version-2 file with no regions, and loads and runs exactly as
before — this is what keeps every existing proof. The header gains two le64 fields, a region count and a key-slot count, and the region section sits
between the capability table and the code:

```
header (72 bytes):  magic, version=2, code_len, mem_size, io, cap_count, data_len, modules, region_count, key_count
caps:               cap_count le32, strictly increasing, as before
regions:            region_count entries, each 48 bytes:
                      le64 start      first instruction of the region (a pc)
                      le64 end        one past its last instruction
                      le64 key_slot   which key decrypts it, 0 .. key_count-1
                      byte[16] tag    Poly1305 MAC of the region's ciphertext under that key
                      le64 reserved   0
keys:               key_count entries, each 24 bytes:
                      le64 provider   a capability number (see below)
                      le64 arg_off    byte offset into data of the provider's argument (a str), or 0
                      le64 arg_len    its length
code:               code_len * 8 bytes. Bytes of an instruction inside a region are ciphertext.
data:               as before; holds the providers' argument strings.
```

Regions do not overlap and are sorted by `start`; the loader refuses a file where they do, or where a `key_slot` or a pc is out of range, with a new
`NF_FILE_BAD_REGIONS`. The code outside every region is plain, as today.

## The key table at run time

A region names a **key slot**, and a slot names a **provider** (a capability number) and an argument. At load, after the capability check, the runner
resolves each slot to 32 key bytes by calling the provider through the host, exactly as a host call reaches the embedder (`@host`), and stores them in a
new control-block area. The providers, as capability numbers assigned after the existing ones:

| Provider | Capability | Argument | Key is |
|---|---|---|---|
| literal | — | the 32 bytes, in data | taken straight (no host call; the warning is frc's) |
| `env` | `CAP_KEY_ENV` | the variable's name | `KDF(value)` |
| `file` | `CAP_KEY_FILE` | the path | the file's bytes (32), or `KDF` of them if longer |
| `prompt` | `CAP_KEY_PROMPT` | the prompt text | `KDF(what is typed)` |
| `server` | `CAP_KEY_SERVER` | the address | what the server returns after its check |
| `from` | — | — | `KDF(a value the program computed)`; installed by the program, not at load |
| `token` | `CAP_KEY_TOKEN` | which token | from the hardware or licence |

`from` is the exception: its key is not available at load, so the region it guards is installed when the program reaches it. The program computes the
value, calls a new instruction `instkey slot, rA, rLen` (the bytes at `rA`, length `rLen`, run through the KDF into the slot), and only then may it call
into the region. This is how progressive decryption is written. Every other slot is resolved at load.

## The decrypting step

In `vm_step`, between computing `ia = c + (pc << 3)` and reading `op`, decrypt when `pc` is in a region. The region of a pc is found by binary search
over the sorted table (cost is log of the region count, a handful of comparisons; it is skipped entirely when `region_count` is 0, so a plain program
pays nothing):

```
let r = region_of(pc)                         // -1 when none
if r >= 0:
    let ks = keystream(key[region[r].key_slot], pc - region[r].start)   // 8 bytes
    op = ld8(ia)   xor ks[0]
    a  = ld8(ia+1) xor ks[1]
    ...                                        // the eight bytes, each xored
    imm = (plain 4..7)
// decode and run exactly as before, on the plaintext locals
```

`keystream(key, i)` is **ChaCha20**'s output for this region's key, a fixed per-region nonce (the region index, so two regions with the same key differ),
and **block counter `(i*8) / 64`, offset `(i*8) % 64`**, where `i = pc - start` is the instruction's index within the region. Eight bytes are taken from
that position. Because the position is a pure function of the pc, any instruction decrypts on its own: a jump into the middle of a region needs no state
from the instructions before it. One ChaCha block (64 bytes) covers eight instructions; a region's stream never has to be produced in order.

The nonce is the region's index in the (sorted) region table as a little-endian 32-bit number in the first four of ChaCha20's twelve nonce bytes, the
other eight zero. Encryption counts blocks from 0, so `i = 0` uses counter 0.

The plaintext lives only in `op`, `a`, `b`, `cc`, `imm` for the one step, and is gone at the next. Nothing writes it to memory.

## A wrong key

Each region carries a Poly1305 tag over its ciphertext under its key. The one-time Poly1305 key is the first 32 bytes of the ChaCha20 block for this
region's key and nonce at the **reserved block counter `0xFFFFFFFF`** — a block the encryption counters (0 up) never reach, so the MAC key never overlaps
the keystream that encrypts the instructions. The runner checks the tag when the key is installed — at load for the resolved
slots, and at `instkey` for a `from` slot. On a mismatch it does not run the region: it sets a new status, **10, bad key**, named in
[vm.pnk](../../hol/vm/vm.pnk)'s status list and in `tests/harness.h`.

frc turns that into a throw of `Undefined`. A `reverse` is compiled inside `throws(Undefined)`: frc emits, before the call into the region, a check of the
region's status, and `throw_out(t_undefined, ZR)` when it is 10, so `catch (Undefined)` catches it like any other. A literal provider cannot fail its tag
(the key ships with the file), so frc emits no check there and the region throws nothing.

Encrypt-then-MAC: the tag is over the ciphertext, so a wrong key is known before a single instruction of the region is decrypted, let alone run. The MAC
is the only thing that distinguishes a wrong key from a right one; the cipher itself would happily "decrypt" to rubbish.

## keygen

A key must come from good randomness, and folding an entropy source into the pure compiler would wreck its proof (its output would stop being a function
of its input). So key generation is its own tool, `nfkeygen`, built beside `nfas`:

```
nfkeygen 32            32 bytes from the OS CSPRNG, to stdout
nfkeygen 32 -o k.key   the same, to a file
```

It reads `getentropy` (present on macOS and Linux), in 256-byte chunks, and writes the bytes with no header: a key file is its bytes and nothing else, so
`file("k.key")` reads it straight. The property checked of it (by `tests/keygen/run.sh`, not a HOL4 theorem) is only that it writes the number of bytes
asked, each from the entropy source; randomness is an input to the system, never to a proof. A passphrase form, `nfkeygen --from-phrase`, which runs Argon2id over a phrase to bytes with no OS randomness, is
deferred until the KDF is in the logic; it is pure and will be testable without an entropy source.

## New capabilities

The key providers are host capabilities, so the sandbox shows what a program reads its keys from, and the host may refuse. They take capability numbers
after the last one in use, kept strictly increasing as the file requires. A fresh `CAP_ENTROPY` is **not** among them: `reverse` needs none, because keys
are made ahead of time by `nfkeygen`, not in the program. `CAP_ENTROPY` is a separate want (it is also what a real `seed` for maps' SipHash needs), and
is out of scope here.

## What is proved, and what is assumed

Theorems 1–4 are in HOL4, over `machineScript.sml` and the file parse:

1. **Plain programs are untouched.** With `region_count = 0`, `vm_step` version 2 equals `vm_step` version 1, instruction for instruction. Every existing
   VM proof carries over by this equality; this is why the change is additive.
2. **Decryption is transparent.** For every key `K`, running the version-2 machine on a file whose regions are `Enc(K, ·)` of some plain code gives the
   same trace — registers, memory, status, output — as running the plain code. The key is an input, so the theorem is `∀ K`.
3. **One instruction's plaintext.** At every step, the only plaintext of a region's code in the machine's state is the current step's decode locals; the
   code section in memory is ciphertext throughout. This follows from the step never storing the decrypted bytes.
4. **The tag is sound.** If the installed key is not the one the region was encrypted and MAC'd under, the status becomes 10 and no instruction of the
   region runs. (Poly1305's security — that a wrong key cannot forge the tag — is assumed, not proved.)

keygen is not one of these: `nfkeygen` is a C tool in the untrusted/host tier, with no CakeML path to HOL4. Its **functional byte-count property** —
`nfkeygen N` writes exactly `N` bytes, each drawn from the entropy source — is established by `tests/keygen/run.sh`, not by a HOL4 theorem. The
**randomness** of those bytes is an assumption (`getentropy` is good), never a proof; it cannot be, since a random output is by construction not a function
of the input.

Assumed, as the small standard boundary: ChaCha20 and Poly1305 are what their specs say and are cryptographically secure; `getentropy` is good; the CPU,
the OS, and the unverified runtime are honest. HOL4 proves the cipher's and the MAC's *functional* behaviour — that decrypt undoes encrypt, that the tag
checks out — never their hardness.

## The build order

1. **Format:** version 2 in [fileScript.sml](../../hol/fileScript.sml), its parse in [nfrun.pnk](../../hol/vm/nfrun.pnk), and the mirror check in
   [nf_file.c](../../tools/nf_file.c) / [nf_file.h](../../tools/nf_file.h). nfas learns `.keyslot` and `.reverse` directives, encrypts the regions, and writes the sections.
2. **keygen:** `tools/nfkeygen.c`, and a build rule. (Done on this branch.)
3. **VM:** ChaCha20 and Poly1305 in the logic, `region_of`, the decrypting fetch, the tag check, status 10, and `instkey`, in `vm.pnk`, rebuilt through
   CakeML to `hol/vm/compiled/nfrun_compiled.S`. Proof 1 first, so nothing already proved regresses.
3. **frc:** the provider checks, gathering a region's functions, encrypting them with a key from `nfkeygen`, writing the directives, the `instkey` for
   `from`, and the `Undefined` check after a region's entry. Then the `fahr.config` whole-file form.
4. **Proofs:** theorems 2–5, one at a time, after the feature runs.
