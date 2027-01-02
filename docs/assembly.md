<h1><img src="logo/nanofahr-mark.svg" alt="" height="32"> Assembly and the .nfb file</h1>

Assemble a program, then run it. The runner refuses a file that asks for a capability you
did not allow.

```bash
build/nfas examples/sieve.nfahr -o sieve.nfb
```

Add `-g` to also write `sieve.nfb.nfdbg`, the debugger's source map (a line table and the code
labels as functions): see [the debug-info format](../debug/nfdbg-format.md).

```bash
build/nfrun --allow 1 sieve.nfb
```

`nfas` is outside what you have to trust: whatever it produces runs inside the sandbox, so
a bug in it makes a wrong program, not an escape. `nfrun` is a small example host. An
engine would load files the same way, with its own capabilities and limits.

## Source

A source file is `.nfahr`, and what `nfas` writes is a `.nfb` file. One statement per line. `;` and `#` start a comment. Any line can start with `name:`.

| Directive | Meaning |
|---|---|
| `.code`, `.data` | Which section follows. A file starts in `.code` |
| `.mem N` | Memory size in bytes. Without it, memory is exactly the data |
| `.io N` | The largest transfer `hostio` may make, in bytes |
| `.byte a, b` | Bytes, in `.data` |
| `.quad a` | Little-endian 64-bit values, in `.data` |
| `.ascii "text"` | Bytes of a string, in `.data`. Escapes: `\n \t \0 \\ \"` |
| `.zero N` | N zero bytes, in `.data` |
| `.keyslot S, literal, SRC` | Declares key slot `S` (slots count up from 0). `SRC` is `hex:` and 64 hex digits, or the path of a 32-byte key file. The runtime reads the key from the data section |
| `.reverse S, START, END` | Instructions `[START, END)` are a region, encrypted under slot `S`. `START` and `END` are `.code` labels or instruction indices. Regions may not overlap |

A label in `.code` names an instruction index, and a label in `.data` names a byte address.
The data section loads at address 0, and the rest of memory starts as zeros.

With at least one `.reverse`, nfas writes the version-2 file (see [the reverse runtime](design/reverse-runtime.md)): it encrypts each region with ChaCha20 and tags the ciphertext with Poly1305, so the file holds the regions and keys but not the plaintext of any region.

| Instructions | Meaning |
|---|---|
| `add sub mul and or xor shl shr ltu eq divu remu rA, rB, rC` | `rA := rB op rC`, unsigned |
| `slt sra divs rems rA, rB, rC` | The signed forms: `rB < rC`, shift keeping the sign, division and remainder |
| `mulhu rA, rB, rC` | `rA :=` the high 64 bits of the unsigned product |
| `cadd csub cmul rA, rB, rC` | Checked signed arithmetic. `rA :=` the result, or `Undefined`, -2^63, if either input is it or the result does not fit between -(2^63 - 1) and 2^63 - 1 |
| `sel rA, rB, rC, rD` | `rA := rC` if `rB` is not zero, else `rD`, with no branch. The encoding carries `rD` in the immediate |
| `li rA, imm` | `rA :=` imm, sign-extended |
| `mov rA, rB` | `rA := rB` |
| `sext8 sext16 sext32 rA, rB` | `rA :=` the low bits of `rB`, sign-extended |
| `zext32 rA, rB` | `rA :=` the low 32 bits of `rB` |
| `load8 load16 load32 load64 rA, rB, imm` | `rA :=` memory at `rB + imm`, little endian, zero-extended |
| `store8 store16 store32 store64 rA, rB, imm` | memory at `rB + imm :=` the low bytes of `rA` |
| `jmp target` | Jump |
| `bnz rA, target` | Jump if `rA` is not zero |
| `jal rA, target` | `rA :=` next instruction, then jump |
| `jr rA` | Jump to the instruction `rA` holds |
| `host cap` | Word call: `r1`, `r2` in and `r0` out |
| `hostio cap` | Byte call: see [the design](design/host-data.md) |
| `halt rA` | Stop, with `rA` as the exit code |
| `fadd fsub fmul fdiv rA, rB, rC` | IEEE 754 binary64, round to nearest. Any NaN result is the canonical NaN |
| `flt fle feq rA, rB, rC` | `rA :=` 1 or 0, and 0 if either is a NaN. Both zeros are equal |
| `fsqrt rA, rB` | Square root |
| `itof rA, rB` | Signed 64-bit integer to f64, rounded |
| `ftoi rA, rB` | f64 to signed 64-bit, truncated. A NaN gives 0, anything out of range the nearest value |
| `ftos rA, rB` | f64 to f32, in the low 32 bits with the top 32 zero |
| `stof rA, rB` | f32, in the low 32 bits, to f64 |

Dividing by zero traps, signed or not. `divs` rounds toward zero, and `rems` takes the sign
of the dividend. The most negative number divided by -1 gives itself, and its remainder is 0.
Shifts use the low 6 bits of `rC`.

Immediates that sign-extend must fit a signed 32 bits, so `li r1, 4294967295` is an error
rather than a program that holds -1. Larger constants are built with shifts.

A float is the 64 bits of its IEEE encoding, in the ordinary registers, so `li`, `mov` and
`load64` move floats. f32 arithmetic is `stof`, `stof`, `fadd`, `ftos`, which gives exactly the
f32 answer. **A float instruction needs the `f64` module**, and `nfas` declares it when the code
uses one. Without the module the same bytes trap `Illegal`.

### Vectors

The `v128` module adds sixteen vector registers `v0`–`v15` of 128 bits, which start as zeros. A
program reaches them only through these instructions, and the host never sees them. The lane type
follows the mnemonic: `.i8x16 .i16x8 .i32x4 .i64x2` for integers, `.f32x4 .f64x2` for floats.
Each instruction works lane by lane, lane 0 in the lowest bytes.

| Instructions | Meaning |
|---|---|
| `vadd vsub .iNxM vA, vB, vC` | Wrapping |
| `vmul.i16x8 vmul.i32x4 vA, vB, vC` | The low half of each product |
| `vshl vshr vsra .iNxM vA, vB, n` | Shift each lane by n, less than the lane width; `vsra` keeps the sign |
| `veq vlts vltu .iNxM vA, vB, vC` | All ones in the lane if true, else zero; `vlts` signed |
| `vadd vsub vmul vdiv .f32x4 .f64x2 vA, vB, vC` | As the scalar instructions, lane by lane |
| `vsqrt .f32x4 .f64x2 vA, vB` | Square root |
| `vlt vle veq .f32x4 .f64x2 vA, vB, vC` | All ones if true, else zero; false if either is a NaN |
| `vand vor vxor vandn vA, vB, vC` | 128-bit; `vandn` is `vB and not vC` |
| `vsel vA, vB, vC` | `vA := (vB and vA) or (vC and not vA)`: the mask is the destination |
| `vmov vA, vB` | Copy |
| `splat.L vA, rB` | Every lane `:=` the low bytes of `rB` |
| `extract.L rA, vB, n` | `rA :=` lane n, zero-extended |
| `insert.L vA, rB, n` | Lane n `:=` the low bytes of `rB` |
| `shuf vA, vB, sel` | 32-bit lane k `:=` lane `(sel >> 2k) & 3` of `vB` |
| `swz vA, vB, vC` | Byte k `:=` byte `vC[k]` of `vB`, or 0 if that is 16 or more |
| `vload vA, rB, imm` | `vA :=` the 16 bytes at `rB + imm` |
| `vstore vA, rB, imm` | the 16 bytes at `rB + imm := vA` |

`.L` is one of the integer lane types. f32 lanes are computed as the scalar instructions would
compute them: widened, the f64 operation, narrowed. **A vector instruction needs the `v128` module,
and a float one the `f64` module too**; `nfas` declares both as the code needs them.

**Capabilities are not declared.** `host` and `hostio` name theirs in the instruction, so
`nfas` requests exactly the ones the code uses.

## The file

Every number is little endian. [fileScript.sml](../hol/fileScript.sml) is the definition.

| Offset | Bytes | Field |
|---|---|---|
| 0 | 4 | Magic, `NFAH` |
| 4 | 4 | Version, 1 |
| 8 | 8 | Code length, in instructions |
| 16 | 8 | Memory size, in bytes |
| 24 | 8 | I/O buffer size, in bytes |
| 32 | 8 | Capabilities requested |
| 40 | 8 | Data length, in bytes |
| 48 | 8 | Optional modules it needs, one bit each: 1 is `f64`, 2 is `q64`, 4 is `v128` |
| 56 | 4 each | Capabilities, strictly increasing |
| | 8 each | Code |
| | | Data |

The sections must end exactly at the end of the file, and the data must fit in memory. Code
is not validated, because bad bytecode traps.

## Loading a file in your own host

The loader is `hol/vm/nfrun.pnk`, proved against `fileScript.sml`, and `build/nfrun` is that loader compiled. A file only requests:
the loader holds the request against what the host allows, and refuses the whole file if any capability is not allowed. Choose the
limits as what you are willing to allocate, because a file picks its own memory size up to them.
