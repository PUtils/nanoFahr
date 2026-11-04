# Assembly and the .nf file

Assemble a program, then run it. The runner refuses a file that asks for a capability you
did not allow.

```bash
build/nfas examples/sieve.nfs -o sieve.nf
```

```bash
build/nfrun --allow 1 sieve.nf
```

`nfas` is outside what you have to trust: whatever it produces runs inside the sandbox, so
a bug in it makes a wrong program, not an escape. `nfrun` is a small example host. An
engine would load files the same way, with its own capabilities and limits.

## Source

One statement per line. `;` and `#` start a comment. Any line can start with `name:`.

| Directive | Meaning |
|---|---|
| `.code`, `.data` | Which section follows. A file starts in `.code` |
| `.mem N` | Memory size in bytes. Without it, memory is exactly the data |
| `.io N` | The largest transfer `hostio` may make, in bytes |
| `.byte a, b` | Bytes, in `.data` |
| `.quad a` | Little-endian 64-bit values, in `.data` |
| `.ascii "text"` | Bytes of a string, in `.data`. Escapes: `\n \t \0 \\ \"` |
| `.zero N` | N zero bytes, in `.data` |

A label in `.code` names an instruction index, and a label in `.data` names a byte address.
The data section loads at address 0, and the rest of memory starts as zeros.

| Instructions | Meaning |
|---|---|
| `add sub mul and or xor shl shr ltu eq divu remu rA, rB, rC` | `rA := rB op rC`, unsigned |
| `slt sra divs rems rA, rB, rC` | The signed forms: `rB < rC`, shift keeping the sign, division and remainder |
| `mulhu rA, rB, rC` | `rA :=` the high 64 bits of the unsigned product |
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

Dividing by zero traps, signed or not. `divs` rounds toward zero, and `rems` takes the sign
of the dividend. The most negative number divided by -1 gives itself, and its remainder is 0.
Shifts use the low 6 bits of `rC`.

Immediates that sign-extend must fit a signed 32 bits, so `li r1, 4294967295` is an error
rather than a program that holds -1. Larger constants are built with shifts.

**Capabilities are not declared.** `host` and `hostio` name theirs in the instruction, so
`nfas` requests exactly the ones the code uses.

## The file

Every number is little endian. `theories/File.v` is the definition.

| Offset | Bytes | Field |
|---|---|---|
| 0 | 4 | Magic, `NFAH` |
| 4 | 4 | Version, 1 |
| 8 | 8 | Code length, in instructions |
| 16 | 8 | Memory size, in bytes |
| 24 | 8 | I/O buffer size, in bytes |
| 32 | 8 | Capabilities requested |
| 40 | 8 | Data length, in bytes |
| 48 | 8 | Optional modules it needs, one bit each: 1 is `f64`, 2 is `q64` |
| 56 | 4 each | Capabilities, strictly increasing |
| | 8 each | Code |
| | | Data |

The sections must end exactly at the end of the file, and the data must fit in memory. Code
is not validated, because bad bytecode traps.

## Loading a file in your own host

`nf_file.h` lists the steps, and `tools/nfrun.c` is a worked example. A file only requests:
`nf_grant` holds the request against the table you pass, and refuses the whole file if any
capability is not allowed. Choose the limits you pass to `nf_parse` as what you are willing
to allocate, because a file picks its own memory size up to that limit.
