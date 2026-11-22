<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> Host calls that exchange data</h1>

**Status: implemented and proved.** See `theories/vst/Io.v`.

Today a host call passes two words and returns one, and the host never sees an
instance's memory. That is why its proofs are short, and why a plugin cannot send a
string. This adds byte buffers without giving up that property.

## The risk

Host APIs that take a pointer and a length are where sandboxes usually break. The common
failures are a host function trusting a length, reading past the block, or holding on to
a pointer into guest memory. So the host should never receive a pointer into guest
memory at all.

## Proposal: the VM copies, through a buffer the host owns

Each instance gets one I/O buffer, set up by the embedder before it starts: `io_buf`, of
`io_cap` bytes. It belongs to the VM and the host, and programs cannot address it.

A new instruction, `hostio cap` (opcode 65), takes its arguments in registers:

| Register | In | Out |
|---|---|---|
| `r0` | | Result word from the host |
| `r1` | Input address | Bytes the host returned |
| `r2` | Input length | |
| `r3` | Output address | |
| `r4` | Output limit | |
| `r5` | One argument word | |

The VM runs these steps in order:

1. Charge one unit of fuel, as for every instruction.
2. If the capability is not granted, trap `BadCap`.
3. If the input range or the output range is outside the instance's memory, trap
   `MemFault`.
4. If the input length or the output limit exceeds `io_cap`, trap `IoTooLarge`.
5. Copy the input into `io_buf`.
6. Call the host with the capability, the argument word, `io_buf`, the input length and
   the output limit.
7. If the host says it returned more than the output limit, trap `HostFault`.
8. Copy that many bytes from `io_buf` to the output address, and set `r0` and `r1`.

Everything that can be refused is refused before the host runs, so a trap in steps 2 to
4 has no side effects at all. The existing `host` instruction stays as it is, so simple
calls stay simple and its proofs are untouched.

## Why copying

| Option | Host sees guest memory? | Proof | Speed |
|---|---|---|---|
| **Copy through `io_buf`** | No | Host's footprint is its world and the buffer | One copy each way |
| Pass the host a checked pointer | Yes | Every host function must be proved not to overrun or retain it | No copy |
| Shared region both can map | Partly | Needs a concurrency-safe story for all access | No copy |

Copying also means a host function cannot race the guest if instances ever run on other
threads, because it never looks at guest memory. If large transfers turn out to be too
slow, a shared-region capability can be added later as its own feature, with its own
proofs.

Data larger than `io_cap` has to be sent in chunks. That is a protocol between a plugin
and the engine, so the VM does not need to know about it.

## What the model gains

The host's type in `Step.v` gains a second form: given a capability, a word, the input
bytes, an output limit and the world, it answers with a word, output bytes and a new world.

Existing theorems extend to cover `hostio`, and these are new:

- **Host input:** the host receives exactly the bytes in the input range, and nothing
  outside that range can affect what it is given.
- **Write confinement:** the only memory `hostio` changes is
  `[output address, output address + bytes returned)`, inside the block.
- **Refusal has no effect:** on a trap, memory, the world and the registers are unchanged,
  apart from the fuel charge and the status.
- **Bad hosts are contained:** a host claiming too many output bytes traps, and writes
  nothing to guest memory.

## What the C gains

- `nf_prog` gains `io_buf` and `io_cap`, and a host function type for byte calls.
- The non-overlap rules in `nf_vm.h` and `nf_check` extend to `io_buf`.
- `nf_check_system` must reject instances sharing an `io_buf`, because it is writable.
- Two copy loops with VST proofs, close to `nf_load` and `nf_store`.
- The host's specification owns its world and `io_buf`, and does not mention guest memory,
  so the frame rule shows it cannot touch it.

## Decisions to check

1. **Copy through a buffer**, not pointers. Recommended above.
2. **One fixed `io_cap` per instance**, chosen by the embedder, with no allocation in the
   VM. This keeps the VM free of an allocator, and bounds the work done per instruction.
3. **Flat fuel for now.** `hostio` costs 1 like everything else, so a program can force
   up to `2 * io_cap` bytes of copying per unit of fuel. That is bounded, but cheap for the
   attacker if `io_cap` is large. Charging by size belongs with real instruction costs in
   the speed milestone, and would change `fuel_decreases`. If plugins may be hostile before
   then, keep `io_cap` small.
4. **Traps stay final.** A plugin that passes a bad range is stopped, rather than being
   told about the error and left running. It keeps the model simple. Hosts can still report
   ordinary failures such as "file not found" through `r0`.

## Not solved here

Whether a host function is safe with the bytes it receives. A capability that parses a
file format, or builds a path from plugin input, can still have a bug of its own. That is
the most likely source of a future CVE in the engine, so capabilities should stay few and
small, and each should get its own specification.
