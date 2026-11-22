<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> What Fahr needs from nanoFahr</h1>

**Status: a first measurement, and nothing here is decided.** So instructions get added on evidence
rather than on what seems likely.

`bench/needs/run.sh` runs the programs in `bench/needs/` and counts what executes. Each has its
MicroFahr-style source in a comment, compiled by hand the way a simple compiler would: `r0` returns,
`r1` to `r5` are arguments, `r6` to `r11` are temporaries, `r12` holds constants, `r14` is the stack
pointer and `r15` the return address.

## Nothing blocks MicroFahr

Every program ran and gave the right answer on today's instructions, so MicroFahr can be designed
without changing the machine. These need nothing new:

| Need | How, today | Instructions |
|---|---|---|
| Function calls and recursion | A convention over `jal`, `jr`, `load64` and `store64` | 17 per `fib` call, in `fib_call` |
| Function pointers | `li r15, back`, then `jr`, as `jal` only takes a fixed target | 2, against 1 for a fixed call, in `indirect_call` |
| Small struct values | A load and a store per word | 6 to copy 24 bytes, in `vec_add` |
| Borrows, and returning a struct | An address in a register | 27 per `add` call and assignment on a `Vec3`, in `vec_add` |
| `i32`, with an overflow check | Do it in 64 bits, `sext32`, `eq`, `bnz` | 3 for the check, in `i32_ops` |
| Floats, and large constants | `li` and `load64` from the data section | 2 for a constant, in `float_series` |
| Allocation with generations | A free list | 22 per allocate and free, with loop overhead, in `alloc_free` |
| Stack overflow | See below | 0 |

**The stack can check itself.** Put it at the bottom of memory, growing down. Going past address 0
wraps to a huge address, which is out of bounds and traps `MemFault`, with no check in the function and
nothing overwritten. `stack_trap` confirms it. Two limits: it is a trap, so it ends the program rather
than giving `Undefined`, and its size is set when the program is built, so a limit tweaked at runtime
needs a check per call.

## What it costs

| Candidate | Today | With an instruction | Can a translator recover it? |
|---|---|---|---|
| **Signed add overflow check, now `cadd`** | 6: `xor`, `xor`, `and`, `li`, `slt`, `bnz` | 1, and no branch: `cadd` gives `Undefined` | Probably not. C and Clight have no overflow flag to reach for. Not tried |
| **Generation check on a pointer** | 6: `shr`, `shl`, `shr`, `load64`, `eq`, `bnz` | Fewer, depending on the design | Partly: the shifts become a mask |
| **Constant in an arithmetic instruction** | 2: `li`, then the operation | 1 | Yes, already measured |
| **Compare and branch** | 2 | 1 | Yes, already measured |
| **Array element, `a[i]`** | 3: `li`, `shl`, `load64` | 1 | Yes, most likely |
| **Block copy** | 6 per 8 bytes, 3,077 for 4 KB in `copy_block` | About 1 | Only by recognising the loop, with a proof |

**How common these are,** as a share of instructions run:

| Program | `li` then used | Compare then `bnz` |
|---|---|---|
| `fib_call` | 23.5% | 5.9% |
| `sum_plain` | 25.0% | 12.5% |
| `sum_checked` | 17.6% | 17.6% |
| `ptr_raw` | 25.0% | 10.0% |
| `ptr_checked` | 17.2% | 10.3% |
| `indirect_call` | 29.0% | 6.4% |
| `alloc_free` | 14.0% | 4.8% |
| `float_series` | 12.5% | 12.5% |
| `vec_add`, `copy_block` | 0% | 0% |

**What the safety costs, in instructions:**

| Loop | Plain | Checked | Ratio |
|---|---|---|---|
| Sum an array, with bounds and overflow checks | 8 per element | 17 | 2.1x |
| Sum through pointers, with generation checks | 9 per element | 15 | 1.7x |

## What this suggests

**1. The overflow check was the strongest candidate, and is now `cadd`, `csub` and `cmul`.** If Fahr's integers are
checked by default, it runs on nearly every operation, and it is the one here a translator probably cannot recover.
Because `Undefined` is a reserved value that spreads, the check becomes part of the operation and is tested once,
where the value is used: `sum_cadd` takes 10 instructions per element, against 17 in `sum_checked` and 8 unchecked.

**2. The generation check costs more than first described.** It is one load and compare in spirit, but 6
instructions here, because the pointer has to be taken apart first. It is worth designing with Fahr's
pointers: a mask or a `zext48` would remove one, and a dedicated instruction would remove more.

**3. Constants in arithmetic are the most common by count, but this was already decided against.**
[The instruction list](instructions.md#left-out-on-purpose) leaves out `addi` and compare-and-branch
because fusion and translation remove the time. These counts do not overturn that, but they add something
it did not weigh: the pair still costs 2 units of fuel, and takes 16 bytes rather than 8. Whether that
matters depends on real fuel costs. A cost of 0 for `li` is not an option, since every instruction costs
at least 1, which `termination` relies on.

**4. Block copy should wait.** Its cost depends on the length, so it breaks the
[cost table](instructions.md#fuel-costs), which prices by opcode, and it would need a change to how fuel is
charged. It is also the one case here that is far cheaper as an instruction. Small structs, the common
case, do not need it. Whether large copies are common is what MicroFahr would show.

## What this does not show

- **These are counts, not time.** An instruction in a translated program can cost almost nothing.
- **I chose the programs and compiled them by hand.** A real compiler may do better or worse, and real
  programs will have a different mix. The percentages are not a forecast.
- **Not run:** signed multiply overflow, strings, hash tables, `clz` for allocator size classes, and
  anything using `gc`, SIMD or threads.
- **Regular Fahr's needs are mostly unknown here.** These programs are MicroFahr-sized.
