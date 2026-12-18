<h1><img src="../docs/logo/nanofahr-mark.svg" alt="" height="32"> The <code>.nfdbg</code> debug-info format</h1>

Version 1. The sidecar a compiler emits next to a `.nfb` so the debugger can work at the source
level: which source position each instruction came from, which registers and memory slots hold
which named variables over which range of the code, and how the code is grouped into functions.
The debugger ([`../debug`](.)) runs fully **without** it, at the bytecode level; with it, the
source level switches on. It is consumed by the debugger engine and by the DAP adapter; produced
by `frc`, `mfc` and, as a reference, `nfas` (`nfas … -g`).

The format is **line-oriented text**, UTF-8, so it is trivial to emit from C and to read in both
the C engine and the JavaScript adapter without a JSON parser. One record per line. Fields are
separated by runs of spaces or tabs. A `#` as the first non-space character makes the line a
comment. A blank line is ignored. **A reader ignores a record type it does not know**, so later
versions may add records without breaking old readers.

Numbers are decimal. Instruction indices and source lines/columns count as the rest of the
toolchain counts them: an instruction index is the one `pc` holds (0-based); a source line is
1-based; a column is a 1-based character (not byte) offset. A *scope* `[lo, hi)` is a half-open
range of instruction indices.

## Records

The first record must be the version:

```
nfdbg 1
```

| Record | Meaning |
|---|---|
| `nfdbg 1` | format version; first line |
| `producer <text…>` | the compiler and version, e.g. `producer frc 0.7`; `<text…>` is the rest of the line |
| `target code_len <n>` | the `.nfb` this describes has `<n>` instructions; the engine checks it against the loaded code |
| `target hash <algo>:<hex>` | optional; a hash of the `.nfb` (e.g. `sha256:…`) to catch a stale sidecar |
| `file <id> <path…>` | a source file; `<id>` is a small integer naming it in later records; `<path…>` is the rest of the line |
| `filehash <id> <algo>:<hex>` | optional; a hash of that source file, to catch edited sources |
| `line <instr> <file> <line> <col> <end_line> <end_col>` | the source span instruction `<instr>` came from |
| `fun <entry> <lo> <hi> <file> <line> <name…>` | a function: entry instruction, instruction range `[lo,hi)`, where it is declared, and its name |
| `var <lo> <hi> reg <n> <type> <name…>` | a variable in register `<n>` over instructions `[lo,hi)` |
| `var <lo> <hi> mem <base> <off> <size> <type> <name…>` | a variable in memory: `<size>` bytes at `base<base> + <off>`, or at absolute data address `<off>` when `<base>` is `-1` |
| `frame <key>=<value> …` | how this producer makes calls (see *The call stack*) |

### `line` — the line table

One `line` record begins a run that holds until the next `line` record (run-length encoding): if
instruction 5 has a `line` record and 6, 7 do not, then 6 and 7 share instruction 5's span. `line`
records **must** be in ascending `<instr>` order. Many instructions may share a source position,
and one position may recur in several runs. `<col>`/`<end_col>` may both be `0` when the producer
tracks lines only.

A reader maps a pc to a source span by taking the last `line` record whose `<instr>` is `≤ pc`.

### `var` — variables

`<type>` is a short tag the adapter renders by: `i8 i16 i32 i64 u8 u16 u32 u64` for integers, `f64`
for a float, `ptr` for an address, and `@<name>` for a named struct or enum the producer defines
elsewhere (type detail beyond rendering width is the producer's concern, not the engine's). The
`<name…>` is the rest of the line, so it may contain spaces.

**An array** is a `mem` variable whose `<type>` is its element's tag: `<size>` is the whole array in bytes, so the
count is `<size>` divided by the element's width. **What a variable points at** is told in the same tag, as `ptr`
joined to an element's tag and a count, with no new tag:

```
type  = scalar | "ptr" | "ptr:" elem [ "*" count ] | "@" name
elem  = scalar | "@" name
count = digits | "?"
```

`ptr:i64*16` is an address of 16 `i64`s, `ptr:@Point` the address of one `Point`, and `ptr:u8*?` an address of
`u8`s whose count the producer does not know. The variable's own location holds the address, a word, as for `ptr`.
A tag is one token with no spaces, at most 63 bytes. A reader that knows only `ptr` takes the part before `:`. A variable's location holds it only
within `[lo, hi)`; a register or slot reused for another variable appears as a second `var` record
over a disjoint range.

### `fun` and the call stack

nanoFahr has **no hardware call stack**: `jal rA, t` writes the return instruction index into
register `A` and jumps; `jr rA` jumps to the index in `A`. How a return index is saved and a frame
is laid out is therefore a *compiler convention*, not part of the machine. So this format does not
fix one convention. Each producer **declares its own** in `frame` records, and the debugger
reconstructs a logical call stack best-effort from the pc, the `fun` ranges, and the declared
convention. Keys are producer-defined; suggested ones:

```
frame ret_reg=1          # the register jal writes the return index to
frame fp_reg=14          # a frame-pointer register, if the convention keeps one
frame stack=mem          # frames live in the instance's memory
```

With no `frame`/`fun` information the engine shows a single frame (the current function, or none).
The nanoFahr reference emitter (`nfas`) emits `fun` records from code labels, and a `frame` record
whenever the code makes calls: `frame convention=jal ret_reg=<n>` when every `jal`/`jr` uses the
same register `<n>`, or `frame convention=jal` when they vary (the debugger then reads the register
from each `jal`/`jr`). Code with no `jal`/`jr` declares no frame.

## A tiny example

For a two-line source compiled to five instructions:

```
nfdbg 1
producer nfas 1
target code_len 5
file 0 countdown.nfahr
line 0 0 1 1 1 12
line 2 0 2 1 2 20
fun 0 0 5 0 1 main
```

Instructions 0–1 came from source line 1, instructions 2–4 from line 2, and the whole program is
the function `main`.

## Emitting and consuming

- **`nfas`** emits the reference sidecar with `-g` (writing `<output>.nfdbg`): a `file` record for
  the input, a `line` record per source line, a `fun` record per code label, and a `frame` record
  when the code uses `jal`/`jr`.
- **`frc` / `mfc`** emit the full sidecar — `var` records with real names and types, and `frame`
  records for their calling convention — behind their own flag, independent of their other output.
- **The engine** loads it with `nfdbg_load_debug`; the source-level API (current span, locals,
  functions, line stepping) is then available. The format is checked against the loaded code
  (`target code_len`), and a mismatch is reported rather than silently misdirecting.
