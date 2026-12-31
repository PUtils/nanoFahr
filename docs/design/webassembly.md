<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> WebAssembly</h1>

**Status: 2026-12-06. The proved route chosen, (d), below, is built in `hol/wasm`: the runner is compiled to a `.wasm` file, and
the file's bytes are proved to do what the native runner does. microFahr's `mfc --target web` uses it. The tested route, (a),
`web/`, stays as `mfc --web c`.**

The proved runner is Arm64 code, and CakeML has no WebAssembly backend, so nothing proved runs in a web page. This page records what
was measured, the routes to a page, what each costs, and which is recommended for a proved one. [TRUST.md](../../TRUST.md#what-a-web-page-has-and-does-not-have)
says what the built route establishes.

## Measured

**microFahr's compiler, `mfc`, builds for WebAssembly unchanged.** emscripten 6.0.13 compiles its C, with nanoFahr's `nfas` inside,
with no warning, to a 180 KB module. Under node, its output for every example in `microFahr/examples` is byte for byte the native
mfc's, as assembly and as `.nfb`, and it passes microFahr's `tests/parse.py` and `tests/check.py` (102 programs accepted, 186
refused). It needs a file system, so it needs emscripten's JavaScript runtime, which gives one in memory in a page: standalone
WebAssembly under wasmtime has no `fopen`, and `chmod` and `remove` are imports WASI does not have. It cannot build a native
executable in a page, as the runners it carries are Arm64 code, but it can write `.nfb` and the web build below.

**The C VM runs correctly as WebAssembly.** The C VM of the retired Rocq version, at the tag `rocq-c-final`, implements the same
machine: `hol/machineScript.sml` has not changed since. Compiled by emscripten's clang, it agrees with the HOL4 reference and with the
proved Pancake VM on all 20,571 conformance vectors, under wasmtime and under node; and `web/nfweb.c`, the runner around it, agrees
with the HOL4 reference on 12,037 whole files, as the module a page runs, under node. node's engine is Chrome's.

**Speed.** On a 480 million step loop: 6.5 ns a step as WebAssembly under node, 5.5 ns compiled natively by clang. The proved
prepared interpreter runs at 2.2 to 3.2 ns ([speed.md](speed.md)), so a page is about twice as slow as the native runner.
microFahr's `examples/fire.mfahr` shows about 18 frames a second in a page in Chrome; its native window is capped at 60, and was not
timed here.

## The routes

| Route | Proved | Work | Speed |
|---|---|---|---|
| **(a)** The C VM, compiled to WebAssembly, tested against the machine | Nothing about the code that runs | Done: `web/` | 6.5 ns a step |
| **(b)** CakeML's WebAssembly backend, compiling `nfrun.pnk` as it is | As on Arm64: `nfrun_compiled_correct` again, relative to a WebAssembly semantics | Little here, once the backend exists; the backend itself is unfinished | That of CakeML's code, probably near the native runner |
| **(c)** A translator backend from NTL to WebAssembly, beside backends A and B | The translated program, relative to a WebAssembly semantics | A backend proof of our own, the size of backend B's | Near native code, as backend B's prototype |
| **(d)** A compiler from the runner's Pancake to WebAssembly, `pan_to_wasm` | As on Arm64: the runner's theorems carry over, relative to a WebAssembly semantics | One compiler proof, for a small subset of Pancake | That of the prepared interpreter, compiled |

### (a) The C VM: built

`web/nf_vm.c` is the retired VM, unchanged. `web/nfweb.c` is `nfrun.pnk`'s `main` written again in C: the same parse, checks in the
same order, the same grant, and the same report to the host. It runs in slices, so a page stays responsive, and a host call can pause
it until the next frame. Built with no C library it is a 7 KB module that imports three functions from the page and nothing else.

It rests on the C, on clang's WebAssembly backend and on the browser's engine, all tested and none proved. The browser's sandbox is
around it, so a bug in the VM is bounded by what the page can do; it is not bounded by the capabilities the program was granted.
[c-vm-conformance.md](c-vm-conformance.md) says exactly what is tested and what is proved for this route and for Plan 9's, and how
the testing is kept honest.

### (b) CakeML's WebAssembly backend

CakeML has a `wasm` branch (github.com/CakeML/cakeml, branch `wasm`, last commit 2026-03-02, 388 commits ahead of `master` and 2,909
behind). It holds:

- `wasmLangScript.sml`: an AST for WebAssembly 1.0 with tail calls, without floats.
- `wasmSemScript.sml`: a functional big-step semantics of the instructions. Its own status file says whole-module semantics and
  initialisation are not done.
- `wbfScript.sml`: the binary encoding, with some decoders and their theorems missing.
- `stack_to_wasmProofScript.sml`: the correctness proof of a pass from stackLang, 3,416 lines, with 9 cheats: `While`, `JumpLower`,
  `Raise`, `FFI`, `Tick`, `LocValue`, `BitmapLoad`, `Halt` and one more inside a proof. The pass's top-level `stack_to_wasm` in
  `stack_to_wasmScript.sml` is still a placeholder that emits `Nop; Unreachable`.
- `cake_to_wasmScript.sml`: the whole compiler from CakeML source, through `to_stack`.

Pancake reaches stackLang through `pan_to_word` and `word_to_stack`, so a finished pass would take `nfrun.pnk` to WebAssembly with no
change to it. That stackLang is 64-bit while WebAssembly's memory is 32-bit addressed is visible in the pass, and the VM uses no
floats of the target, its floats being integer code. `FFI` is one of the open cases, and the runner needs it for every host call.

No other WebAssembly semantics is in HOL4. WasmCert (Isabelle/HOL and Rocq) mechanises WebAssembly 1.0 and beyond, with a verified
interpreter, but a theorem there cannot be joined to one here without moving between provers.

### (c) A translator backend

NTL ([translator.md](translator.md)) is in `hol/tr`: its syntax and semantics, and `translate_run`, that a translated program runs as
the machine does. A backend W from NTL to WebAssembly would sit beside backend A (to Pancake) and backend B (to Arm64). Its proof is
against a WebAssembly semantics in HOL4, which would be CakeML's `wasmSem` or one of our own, and it needs the host calls, fuel and
traps that backend B needs. The structured control flow of WebAssembly, blocks and loops with no arbitrary jumps, makes one NTL block
per pc a `br_table` dispatch loop, as backend A's.

The translation runs ahead of time, in mfc, so a page carries WebAssembly made for its program, and no interpreter.

### (d) Pancake to WebAssembly: chosen

Every theorem about the VM and the runner is about Pancake's semantics. A compiler from that Pancake to WebAssembly, proved against a
WebAssembly semantics, keeps all of them, and the module a page runs becomes the proved runner. The runner uses little of Pancake:
words only, no structs, globals or exceptions; loads and stores of words and bytes; `if`, `while`, `break`, `continue`; calls that
return one word; `ExtCall`. Pancake's control flow is structured, as WebAssembly's is, so a `while` is a `block` around a `loop`, and
the proof needs none of the stack frames and labels that CakeML's stackLang to WebAssembly pass handles. Both semantics
take a clock tick for a call and for each pass of a loop, Pancake's `While` before the body and WebAssembly's `loop` after it.

It is built in [hol/wasm](../../hol/wasm/README.md): CakeML's WebAssembly semantics from its `wasm` branch, with imported
functions added as Pancake's `ExtCall`, and `pan_to_wasm`, proved correct by `compile_prog_correct`. The semantics agrees with
node's engine on random programs, by `hol/wasm/test`. The runner is compiled by it in the logic, and `nfrun_file_correct` is
`main_correct` for the bytes of the resulting file, 16 KB, read by a decoder of the binary format. Under node the file gives the
HOL4 reference's answer on 12,037 whole files. What stays trusted is the semantics and the decoder, as WebAssembly's, and the
browser's engine, as the CPU is on Arm64.

It is faster than the C VM, since it runs the prepared interpreter. Seconds under node 22, the best of 3 on an Apple M1 Pro with
other work running, the two in turn in one process:

| `bench/programs` | Proved module | C VM, `web/` |
|---|---|---|
| sieve | 1.16 | 2.33 |
| matmul | 1.42 | 2.45 |
| fib | 1.84 | 2.97 |
| hash | 1.00 | 2.71 |

microFahr's `mfc --target web` loads it, with `--web worker`, the default, or `--web jspi`, for how a page runs a call that has to
wait for the screen: in a web worker, which needs the page to be cross-origin isolated, or through JavaScript Promise Integration,
where a browser has it. `--web c` keeps the C runner of (a). A proved page never falls back to the C one.

## Recommendation

**Superseded by (d), chosen after this was written; kept for the record.** **For a proved page, (b) first.** It proves the most for the least work here: the runner already compiles through stackLang, and the
theorem would be `nfrun_compiled_correct` once more, as for any new CakeML target. Its cost is CakeML's backend, which is unfinished,
and outside this project's control. Contributing to it is possible: of the open cases, `FFI` and `Halt` are the ones the runner needs
first, and the rest are cases of a simulation proof already set up.

**(c) later, for speed,** once backend A is done and NTL is settled, reusing whichever WebAssembly semantics (b) brings. It removes the
interpreter, which (b) keeps.

**Keep (a) meanwhile, labelled as tested.** Its tests stay in `web/test/run.sh`, so it cannot drift from the machine unnoticed, and a
page made with it says it is not proved. When (b) exists, the page loads that runner instead, behind the same three imports.

## Open decisions

1. **The route to a proved page:** decided, (d).
2. **The option's name in mfc,** `--target web`, and what it writes: `index.html` and `NAME.wasm` in a directory, `web` by default.
3. **Whether a page made by (a) may be published as a nanoFahr program,** or only as a preview, since nothing about it is proved.
4. **Input in a page:** today a program that reads gets the text typed into an input box before it runs, and then its end.
