<h1><img src="../docs/logo/nanofahr-mark.svg" alt="" height="32"> The debugger</h1>

A debugger for the Fahr family that drives the proven VM one step at a time and steps **backward**
as readily as forward. The design is [docs/design/debugger.md](../docs/design/debugger.md).

This directory holds the engine — the bytecode-level core. It calls the C API
([`../hol/vm/rt/nf_vm.h`](../hol/vm/rt/nf_vm.h)) `nf_step` once per step and reads the instance's
own bytes back, so there is no second execution engine to trust. Time travel is **record and
replay**: checkpoints every K steps plus a recorded host oracle, so any earlier state is
reconstructed exactly by replaying forward from the nearest checkpoint.

| File | What |
|---|---|
| [`nfdbg.h`](nfdbg.h) | the engine API: open, step/continue/breakpoint/inspect, seek/reverse-step/reverse-continue, and the source-level calls |
| [`nfdbg.c`](nfdbg.c) | the engine, including the `.nfdbg` reader and source-level projection |
| [`nfdbg-format.md`](nfdbg-format.md) | the `.nfdbg` debug-info format `frc`/`mfc`/`nfas` emit |
| [`nfdbg_cli.c`](nfdbg_cli.c) | the `nfdbg` CLI: loads a `.nfb` (+`.nfdbg`) and serves the stdio wire protocol |
| [`nfdbg-wire.md`](nfdbg-wire.md) | the wire protocol the DAP adapter sits on |
| [`demo.c`](demo.c) | a worked session: run a loop, walk it backward, seek, reverse-continue |
| [`test/nfdbg_test.c`](test/nfdbg_test.c) | differential test (reconstruction + host oracle) and a source-level test |
| [`test/cli_test.sh`](test/cli_test.sh) | drives the wire protocol over a pipe and checks the replies |

**Source level.** With a `.nfdbg` sidecar loaded (`nfdbg_load_debug`), the engine reports the source
span of the current pc, the enclosing function, named locals read against the live registers and
memory, and source-line stepping forward and back. `nfas … -g` emits a reference sidecar for
hand-written nanoFahr; `frc`/`mfc` emit the full one (see the format spec).

**The wire protocol.** `build/nfdbg program.nfb [program.nfb.nfdbg]` (`make cli`) reads one command
per line and writes one JSON object per line — the boundary a Node DAP adapter wraps (`stepBack` →
`rstep`, `reverseContinue` → `rcontinue`, `supportsStepBack: true`). See
[`nfdbg-wire.md`](nfdbg-wire.md).

Still to come (see the design doc): the Node DAP adapter (with the editor extensions),
memory-delta checkpoints, and the reconstruction-faithfulness theorem.

## Building

The engine builds on the embedding VM. Build that first from the repository root:

```bash
make lib CAKE=/path/to/dir/holding/cake
```

Then here:

```bash
make test    # build and run the differential + oracle test
make demo    # build and run the worked session
```
