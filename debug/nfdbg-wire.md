<h1><img src="../docs/logo/nanofahr-mark.svg" alt="" height="32"> The <code>nfdbg</code> wire protocol</h1>

The engine's external interface: `build/nfdbg program.nfb [program.nfb.nfdbg]` reads one **command
per line** on standard input and writes one **JSON object per line** on standard output. It is the
boundary the DAP adapter sits on — the trusted engine and VM stay in C, and the editor glue (a
small Node adapter translating DAP ⇆ these commands) stays in JavaScript next to the LSP. It is
also usable by hand.

Commands are whitespace-separated. Numbers may be decimal or `0x`-hex. A *step* numbers the machine
states (step 0 is the start; step N is after N instructions); the *frontier* is the furthest step
reached. Stepping or seeking at or below the frontier is exact replay; beyond it is genuine
execution. No host is installed, so `host`/`hostio` answer 0 with no output (recorded, so time
travel stays exact).

On start the engine prints a banner: `{"nfdbg":1,"has_debug":<bool>,"status_name":"..."}`.

| Command | Reply |
|---|---|
| `state` | `{"step","frontier","pc","fuel","status","status_name","halt"}` |
| `regs` | `{"regs":[… 16 …]}` |
| `reg <i>` | `{"reg","value"}` |
| `mem <addr> <len>` | `{"addr","len","bytes":[…]}` (len capped at 4096), or `{"error":"range"}` |
| `step [n]` | run `n` instructions (default 1), then `state` |
| `continue` (`c`) | run until a breakpoint or not-running, then `state` |
| `break <instr>` / `unbreak <instr>` | `{"ok":true}` |
| `seek <step>` | reconstruct the exact state at `step`, then `state`; `{"error":"range"}` past the frontier |
| `rstep` | reverse one step, then `state` |
| `rcontinue` | reverse to the latest breakpoint before now, then `state` |
| `stepline` / `rstepline` | step a source line forward / back (needs debug info), then `state` |
| `src` | `{"src":{"file","path","line","col","end_line","end_col"}}` or `{"src":null}` |
| `func` | `{"func":"name"}` or `{"func":null}` |
| `locals` | `{"locals":[{"name","type","value","in_reg","reg"}]}` |
| `frame` | `{"ret_reg":<n>}` (the producer's return register, or −1) |
| `quit` (`q`) | exit |

`src`, `func`, `locals` and `frame` are empty/null without a `.nfdbg` sidecar; everything else works
at the bytecode level regardless.

## The DAP mapping

A DAP adapter wraps this: `stepBack`→`rstep`, `reverseContinue`→`rcontinue`, `next`/`stepIn`→
`stepline`/`step`, `setBreakpoints`→`break` (resolving source lines through the sidecar),
`stackTrace`/`scopes`/`variables`→`func`/`locals`/`regs`/`mem`, and it advertises
`supportsStepBack: true`. Keeping that translation in the adapter leaves this protocol small and
language-agnostic.

## Example

```
$ build/nfas examples/sieve.nfahr -o sieve.nfb -g
$ build/nfdbg sieve.nfb sieve.nfb.nfdbg
{"nfdbg":1,"has_debug":true,"status_name":"running"}
src
{"src":{"file":0,"path":"examples/sieve.nfahr","line":11,"col":9,"end_line":11,"end_col":19}}
break 7
{"ok":true}
continue
{"step":6,"frontier":6,"pc":7,"fuel":99999994,"status":0,"status_name":"running","halt":0}
frame
{"ret_reg":15}
rstep
{"step":5,"frontier":6,"pc":4,"fuel":99999995,"status":0,"status_name":"running","halt":0}
quit
```
