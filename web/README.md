<h1><img src="../docs/logo/nanofahr-mark.svg" alt="" height="32"> The VM for a web page</h1>

**Tested, not proved.** CakeML has no WebAssembly backend, so the proved runner cannot run in a browser. This directory is what
can: the C VM of the retired Rocq version, compiled to WebAssembly. [TRUST.md](../TRUST.md#what-a-web-page-has-and-does-not-have)
says what is established about it, and [webassembly.md](../docs/design/webassembly.md) the routes to a proved one.

| File | What it is |
|---|---|
| `nf_vm.c`, `nf_vm.h`, `nf_sqrt.c` | The VM, unchanged from the tag `rocq-c-final` but for comments and the defensive `nf_check` left out |
| `nfweb.c` | The runner: `hol/vm/nfrun.pnk`'s `main` in C, with the parse in `../tools/nf_file.c`, run in slices for a page |
| `test/` | The harnesses and `run.sh` |

`make web` builds `build/web/nfweb.wasm` with a clang that has the WebAssembly target and linker, emscripten's by default
(`WASM_CC`). It has no C library, and imports three functions from the page:

| Import | Is |
|---|---|
| `nfw_host(cap, a0, a1)` | A word call: returns the answer |
| `nfw_hostio(cap, arg, buf, in_len, out_limit, out_len)` | A byte call: the input is the start of `buf`, the output goes there, its length to `*out_len` |
| `nfw_done(kind, x, y, pc)` | The end, as `nfrun.pnk`'s `@done`: 0 and the status, halt value and pc; 1 and why it was refused; 2 if it does not fit |

The page copies the file into memory from `nfw_buffer`, calls `nfw_start`, then `nfw_run` until it returns 0. A host call may call
`nfw_pause` to end the slice, as a window does to wait for the next frame. microFahr's `host/web/page.html` is such a page.

`make web-test`, that is `web/test/run.sh`, checks it against the HOL4 reference (`NFHOL_REF`, as `hol/vm/test/run.sh` builds it):
the conformance vectors, `sel` included, through `nf_vm.c` natively and compiled to WebAssembly under node; whole files, `sel`
included, through `nfweb.c` natively and through `build/web/nfweb.wasm` under node; and the vectors against the proved Pancake VM
too, `hol/vm/test/vmtest`, when it is built. It needs clang, emscripten and node.

`web/test/run.sh --native` tests only the native C VM and needs just a C compiler, so `make test` runs it after building the
reference: the C-VM conformance is in the normal flow, and the C and the machine cannot drift apart unnoticed.
[../docs/design/c-vm-conformance.md](../docs/design/c-vm-conformance.md) states what is tested and what is proved here.
