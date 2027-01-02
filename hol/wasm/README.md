<h1><img src="../../docs/logo/nanofahr-mark.svg" alt="" height="32"> WebAssembly, in HOL4</h1>

**Built. Proved: `compile_prog_correct`, that code `pan_to_wasm` compiles runs as its Pancake does; and `nfrun_file_correct`, that
the bytes of `runner/nfrun.wasm` decode to a module that does what `main_correct` says of `nfrun.pnk`. microFahr's `mfc --target
web` runs it in a page.** The aim, as [webassembly.md](../../docs/design/webassembly.md) says, was to compile the Pancake the
runner is written in to WebAssembly, and prove the result runs as the Pancake does, so a web page runs the proved runner and not
the tested C in `web/`.

| File | What it is |
|---|---|
| `wasmLangScript.sml`, `wasm_sem_commonScript.sml`, `wasmSemScript.sml`, `ancillaryOpsScript.sml` | A WebAssembly 1.0 syntax and functional big-step semantics, from CakeML's `wasm` branch (commit `41bf4ae`). Changes are marked `nanoFahr:` |
| `panToWasmScript.sml` | `pan_to_wasm`: the runner's Pancake subset to WebAssembly |
| `panToWasmProofScript.sml` | Expressions: `compile_exp_correct`, the code for an expression pushes the word Pancake's `eval` gives |
| `panToWasmMemScript.sml` | Memory: Pancake's words and WebAssembly's bytes stay the same memory through stores and host calls |
| `panToWasmStmtScript.sml` | Statements: `compile_prog_correct`. Where Pancake's `evaluate` ends without an error and without running out of clock, the compiled code ends the same way, with the same memory, variables and host state, and at least as much clock left |
| `wasmDecodeScript.sml` | The binary format, as a decoder: the module that a file's bytes are, and the state an instance of it starts in |
| `panToWasmModuleScript.sml` | A whole program as a module: its functions, its imports, and its starting state, whose memory is all 0. `module_call`: calling a function of the module does what the Pancake does |
| `panToWasmChecksScript.sml` | Fails the build if any theorem here rests on a cheat, an oracle or an axiom |
| `runner/` | The runner's module. `nfrunWasmCodeScript.sml` compiles `nfrun.pnk`, the VM, the f64 module, the prepared interpreter and the v128 module, 57 functions, by evaluation. `nfrunWasmBytesScript.sml` writes its bytes and proves what they decode to. `nfrunWasmScript.sml` proves `nfrun_wasm_correct` and `nfrun_file_correct` |
| `test/` | The semantics run against node's engine on random programs: `test/semantics.py`. The module run by node on whole files: `test/run.sh` |

`compile_prog_correct` starts from related states: `glob` (memory, host and code match, Pancake's addresses in memory are
multiples of 8, and WebAssembly's memory is under 4 GiB) and `locs` (every variable is a word, in a local of its own).
`module_call` shows that a module starts in such a state. Neither says anything about runs that Pancake's clock cuts short.

**The runner.** `nfrun_wasm_correct` is `main_correct` for the module: instantiated with `nw` words of memory and its `main`,
function 10, called, it calls `done` with the outcome `nfrun_out` gives for the file, then returns 0 or ends as the host ends it.
So the same `nfrun_out_safe` holds of it as of the native runner. It assumes what `nfrun_compiled_correct` assumes of the host,
that the file and what it asks for fit in the memory, and that the memory is under 4 GiB. The clock it asks for is finite, since a
program's fuel is, and an engine has none.

**The file.** `nfrun_file_correct` says the same of the bytes of a `.wasm` file: `dec_module` decodes them to the module, for
every size of memory from 0 to 65,535 pages of 64 KiB, and with any custom sections after them, such as the one that holds a
program. The size is in the bytes in three places of a fixed length, twice as the memory's size and once as the address `TopAddr`
is compiled to, and `runner/nfrun_wasm.h` says where, so a file for another size is this one with those bytes changed.
`runner/nfrun.wasm`, for one page, is 20,140 bytes. What writes the bytes is not trusted, since the theorem is about what it
wrote. What is trusted is that `dec_module` reads the format as a browser does, and that the bytes in the file are the ones in the
theorem. `test/run.sh` runs the module under node, with the size set for each file, on 12,037 whole files, and every answer is the
HOL4 reference's.

**Changes to the semantics.** The original has no imported functions. Here a function index below the number of imports is a host
call with Pancake's `ExtCall` behaviour: four i32 arguments, two byte arrays read from memory, `call_FFI`, the second array written
back. A host call that ends the program gives `RFinal`. From `ancillaryOps`, only what the semantics uses is kept; its theorems,
four of them cheated in the original, and `load_store`, also cheated, are left out.

The original's `Loop` did not follow the WebAssembly specification, and is changed to: falling off the end of the body leaves the loop,
where the original repeated it, and a repeat keeps the stack below the loop, which the original lost. A host call's array of length 0
is empty whatever its pointer, as in Pancake.

Three more differences are corrected, all in what the compiled code does not use. `ctz` and `clz` of 0 gave one less than the width.
Dividing by zero was invalid where WebAssembly traps, and the most negative number divided by -1 gave a result where it traps. A branch
to a function's own body was invalid where WebAssembly returns.

**What the semantics leaves trusted.** That it is WebAssembly's: the browser runs the module by the WebAssembly specification, and
this semantics is meant to agree with the specification on the instructions the compiled code uses. That is read and tested, not proved.
Validation is not modelled. A module the browser refuses does not run at all.

**The test.** `test/semantics.py` makes random programs, runs each in the semantics, by `EVAL` inside the logic, and in node,
whose engine is Chrome's, and compares how it ended, its result, memory, globals and host calls. They agree on 3,000 programs of
only the instructions `pan_to_wasm` emits, and on 3,000 of every instruction but the two named below, more than 260,000
instructions in all. It fails if an instruction or a kind of trap never comes up. With the original's `Loop`, or any of three of
the other corrections undone, it fails. It covers what it generates: small programs, 64 bytes of memory, no `call_indirect` or
`return_call_indirect`, and one engine. In `test/`, with `HOLDIR` and `CAKEMLDIR` set:

```
$HOLDIR/bin/Holmake wasmEvalTheory
python3 semantics.py --emitted      # only the instructions pan_to_wasm emits
python3 semantics.py                # every instruction but the two above
```

## Licence of the files from CakeML

The four semantics files are from CakeML, under this licence:

```
BSD 3-Clause License

Copyright (c) 2026, Anthony Fox, Google LLC, Ramana Kumar, Magnus Myreen, Michael Norrish, Scott Owens, Yong Kiam Tan, and other contributors listed at https://cakeml.org

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this
   list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.

3. Neither the name of the copyright holder nor the names of its
   contributors may be used to endorse or promote products derived from
   this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```
