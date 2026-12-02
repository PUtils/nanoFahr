<h1><img src="../../docs/logo/nanofahr-mark.svg" alt="" height="32"> WebAssembly, in HOL4</h1>

**In progress. `panToWasmProof` proves `compile_exp_correct`: every expression pan_to_wasm compiles pushes the word Pancake evaluates it to. Statements, calls and the whole runner are not done.** The aim, as
[webassembly.md](../../docs/design/webassembly.md) says: compile the Pancake the runner is written in to WebAssembly, and prove the
result runs as the Pancake does, so a web page runs the proved runner and not the tested C in `web/`.

| File | What it is |
|---|---|
| `wasmLangScript.sml`, `wasm_sem_commonScript.sml`, `wasmSemScript.sml`, `ancillaryOpsScript.sml` | A WebAssembly 1.0 syntax and functional big-step semantics, from CakeML's `wasm` branch (commit `41bf4ae`). Changes are marked `nanoFahr:` |
| `panToWasmScript.sml` | `pan_to_wasm`: the runner's Pancake subset to WebAssembly |
| `panToWasmProofScript.sml` | Its correctness against `panSem` |

**Changes to the semantics.** The original has no imported functions. Here a function index below the number of imports is a host
call with Pancake's `ExtCall` behaviour: four i32 arguments, two byte arrays read from memory, `call_FFI`, the second array written
back. A host call that ends the program gives `RFinal`. From `ancillaryOps`, only what the semantics uses is kept; its theorems,
four of them cheated in the original, and `load_store`, also cheated, are left out. Its `ctz` gives 63 for 0, where WebAssembly gives
64; the compiled code uses neither `ctz` nor `clz`.

The original's `Loop` did not follow the WebAssembly specification, and is changed to: falling off the end of the body leaves the loop,
where the original repeated it, and a repeat keeps the stack below the loop, which the original lost. A host call's array of length 0
is empty whatever its pointer, as in Pancake.

**What the semantics leaves trusted.** That it is WebAssembly's: the browser runs the module by the WebAssembly specification, and
this semantics is meant to agree with the specification on the instructions the compiled code uses. That is read, not tested: running
the semantics and an engine on the same programs is still to do. Validation is not modelled. A module the
browser refuses does not run at all.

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
