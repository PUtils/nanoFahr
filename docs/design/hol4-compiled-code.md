<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> Carrying the Pancake VM's theorems to the compiled code</h1>

**Status: done 2026-11-18. `nfrun_compiled_correct` in [`hol/vm/compiled/nfrunCompiledScript.sml`](../../hol/vm/compiled/nfrunCompiledScript.sml).**
This is step 1 of "After the VM's floats: what is left before retiring" in [the rewrite's plan](hol4-rewrite.md).

Every VM theorem is about Pancake's semantics. CakeML's `pan_to_target_compile_semantics` (`pancake/proofs/pan_to_targetProofScript.sml`,
pin v3479) carries a program's `semantics_decls s «main» pan_code` to `machine_sem mc ffi ms`. This page says how `main_correct` is joined
to that theorem, and what is left as a hypothesis.

## The theorem

    is_arm8_machine_config mc ⇒
    ∃c'. FST (compile_prog_max nfrun_config mc nfrun_decls) = SOME (nfrun_bytes, nfrun_bitmaps, c') ∧
      ∀ms s nw ab allow fb …. (hypotheses below) ⇒
        ∃ffi0. ffi0.oracle = s.ffi.oracle ∧
          machine_sem mc s.ffi ms ⊆ extend_with_resource_limit' (…) {nfrun_behaviour ab allow fb ffi0}

`nfrun_bytes` is the Arm64 machine code of the whole runner: `vm.pnk`, `float.pnk`, `fast.pnk` and `nfrun.pnk`. The logic computed it.

Started in a machine state `ms` that the loader and CakeML's start-up code have set up, that code does one of two things:

- it behaves as `main` does;
- or it stops early for lack of stack or heap.

`nfrun_behaviour` is what `main` does: the run `nfrun_out` describes, followed by @done. It starts from `ffi0`, the FFI state after the
@args, @allow and @file calls. `nfrun_out_safe`, in `nfrunSafe`, says what that run is: one of

- a rejected file;
- a refused grant;
- a run of `loaded_prog` that `file_safety` holds of.

## How it is put together

Four theories in [`hol/vm/compiled`](../../hol/vm/compiled), in build order.

### `nfrunCode`: the program, and `semantics_decls` from one run

`nfrun_decls` is the whole program as one declaration list: `MAP fdecl (nfrun_code ++ core_code ++ float_code ++ fast_code)`. It is built from the
constants that `nfrunProg`, `vmProg` and `vmFloatProg` define, so it has the same bodies the VM proofs are about.

Each code side condition is proved by evaluation:

- `pancake_good_code`;
- distinct names and parameters;
- no exception declarations;
- no structs or globals, so `globals_size = 0`.

`semantics_main` turns one terminating `evaluate` of `main`'s body into `semantics`. CakeML has no such lemma, but its clock lemmas
make one easy. `nfrun_semantics_decls` does the same for `semantics_decls` of the program.

### `nfrunCompile`: compilation, in the logic

`cake --pancake` cannot supply the bytes, for two reasons:

- It runs `compile_prog`, not `compile_prog_max`.
- `nfrun.pnk`'s text is not the program the proofs are about. `nfrunParseLib` reads `TOPADDR` as Pancake's `TopAddr`, which v3479's
  lexer cannot spell.

So `nfrun_decls` goes through CakeML's backend by evaluation, as `cv_translator/eval_cake_compileLib.sml` does for CakeML's own
programs. [`panCompileLib`](../../hol/vm/compiled/panCompileLib.sml) does it for any Pancake program, a translated file included:

1. `pan_to_word` by `EVAL`.
2. The rest by `cv_eval` of `backend_arm8`'s functions, which CakeML specialised to Arm64.
3. Register allocation is computed outside the logic by `reg_allocComputeLib`, which is unverified. `from_word_0` checks the
   colouring inside the logic, so it is not trusted.

The result is `nfrun_from_word_0`: 37,484 bytes of code and 173 bitmap words, as constants. The theory also writes
`nfrun_compiled.S`, the assembly of the same constants, which `cv_arm8_export` prints, as `cake` does.

The build takes about 5 minutes and 2.7 GB of memory, most of it loading CakeML's theories. The experiment of 2026-11-16 took
2 hours because the machine was swapping.

The theory's HTML rendering is switched off (`TheoryPP.include_html_docs`), as CakeML does. With it on, the build writes 6.7 GB.

### `arm8Backend`: the specialised backend is the backend

`backend_arm8` defines each backend function again, with `arm8_config` put in, so that `cv_eval` can run it. CakeML keeps the link to
the originals only for its own source compiler (`compile_cake_arm8_thm`). A Pancake program enters at `from_word_0`, which has no such
link. So this theory proves all 32 specialised functions equal to the originals at `arm8_config`, from `inst_select_exp` to
`from_word_0`:

- each by the original's own induction, or by none if it is not recursive;
- `enc_lines_again` and `remove_labels_loop` by plain inductions.

It also restates `backend_asm`'s local lemmas, which tie `backend_asm$from_word_0` to `backend$from_word_0`.

`compile_prog_max_arm8` then follows: what `from_word_0_arm8` gives for a Pancake program is what `compile_prog_max` gives. That needs
two facts:

- `perf_calls` is false;
- `from_stack` does not read the word configurations, which the two paths leave different.

### `nfrunCompiled`: the join

- **`nfrun_compile`:** compilation succeeds, with the bytes above.
- **`nfrun_config_ok`:** the configuration lemmas, from `arm8_configProofTheory`, carried to the configuration with the oracle set.
- **The start state:**
  - `addresses` holds every word below the top (`words_in_addresses`), but not the top (`top_not_in_addresses`);
  - `heap_fits`: the heap does not wrap.
- **The two heap facts** that `main_correct` needs, proved rather than assumed:
  - `installed_base_aligned`: the heap's base is 8-byte aligned. `pan_installed` has the start-up code leave its heap register
    `byte_aligned`, `mc_init_ok` makes that register `len_reg`, and `target_state_rel` makes it the machine's `len_reg`;
  - `pan_memory_words`: every heap address holds a `Word`, since Pancake's `word_lab` has no other constructor.
- **`nfrun_semantics`:** `main_correct` run at a clock above its bound, which depends only on the file, gives `semantics_decls`.

The theory ends by checking that these theorems rest on no cheat and no oracle, as `vmSys` does.

## What stays a hypothesis

**The machine layout.** These are `pan_to_target_compile_semantics`'s own hypotheses about `ms`, and every CakeML end-to-end theorem
keeps them:

- the registers bounding the heap;
- the stack limits;
- `pan_installed`.

`aligned 3 s.base_addr` and that every heap address holds a `Word`, which earlier versions assumed, follow from these and are proved.

**The C side's contract,** trusted as the hosts are:

- `host_ok` of the oracle;
- that @args, @allow and @file fill their buffers;
- the lengths in @args.

**That the file and what it asks for fit in the heap.** `main` checks this and reports status 2 when it fails, but `main_correct`
assumes it, and `nfrun_out` does not model the refusal.

**Trusted, as in all of CakeML:**

- the assembly printer and start-up code (`export_arm8`);
- the assembler and linker that turn `nfrun_compiled.S` into a binary.

## Tested

`hol/vm/test/run.sh` builds a binary from `nfrun_compiled.S`, when it is there. It links that binary with the same C test FFI as
`cake`'s build and runs `files.py` on all 12,037 files. What the binary hands @done, the registers and the memory agree with the C
loader and VM on every file.

This binary is built from the proved program, so it needs no `TOPADDR` substitution: the `cake` build replaces it with a fixed
`@base + 512 MiB`.

## Not covered

- The test harnesses for `vm.pnk` alone and for `vm_sys_run` are still compiled by `cake`. They test the Pancake. The theorem is
  about the runner.
- `rt/nfrt.c`, the real C side, is linked with `nfrun_compiled.S` as `build/nfrun`, and passes `tests/asm.py`. It is not proved.
