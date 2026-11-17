# Carrying the Pancake VM's theorems to the compiled code

**Status: scoped 2026-11-16, first prototype in [`hol/vm/compiled`](../../hol/vm/compiled/nfrunCodeScript.sml).** Step 1 of "After
the VM's floats: what is left before retiring" in [the rewrite's plan](hol4-rewrite.md). Every VM theorem is about Pancake's
semantics; CakeML's `pan_to_target_compile_semantics` (`pancake/proofs/pan_to_targetProofScript.sml`, pin v3479) carries a program's
`semantics_decls s «main» pan_code` to `machine_sem mc ffi ms`. This page says what joins `main_correct` to that theorem, what is done,
and what is left.

## The theorem it ends in

    machine_sem mc ffi ms ⊆ extend_with_resource_limit' (option_lt stack_max (SOME (FST (read_limits …))))
                              {semantics_decls s «main» nfrun_decls}

The compiled runner, started in a machine state `ms` the loader set up, behaves as the Pancake program does, or stops early for lack
of stack or heap. `semantics_decls` is then `Terminate Success` or `Terminate (FFI_outcome e)` with the io events of the one run
`main_correct` describes: the @args, @allow and @file calls, the host calls and @done.

## 1. From `evaluate` to `semantics_decls` (done)

CakeML has no lemma that turns one terminating `evaluate` into `semantics`; it has the clock lemmas that make one easy
(`evaluate_min_clock` and `evaluate_add_clock_or_timeout` in `panPropsTheory`). [`nfrunCodeScript.sml`](../../hol/vm/compiled/nfrunCodeScript.sml) proves:

- **`semantics_main`:** if `«main»` is `([], body, One)` in `s.code` and `evaluate (body, s with <| clock := k; locals := FEMPTY |>)`
  ends in `SOME (Return (ValWord w))` or `SOME (FinalFFI e)` with state `t`, then `semantics s «main»` is `Terminate Success
  t.ffi.io_events` or `Terminate (FFI_outcome e) t.ffi.io_events`. One run is enough: at any other clock the call either times out
  or gives the same result and the same FFI state.
- **`nfrun_semantics_decls`:** the same for `semantics_decls s «main» nfrun_decls`, from a run of `main_body` in `s with <| structs :=
  []; code := nfrun_table; clock := k; locals := FEMPTY |>`, for any `s` with `s.code = FEMPTY`.

`main_correct` gives exactly that run. Its result is `FST (main_end …)`, which `outcome_def` makes `SOME (Return (ValWord 0w))` or
`SOME (FinalFFI out)`, so both cases of the lemma are needed and suffice. Its `core_in t.code`, `float_in t.code` and `nfrun_in
t.code` are `nfrun_table_holds`. Its clock hypotheses go away: `semantics` ranges over every clock, so the joining theorem picks one
above `main_correct`'s bound (that bound depends only on the file, through `parse`). What is left of this part is the few lines that
instantiate `main_correct`, once the float work has fixed its statement.

## 2. The code side conditions (done, except compilation)

`nfrun_decls` is the whole program as one declaration list: `MAP fdecl (nfrun_code ++ core_code ++ float_code)`, built from the
constants `nfrunProg`, `vmProg` and `vmFloatProg` already define, so the theorems are about the same bodies the VM proofs are about.
Order does not matter: `pan_globals$compile_top` finds `«main»` by name. Each condition is proved by evaluation in under a second:

| Condition | Theorem |
|---|---|
| `pancake_good_code` (every `Panop` has two arguments) | `nfrun_good_code` |
| `distinct_params (functions …)` | `nfrun_distinct_params` |
| `ALL_DISTINCT (MAP FST (functions …))` | `nfrun_names_distinct` |
| `size_of_eids … < dimword` | `nfrun_eids`: there are no exception declarations |
| `globals_size`, `globals_allocatable`'s `decs_stcnames … ≠ NONE` | `nfrun_stcnames`, `nfrun_dec_shapes`, `nfrun_globals_size`: no structs, no globals, so `globals_size = 0` |
| the declarations evaluate | `nfrun_evaluate_decls`: to `s with code := s.code \|++ functions nfrun_decls` |

**Compilation succeeding,** `compile_prog_max c mc nfrun_decls = (SOME (bytes, bitmaps, c'), stack_max)`, is the one condition not yet
discharged. It cannot be taken from `cake --pancake`, for two reasons:

- `cake` runs `pan_to_target$compile_prog`, not `compile_prog_max`. The two share their passes, but `compile_prog` also moves `main`
  first, names the functions and records exports, and no CakeML theorem says the bytes agree.
- `nfrun.pnk` is not the program the proofs are about: `nfrunParseLib` replaces `TOPADDR` with Pancake's `TopAddr`, which v3479's lexer
  cannot spell. `cake` on the text would reject an undeclared variable or compile something else.

So the bytes have to be computed in the logic, from `nfrun_decls`, and the binary built from that result. CakeML already does this for
its own source programs (`cv_translator/eval_cake_compileLib.sml`); the Pancake runner follows the same path with a different front:

1. `pan_to_word$compile_prog ARMv8 nfrun_decls` by `EVAL`: **10 seconds, 1.6 GB**, measured. (CakeML has no cv translation of the
   Pancake passes; one would be faster but is not needed at this size.)
2. `to_livesets_0_arm8` by `cv_eval`, CakeML's external register allocator (`reg_allocComputeLib.get_oracle_raw`, unverified, its
   colouring checked in the logic by `oracle_colour_ok`), then `from_word_0_arm8` with that oracle by `cv_eval`. Both are
   cv-translated in `backend_arm8_cvTheory`, built in the pin. Measured: see below.
3. A lemma, like `backend_asm`'s local `from_word_0_thm`, that `from_word_0_arm8 (set_oracle c col, wprog, LN) = SOME (bytes, …)`
   gives `compile_prog_max (set_oracle c col) mc nfrun_decls = (SOME (bytes, bm, c'), _)`. `compile_prog_max` is `word_to_word`,
   `word_to_stack` and `from_stack` with names `LN`, which is `from_word_0` with names `LN`; `stack_max` is only named, never computed.
   The oracle is part of the configuration, and `backend_config_ok` does not mention it
   (`backend_config_ok_with_word_to_word_conf_updated`).
4. `cv_arm8_export` to write the assembly file from the same bytes, linked with `rt/nfrt.c` in place of `cake`'s output.

The measured run of step 2 is recorded below under **Compile experiment**.

## 3. The target: Arm64

`cake --pancake --target=arm8` is what the trial and the test harness use, the development machine is Arm64, and CakeML has
everything needed for it: `arm8_configProofTheory` (`compiler/backend/arm8/proofs/arm8_configProofScript.sml`) proves
`arm8_backend_config_ok : backend_config_ok arm8_config arm8_backend_config`, `arm8_machine_config_ok : is_arm8_machine_config mc ⇒
mc_conf_ok mc` and `arm8_init_ok : is_arm8_machine_config mc ⇒ mc_init_ok arm8_config arm8_backend_config mc`; the cv translation is
`cv_translator/backend_arm8_cvTheory`. With the oracle set, `backend_config_ok` still holds by
`backend_config_ok_with_word_to_word_conf_updated`; `mc_init_ok` does not read the oracle either. `ISA ≠ Ag32` and
`OPTION_ALL … c.lab_conf.ffi_names` (`arm8_backend_config` has `ffi_names = NONE`) are by evaluation. `cake` itself compiles Pancake
with `gc_kind := None` (`pancake_backend_conf`); `backend_config_ok` does not read `gc_kind`, so either configuration works, and the
one used must be the one the bytes are computed with. x86-64 has the same three lemmas in `x64_configProofTheory` and would follow the
same steps.

## 4. The start state

`pan_to_target_compile_semantics` is stated for any Pancake state `s` that matches `ms`. Each of its hypotheses about `s`, and what
`main_correct` needs of the state `t = s with <| structs := []; code := nfrun_table; clock := k; locals := FEMPTY |>`:

| `pan_to_target_compile_semantics` | `main_correct` | Status |
|---|---|---|
| `s.code = FEMPTY`, `s.globals = FEMPTY`, `s.eshapes = FEMPTY`, `s.locals = FEMPTY` | `t.locals = FEMPTY`; `core_in`, `float_in`, `nfrun_in t.code` | Done: `nfrun_evaluate_decls`, `nfrun_table_holds`; `Call` empties the locals |
| `semantics_decls s «main» pan_code ≠ Fail` | — | Done, from `nfrun_semantics_decls` |
| `globals_size = 0`, so `s.top_addr = s.base_addr + 8 * heap_len` | `t.top_addr = t.base_addr + n2w (8 * nw)` | Direct, with `nw = heap_len` |
| `s.memaddrs = addresses base heap_len` | every word address below `8 * nw` is in `memaddrs` | Easy: induction on `addresses` |
| `heap_len = w2n (ptr2 − base) DIV 8`, `base <₊ ptr2` | `w2n base + 8 * nw < 2⁶⁴` | Easy: `base + 8 * heap_len ≤ ptr2` with no wrap |
| `base_addr = get_reg ms len_reg`; `pan_installed`'s `byte_aligned (t.regs r1)` with `r1 = find_name reg_names 2 = len_reg` | `aligned 3 base_addr` | Probably direct; to check through `good_init_state` |
| `pan_installed`: the machine's memory is `wlab_wloc o s.memory` on `s.memaddrs` | every address in `memaddrs` holds a `Word` | `s.memory` is free in the theorem: take the machine's words. To check that the loader leaves `Word`s, not `Loc`s, in the heap |
| `mc.target.config.big_endian = s.be` | `t.be = F` | Arm64 is little-endian: by evaluation |
| `s.ffi = ffi`, the FFI of `machine_sem` | `host_ok`, `fills … «args» ab`, `«allow»`, `«file»` on the oracle | Stay hypotheses: they are the C side's contract (`rt/nfrt.c`), trusted as the host is |
| — | `le64 ab 48 = LENGTH fb`, `le64 ab 56 = LENGTH allow`, `LENGTH ab = 64`, lengths below 2⁵⁶ | Stay hypotheses on what the C side sends |
| — | `320 + … ≤ 8 * nw`, and for an accepted file that its tables and memory fit in `8 * nw` | **Hard, or kept.** `main` checks both and reports status 2 when they fail, but `main_correct` assumes they hold and `nfrun_out` does not model the refusal. Either prove those branches (a new case in `nfrun_out`, and `main_correct` for it), or keep the hypothesis: the theorem then covers files that fit in the heap the C side gives |
| — | clock above the run's bound | Gone: chosen by `semantics` |
| — | every fetched instruction `implemented` | Replaced by `ieee_ops` in the float work; nothing for this step |
| `0w <₊ len_reg <₊ ptr2`, `adj_ptr2 ≤₊ ptr2 ≤₊ adj_ptr4`, the `max_heap_limit` bounds, `aligned (shift + 1) (ptr2 − len_reg)`, `pan_installed` | — | Stay hypotheses about `ms`: how the OS and CakeML's startup code lay out the program, as in every CakeML end-to-end theorem |

**What looks hard:** the memory-fit branches of `main`, if they are to be proved rather than assumed; and checking that the heap
`pan_installed` describes holds `Word`s, which needs a look at `good_init_state`. Everything else is direct or stays a hypothesis that
CakeML's own end-to-end theorems also keep.

## Compile experiment

Run 2026-11-16 on the development machine (Arm64, 16 GB), with `arm8_backend_config` and names `LN`, from a script outside the
build (not yet a theory):

| Stage | Time |
|---|---|
| `pan_to_word$compile_prog ARMv8 nfrun_decls` by `EVAL` | 10 s |
| `cv_trans_deep_embedding` of the word program | 7 s |
| `to_livesets_0_arm8` by `cv_eval_raw` | 11 min |
| register allocation (`get_oracle_raw Irc`) | 4 s |
| `from_word_0_arm8` by `cv_eval_raw` | 1 h 43 min |

Peak memory was 3.3 GB. Of the 1 h 55 min wall time, 12 min was user time and 1 h 42 min system time. Another HOL build was running
at the same time, so the run was probably slowed by memory pressure, and a run on a quiet machine should be faster. The result is
a cv term of size 276,089, about the size bytes and bitmaps would give, where `NONE` would be one number, so compilation almost
certainly succeeded. This is not yet checked: the script stopped before turning the cv result back into `SOME (bytes, …)`.
Running it again as a theory does that check, and fails if the result is `NONE`. `from_word_0_arm8` dominates; if it stays slow,
`eval_cake_compileLib`'s own route (`cv_eval_raw` with `abbrev_inside`, as for CakeML's bootstrap) is the model to follow.

## What is left, in order

1. Run the in-logic compilation as a theory: the bytes as a constant, and `compile_prog_max (set_oracle arm8_backend_config col) mc
   nfrun_decls = (SOME (bytes, bm, c'), _)` from the cv result.
2. Instantiate `pan_to_target_compile_semantics` at `arm8_config`, the arm8 lemmas and `nfrun_decls`, leaving the `ms` hypotheses.
3. Join it to `main_correct` through `nfrun_semantics_decls` and the start-state lemmas above, after the float work fixes
   `main_correct`'s statement.
4. Build the runner from the exported bytes, and run the test vectors against that binary (step 4 of the plan).
