(* api.pnk as one Pancake program, api_decls: main and the four exported entries
   (nf_pk_step, nf_pk_run, nf_pk_run_slow, nf_pk_sys_run), with the VM's vm.pnk, the
   f64 module float.pnk, the prepared interpreter fast.pnk and the system runner
   sys.pnk, and what pan_to_target_compile_semantics asks of the program that does
   not depend on the machine: the code side conditions, discharged by evaluation; the
   declarations evaluating to a code table that holds all of them; and semantics_decls
   from one run of main's body. The first step of carrying main_correct to the compiled
   code; see docs/design/hol4-compiled-code.md and docs/design/hol4-call-from-c.md.

   Mirrors nfrunCode. The one difference: the four nf_pk_* are exported, so api_fdecl
   marks them export:=T (the code table drops the export flag), and the table also holds
   sys.pnk, which nfrun does not use. *)
Theory apiCode
Ancestors
  panSem panLang panProps pan_globals pan_to_wordProof pan_to_targetProof
  vmProg vmFloatProg vmVecProg fastProg vmSysProg apiProg
Libs
  preamble

(* ---- The program ---- *)

(* The four entries api.pnk exports; their declarations carry export:=T, which is what
   pan_to_target emits a C entry trampoline for. Every other function is internal. *)
Definition is_api_export_def:
  is_api_export (n:mlstring) <=>
    n = «nf_pk_step» \/ n = «nf_pk_run» \/ n = «nf_pk_run_slow» \/ n = «nf_pk_sys_run»
End

Definition api_fdecl_def:
  api_fdecl ((n, ps, b, r) : mlstring # (mlstring # shape) list # 64 panLang$prog # shape) =
    Function <| name := n; inline := F; export := is_api_export n; params := ps; body := b; return := r |>
End

(* The C API's functions, then the VM's, the f64 module's, the v128 module's, the prepared interpreter's and
   the system runner's. The order is free, the names being distinct. *)
Definition api_decls_def:
  api_decls = MAP api_fdecl (api_code ++ core_code ++ float_code ++ vec_code ++ fast_code ++ sys_code)
End

Theorem functions_api_fdecl:
  !l. functions (MAP api_fdecl l) = l
Proof
  Induct >> TRY PairCases >> simp[functions_def, api_fdecl_def]
QED

Theorem api_functions:
  functions api_decls = api_code ++ core_code ++ float_code ++ vec_code ++ fast_code ++ sys_code
Proof
  rewrite_tac[api_decls_def, functions_api_fdecl]
QED

Theorem every_is_function:
  !l. EVERY is_function (MAP api_fdecl l)
Proof
  Induct >> TRY PairCases >> simp[api_fdecl_def, is_function_def]
QED

(* ---- The code side conditions, by evaluation ---- *)

val prog_defs = [api_decls_def, api_code_def, core_code_def, float_code_def, vec_code_def, fast_code_def, sys_code_def];
val body_defs =
  List.concat (map (fn thy => List.mapPartial (fn (n, th) => if String.isSuffix "_body_def" n then SOME th else NONE)
                              (DB.definitions thy)) ["vmProg", "vmFloatProg", "vmVecProg", "fastProg", "vmSysProg", "apiProg"]);

Theorem api_names_distinct:
  ALL_DISTINCT (MAP FST (functions api_decls))
Proof
  rewrite_tac[api_functions, api_code_def, core_code_def, float_code_def, vec_code_def, fast_code_def, sys_code_def] >> EVAL_TAC
QED

Theorem api_distinct_params:
  distinct_params (functions api_decls)
Proof
  rewrite_tac[api_functions, api_code_def, core_code_def, float_code_def, vec_code_def, fast_code_def, sys_code_def, distinct_params_def] >>
  EVAL_TAC
QED

(* The export markers are concrete (is_api_export on each name) and the entries' signatures
   are word-shaped, so EVAL discharges pancake_good_code's export conditions along with the rest. *)
Theorem api_good_code:
  pancake_good_code api_decls
Proof
  rewrite_tac (pancake_good_code_def :: prog_defs) >> rewrite_tac body_defs >> EVAL_TAC >> simp_tac (srw_ss()) []
QED

Theorem api_eids:
  size_of_eids api_decls = 0
Proof
  rewrite_tac[api_decls_def, size_of_eids_def] >>
  `!l. FILTER is_exn_decl (MAP api_fdecl l) = []` suffices_by simp[] >>
  Induct >> TRY PairCases >> simp[api_fdecl_def, is_exn_decl_def]
QED

Theorem api_stcnames:
  decs_stcnames [] api_decls = SOME []
Proof
  irule decs_stcnames_only_functions2 >> simp[api_decls_def, every_is_function]
QED

Theorem api_dec_shapes:
  dec_shapes api_decls = []
Proof
  rewrite_tac[api_decls_def] >>
  `!l. dec_shapes (MAP api_fdecl l) = []` suffices_by simp[] >>
  Induct >> TRY PairCases >> simp[api_fdecl_def, dec_shapes_def]
QED

(* No globals, so the compiler sets none aside below the top of memory. *)
Theorem api_globals_size:
  SUM (MAP (size_of_sh_with_ctxt (THE (decs_stcnames [] api_decls))) (dec_shapes api_decls)) = 0
Proof
  simp[api_dec_shapes]
QED

(* ---- The code table the declarations build ---- *)

Theorem evaluate_decls_api_fdecl:
  !l s. EVERY (\(n, ps, b, r). EVERY (is_wf_shape s.structs o SND) ps /\ is_wf_shape s.structs r) l ==>
        evaluate_decls s (MAP api_fdecl l) = SOME (s with code := s.code |++ l)
Proof
  Induct >- simp[evaluate_decls_def, FUPDATE_LIST_THM, state_component_equality] >>
  PairCases >> simp[api_fdecl_def, evaluate_decls_def, FUPDATE_LIST_THM] >> strip_tac >> fs[]
QED

Theorem api_wf_shapes[local]:
  EVERY (\(n, ps, b, r). EVERY (is_wf_shape [] o SND) ps /\ is_wf_shape [] r)
        (api_code ++ core_code ++ float_code ++ vec_code ++ fast_code ++ sys_code)
Proof
  rewrite_tac[api_code_def, core_code_def, float_code_def, vec_code_def, fast_code_def, sys_code_def] >> EVAL_TAC
QED

Theorem api_evaluate_decls:
  s.structs = [] ==> evaluate_decls s api_decls = SOME (s with code := s.code |++ functions api_decls)
Proof
  strip_tac >> rewrite_tac[api_functions, api_decls_def] >> irule evaluate_decls_api_fdecl >>
  asm_rewrite_tac[api_wf_shapes]
QED

(* The table holds each function as its own file gives it. *)
Theorem alookup_app6:
  ALL_DISTINCT (MAP FST (a ++ b ++ c ++ v ++ d ++ e)) /\
  (ALOOKUP a n = SOME x \/ ALOOKUP b n = SOME x \/ ALOOKUP c n = SOME x \/ ALOOKUP v n = SOME x \/
   ALOOKUP d n = SOME x \/ ALOOKUP e n = SOME x) ==>
  ALOOKUP (a ++ b ++ c ++ v ++ d ++ e) n = SOME x
Proof
  rw[] >> irule ALOOKUP_ALL_DISTINCT_MEM >> simp[] >> imp_res_tac ALOOKUP_MEM >> simp[]
QED

Definition api_table_def:
  api_table = FEMPTY |++ functions api_decls
End

Theorem api_table_flookup[local]:
  FLOOKUP api_table n = ALOOKUP (api_code ++ core_code ++ float_code ++ vec_code ++ fast_code ++ sys_code) n
Proof
  `ALL_DISTINCT (MAP FST (api_code ++ core_code ++ float_code ++ vec_code ++ fast_code ++ sys_code))`
    by metis_tac[api_names_distinct, api_functions] >>
  rewrite_tac[api_table_def, FLOOKUP_FUPDATE_LIST, api_functions] >>
  drule alookup_distinct_reverse >> disch_then (fn th => rewrite_tac[th]) >> CASE_TAC >> simp[FLOOKUP_DEF]
QED

Theorem api_table_holds:
  core_in api_table /\ float_in api_table /\ vec_in api_table /\ fast_in api_table /\ sys_in api_table /\ api_in api_table
Proof
  `ALL_DISTINCT (MAP FST (api_code ++ core_code ++ float_code ++ vec_code ++ fast_code ++ sys_code))`
    by metis_tac[api_names_distinct, api_functions] >>
  rw[core_in_def, float_in_def, vec_in_def, fast_in_def, sys_in_def, api_in_def, api_table_flookup] >> irule alookup_app6 >> simp[]
QED

Theorem api_table_main:
  FLOOKUP api_table «main» = SOME ([], main_body, One)
Proof
  `ALOOKUP api_code «main» = SOME ([], main_body, One)` by (rewrite_tac[api_code_def] >> EVAL_TAC) >>
  metis_tac[api_table_holds, api_in_def]
QED

(* ---- semantics from one run of main's body ---- *)

(* Calling main at one more tick than its body was run with gives what the body gave, with the locals emptied. *)
Theorem call_main[local]:
  FLOOKUP (s : (64, 'ffi) panSem$state).code «main» = SOME ([], body, One) /\
  panSem$evaluate (body, s with <| clock := k; locals := FEMPTY |>) = (SOME r, t) /\
  ((?w. r = Return (ValWord w)) \/ (?e. r = FinalFFI e)) ==>
  panSem$evaluate (Call NONE «main» [], s with clock := SUC k) = (SOME r, t with locals := FEMPTY)
Proof
  strip_tac >> imp_res_tac panSemTheory.evaluate_clock >> fs[] >>
  simp[Once panSemTheory.evaluate_def, lookup_code_def, dec_clock_def, FUPDATE_LIST_THM, fix_clock_def] >>
  `t with clock := t.clock = t` by simp[state_component_equality] >>
  gvs[shape_of_def, empty_locals_def]
QED

Theorem semantics_main:
  FLOOKUP (s : (64, 'ffi) panSem$state).code «main» = SOME ([], body, One) /\
  panSem$evaluate (body, s with <| clock := k; locals := FEMPTY |>) = (SOME r, t) /\
  ((?w. r = Return (ValWord w)) /\ res = Terminate Success t.ffi.io_events \/
   (?e. r = FinalFFI e /\ res = Terminate (FFI_outcome e) t.ffi.io_events)) ==>
  panSem$semantics s «main» = res
Proof
  strip_tac >> (
  `panSem$evaluate (Call NONE «main» [], s with clock := SUC k) = (SOME r, t with locals := FEMPTY)`
    by (irule call_main >> metis_tac[]) >>
  qabbrev_tac `t1 = t with locals := FEMPTY` >>
  `t1.ffi = t.ffi` by simp[Abbr `t1`] >>
  `r <> TimeOut` by (strip_tac >> gvs[]) >>
  `?k0. panSem$evaluate (Call NONE «main» [], s with clock := k0) = (SOME r, t1 with clock := 0)` by
    (qspecl_then [`Call NONE «main» []`, `s with clock := SUC k`, `SOME r`, `t1`] mp_tac
       (Q.GENL [`prog`, `s`, `q`, `r`] panPropsTheory.evaluate_min_clock) >> simp[]) >>
  `!k'' q' t'. panSem$evaluate (Call NONE «main» [], s with clock := k'') = (q', t') ==>
               q' = SOME TimeOut \/ q' = SOME r /\ t'.ffi = t.ffi` by
    (rpt strip_tac >>
     qspecl_then [`Call NONE «main» []`, `s with clock := k0`, `SOME r`, `t1`, `k''`, `q'`, `t'`] mp_tac
       (Q.GENL [`p`, `s`, `q`, `t`, `k`, `q'`, `t'`] panPropsTheory.evaluate_add_clock_or_timeout) >>
     simp[] >> rw[] >> simp[]) >>
  qpat_x_assum `Abbrev _` kall_tac >>
  simp[panSemTheory.semantics_def] >> IF_CASES_TAC
  >- (pop_assum strip_assume_tac >> Cases_on `panSem$evaluate (Call NONE «main» [], s with clock := k')` >>
      first_assum drule >> strip_tac >> gvs[]) >>
  DEEP_INTRO_TAC some_intro >> rw[]
  >- (first_x_assum drule >> rw[] >> gvs[]) >>
  qexistsl_tac [`SUC k`, `t1`] >> simp[])
QED

(* What pan_to_target_compile_semantics is about, from one run of main's body in the table the
   declarations build. api.pnk's main runs @nfbase to report @base and returns 0; api_table_holds
   discharges the core_in, float_in, vec_in, fast_in, sys_in and api_in the run needs. *)
Theorem api_semantics_decls:
  panSem$evaluate (main_body, (s : (64, 'ffi) panSem$state) with <| structs := []; code := api_table; clock := k; locals := FEMPTY |>) =
    (SOME r, t) /\ s.code = FEMPTY /\
  ((?w. r = Return (ValWord w)) /\ res = Terminate Success t.ffi.io_events \/
   (?e. r = FinalFFI e /\ res = Terminate (FFI_outcome e) t.ffi.io_events)) ==>
  semantics_decls s «main» api_decls = res
Proof
  strip_tac >> simp[semantics_decls_def, api_stcnames] >>
  qspec_then `s with structs := []` mp_tac (GEN_ALL api_evaluate_decls) >> simp[] >>
  disch_then (fn th => rewrite_tac[th]) >> simp[] >> rewrite_tac[GSYM api_table_def] >>
  irule semantics_main >> simp[api_table_main] >>
  `s with <|structs := []; code := api_table; clock := k; locals := FEMPTY|> =
   s with <|locals := FEMPTY; structs := []; code := api_table; clock := k|>` by simp[state_component_equality] >>
  fs[] >> metis_tac[]
QED
