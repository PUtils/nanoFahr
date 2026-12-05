(* The runner as one Pancake program, nfrun_decls, and what CakeML's pan_to_target_compile_semantics asks of it that does not depend on
   the machine it runs on: the code side conditions, discharged by evaluation; the declarations evaluating to a code table that holds
   vm.pnk, float.pnk, fast.pnk and nfrun.pnk; and semantics_decls of the program from one run of main's body. The first step of carrying
   main_correct to the compiled code; see docs/design/hol4-compiled-code.md. *)
Theory nfrunCode
Ancestors
  panSem panLang panProps pan_globals pan_to_wordProof pan_to_targetProof vmProg vmFloatProg fastProg nfrunProg
Libs
  preamble

(* ---- The program ---- *)

Definition fdecl_def:
  fdecl ((n, ps, b, r) : mlstring # (mlstring # shape) list # 64 panLang$prog # shape) =
    Function <| name := n; inline := F; export := F; params := ps; body := b; return := r |>
End

(* The runner's functions, then the VM's, the f64 module's and the prepared interpreter's. The order is free, the names being distinct. *)
Definition nfrun_decls_def:
  nfrun_decls = MAP fdecl (nfrun_code ++ core_code ++ float_code ++ fast_code)
End

Theorem functions_fdecl[local]:
  !l. functions (MAP fdecl l) = l
Proof
  Induct >> TRY PairCases >> simp[functions_def, fdecl_def]
QED

Theorem nfrun_functions:
  functions nfrun_decls = nfrun_code ++ core_code ++ float_code ++ fast_code
Proof
  rewrite_tac[nfrun_decls_def, functions_fdecl]
QED

Theorem every_is_function[local]:
  !l. EVERY is_function (MAP fdecl l)
Proof
  Induct >> TRY PairCases >> simp[fdecl_def, is_function_def]
QED

(* ---- The code side conditions, by evaluation ---- *)

val prog_defs = [nfrun_decls_def, nfrun_code_def, core_code_def, float_code_def, fast_code_def];
val body_defs =
  List.concat (map (fn thy => List.mapPartial (fn (n, th) => if String.isSuffix "_body_def" n then SOME th else NONE)
                                (DB.definitions thy)) ["vmProg", "vmFloatProg", "fastProg", "nfrunProg"]);

Theorem nfrun_names_distinct:
  ALL_DISTINCT (MAP FST (functions nfrun_decls))
Proof
  rewrite_tac[nfrun_functions, nfrun_code_def, core_code_def, float_code_def, fast_code_def] >> EVAL_TAC
QED

Theorem nfrun_distinct_params:
  distinct_params (functions nfrun_decls)
Proof
  rewrite_tac[nfrun_functions, nfrun_code_def, core_code_def, float_code_def, distinct_params_def] >> EVAL_TAC
QED

Theorem nfrun_good_code:
  pancake_good_code nfrun_decls
Proof
  rewrite_tac (pancake_good_code_def :: prog_defs) >> rewrite_tac body_defs >> EVAL_TAC >> simp_tac (srw_ss()) []
QED

Theorem nfrun_eids:
  size_of_eids nfrun_decls = 0
Proof
  rewrite_tac[nfrun_decls_def, size_of_eids_def] >>
  `!l. FILTER is_exn_decl (MAP fdecl l) = []` suffices_by simp[] >>
  Induct >> TRY PairCases >> simp[fdecl_def, is_exn_decl_def]
QED

Theorem nfrun_stcnames:
  decs_stcnames [] nfrun_decls = SOME []
Proof
  irule decs_stcnames_only_functions2 >> simp[nfrun_decls_def, every_is_function]
QED

Theorem nfrun_dec_shapes:
  dec_shapes nfrun_decls = []
Proof
  rewrite_tac[nfrun_decls_def] >>
  `!l. dec_shapes (MAP fdecl l) = []` suffices_by simp[] >>
  Induct >> TRY PairCases >> simp[fdecl_def, dec_shapes_def]
QED

(* No globals, so the compiler sets none aside below the top of memory. *)
Theorem nfrun_globals_size:
  SUM (MAP (size_of_sh_with_ctxt (THE (decs_stcnames [] nfrun_decls))) (dec_shapes nfrun_decls)) = 0
Proof
  simp[nfrun_dec_shapes]
QED

(* ---- The code table the declarations build ---- *)

Theorem evaluate_decls_fdecl[local]:
  !l s. EVERY (\(n, ps, b, r). EVERY (is_wf_shape s.structs o SND) ps /\ is_wf_shape s.structs r) l ==>
        evaluate_decls s (MAP fdecl l) = SOME (s with code := s.code |++ l)
Proof
  Induct >- simp[evaluate_decls_def, FUPDATE_LIST_THM, state_component_equality] >>
  PairCases >> simp[fdecl_def, evaluate_decls_def, FUPDATE_LIST_THM] >> strip_tac >> fs[]
QED

Theorem nfrun_wf_shapes[local]:
  EVERY (\(n, ps, b, r). EVERY (is_wf_shape [] o SND) ps /\ is_wf_shape [] r) (nfrun_code ++ core_code ++ float_code ++ fast_code)
Proof
  rewrite_tac[nfrun_code_def, core_code_def, float_code_def, fast_code_def] >> EVAL_TAC
QED

Theorem nfrun_evaluate_decls:
  s.structs = [] ==> evaluate_decls s nfrun_decls = SOME (s with code := s.code |++ functions nfrun_decls)
Proof
  strip_tac >> rewrite_tac[nfrun_functions, nfrun_decls_def] >> irule evaluate_decls_fdecl >>
  asm_rewrite_tac[nfrun_wf_shapes]
QED

(* The table holds each function as its own file gives it. *)
Theorem alookup_app4[local]:
  ALL_DISTINCT (MAP FST (a ++ b ++ c ++ d)) /\
  (ALOOKUP a n = SOME e \/ ALOOKUP b n = SOME e \/ ALOOKUP c n = SOME e \/ ALOOKUP d n = SOME e) ==>
  ALOOKUP (a ++ b ++ c ++ d) n = SOME e
Proof
  rw[] >> irule ALOOKUP_ALL_DISTINCT_MEM >> simp[] >> imp_res_tac ALOOKUP_MEM >> simp[]
QED

Definition nfrun_table_def:
  nfrun_table = FEMPTY |++ functions nfrun_decls
End

Theorem nfrun_table_flookup[local]:
  FLOOKUP nfrun_table n = ALOOKUP (nfrun_code ++ core_code ++ float_code ++ fast_code) n
Proof
  `ALL_DISTINCT (MAP FST (nfrun_code ++ core_code ++ float_code ++ fast_code))` by metis_tac[nfrun_names_distinct, nfrun_functions] >>
  rewrite_tac[nfrun_table_def, FLOOKUP_FUPDATE_LIST, nfrun_functions] >>
  drule alookup_distinct_reverse >> disch_then (fn th => rewrite_tac[th]) >> CASE_TAC >> simp[FLOOKUP_DEF]
QED

Theorem nfrun_table_holds:
  core_in nfrun_table /\ float_in nfrun_table /\ fast_in nfrun_table /\ nfrun_in nfrun_table
Proof
  `ALL_DISTINCT (MAP FST (nfrun_code ++ core_code ++ float_code ++ fast_code))` by metis_tac[nfrun_names_distinct, nfrun_functions] >>
  rw[core_in_def, float_in_def, fast_in_def, nfrun_in_def, nfrun_table_flookup] >> irule alookup_app4 >> simp[]
QED

Theorem nfrun_table_main:
  FLOOKUP nfrun_table «main» = SOME ([], main_body, One)
Proof
  `ALOOKUP nfrun_code «main» = SOME ([], main_body, One)` by (rewrite_tac[nfrun_code_def] >> EVAL_TAC) >>
  metis_tac[nfrun_table_holds, nfrun_in_def]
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

(* What pan_to_target_compile_semantics is about, from one run of main's body in the table the declarations build. main_correct gives
   that run: its t is the state below, and nfrun_table_holds discharges its core_in, float_in, fast_in and nfrun_in. *)
Theorem nfrun_semantics_decls:
  panSem$evaluate (main_body, (s : (64, 'ffi) panSem$state) with <| structs := []; code := nfrun_table; clock := k; locals := FEMPTY |>) =
    (SOME r, t) /\ s.code = FEMPTY /\
  ((?w. r = Return (ValWord w)) /\ res = Terminate Success t.ffi.io_events \/
   (?e. r = FinalFFI e /\ res = Terminate (FFI_outcome e) t.ffi.io_events)) ==>
  semantics_decls s «main» nfrun_decls = res
Proof
  strip_tac >> simp[semantics_decls_def, nfrun_stcnames] >>
  qspec_then `s with structs := []` mp_tac (GEN_ALL nfrun_evaluate_decls) >> simp[] >>
  disch_then (fn th => rewrite_tac[th]) >> simp[] >> rewrite_tac[GSYM nfrun_table_def] >>
  irule semantics_main >> simp[nfrun_table_main] >>
  `s with <|structs := []; code := nfrun_table; clock := k; locals := FEMPTY|> =
   s with <|locals := FEMPTY; structs := []; code := nfrun_table; clock := k|>` by simp[state_component_equality] >>
  fs[] >> metis_tac[]
QED
