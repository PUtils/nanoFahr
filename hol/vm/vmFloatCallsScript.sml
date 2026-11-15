(* Calling fop, float.pnk's entry point, from vm_step. Not implemented yet, it sets status 3, illegal, and returns. *)
Theory vmFloatCalls
Ancestors
  panSem panLang vmFloatProg calls
Libs
  preamble vmTacsLib vmLookupLib

val lookup_fop = save_thm ("lookup_fop", lookup_from float_in_def float_code_def "fop");

Theorem fop_correct:
  FLOOKUP t.locals «k» = SOME (ValWord k) /\ k + 16w IN t.memaddrs ==>
  evaluate (fop_body, t) = (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; memory := (k + 16w =+ Word 3w) t.memory |>)
Proof
  rw[fop_body_def] >> simp (run_ss @ [mem_store_def, flatten_def, mem_stores_def]) >>
  simp[panSemTheory.state_component_equality]
QED

Theorem call_fop:
  float_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord x2) /\ eval t e3 = SOME (ValWord x3) /\
  eval t e4 = SOME (ValWord x4) /\ eval t e5 = SOME (ValWord x5) /\ eval t e6 = SOME (ValWord x6) /\ k + 16w IN t.memaddrs ==>
  evaluate (DecCall rt One «fop» [e1; e2; e3; e4; e5; e6] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w) (t with <| clock := t.clock - 1; memory := (k + 16w =+ Word 3w) t.memory |>)))
Proof
  rpt strip_tac >> irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >>
  drule_then (fn th => rewrite_tac[th]) lookup_fop >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> qmatch_goalsub_abbrev_tac `evaluate (fop_body, t0)` >>
  `evaluate (fop_body, t0) = (SOME (Return (ValWord 0w)), t0 with <| locals := FEMPTY; memory := (k + 16w =+ Word 3w) t0.memory |>)`
    by (irule fop_correct >> simp[Abbr`t0`, FLOOKUP_UPDATE]) >>
  simp[Abbr`t0`] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED
