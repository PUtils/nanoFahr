(* vec.pnk's lane functions, each against a word function that follows its code: vint1 against vint1_val, vbit1 against vbit1_val.
   vmVecLanes relates these to the machine's vint_eval and vbit_eval. *)
Theory vmVecFuns
Ancestors
  panSem panLang vmProg vmVecProg machine arith helpers calls
Libs
  preamble vmTacsLib vmLookupLib

fun body_tac defs = simp (defs @ run_ss) >> rpt (IF_CASES_TAC >> simp (defs @ run_ss)) >> simp[vmTacsLib.flag];

(* ---- vbit1 ---- *)

Definition vbit1_val_def:
  vbit1_val (f : word64) (d : word64) (x : word64) (y : word64) =
    if f = 0w then x && y else if f = 1w then x || y else if f = 2w then x ?? y else if f = 3w then x && (y ?? (0w - 1w))
    else (x && d) || (y && (d ?? (0w - 1w)))
End

Theorem vbit1_correct:
  t.locals = FEMPTY |+ («f», ValWord f) |+ («d», ValWord d) |+ («x», ValWord x) |+ («y», ValWord y) ==>
  evaluate (vbit1_body, t) = (SOME (Return (ValWord (vbit1_val f d x y))), t with locals := FEMPTY)
Proof
  rw[vbit1_body_def, vbit1_val_def] >> body_tac [] >> gvs[]
QED

(* ---- vint1 ---- *)

(* The lane's signed value, as the code computes it from the width in bytes. *)
Definition sx_val_def:
  sx_val (w : word64) x =
    if w = 1w then ext_eval Sext8 x else if w = 2w then ext_eval Sext16 x else if w = 4w then ext_eval Sext32 x else x
End

Definition vint1_val_def:
  vint1_val (f : word64) (w : word64) (n : word64) (x : word64) (y : word64) =
    if f = 0w then x + y else if f = 1w then x - y else if f = 2w then x * y
    else if f = 3w then x << w2n n else if f = 4w then x >>> w2n n
    else if f = 5w then sx_val w x >> w2n n
    else if f = 6w then (if x = y then 0w - 1w else 0w)
    else if f = 7w then (if sx_val w x < sx_val w y then 0w - 1w else 0w)
    else if x <+ y then 0w - 1w else 0w
End

(* At most two clock ticks: two sign extensions. *)
Theorem vint1_correct:
  core_in t.code /\ 2 <= t.clock /\ w2n n < 64 /\
  t.locals = FEMPTY |+ («f», ValWord f) |+ («w», ValWord w) |+ («n», ValWord n) |+ («x», ValWord x) |+ («y», ValWord y) ==>
  ?ck. evaluate (vint1_body, t) = (SOME (Return (ValWord (vint1_val f w n x y))), t with <| locals := FEMPTY; clock := ck |>) /\
       t.clock <= ck + 2 /\ ck <= t.clock
Proof
  rpt strip_tac >> rw[vint1_body_def] >> run_tac [call_sext8, call_sext16, call_sext32] [vmTacsLib.flag] >>
  gvs[vint1_val_def, sx_val_def, panSemTheory.state_component_equality]
QED

(* ---- Calls ---- *)

val lookup_vbit1 = save_thm ("lookup_vbit1", lookup_from vec_in_def vec_code_def "vbit1");
val lookup_vint1 = save_thm ("lookup_vint1", lookup_from vec_in_def vec_code_def "vint1");

Theorem call_vbit1:
  vec_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord f) /\ eval t e2 = SOME (ValWord d) /\
  eval t e3 = SOME (ValWord x) /\ eval t e4 = SOME (ValWord y) ==>
  evaluate (DecCall rt One «vbit1» [e1; e2; e3; e4] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (vbit1_val f d x y)) (t with clock := t.clock - 1)))
Proof
  rpt strip_tac >> irule deccall_pure >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >>
  drule_then (fn th => rewrite_tac[th]) lookup_vbit1 >> simp[FUPDATE_LIST_THM] >>
  irule EQ_TRANS >> irule_at Any vbit1_correct >> simp[dec_clock_def] >> metis_tac[]
QED

(* At most three clock ticks: the call and two sign extensions. *)
Theorem call_vint1:
  core_in t.code /\ vec_in t.code /\ 3 <= t.clock /\ w2n n < 64 /\
  eval t e1 = SOME (ValWord f) /\ eval t e2 = SOME (ValWord w) /\ eval t e3 = SOME (ValWord n) /\
  eval t e4 = SOME (ValWord x) /\ eval t e5 = SOME (ValWord y) ==>
  ?ck. t.clock <= ck + 3 /\ ck <= t.clock /\
    evaluate (DecCall rt One «vint1» [e1; e2; e3; e4; e5] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (vint1_val f w n x y)) (t with clock := ck)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («f», ValWord f) |+ («w», ValWord w) |+ («n», ValWord n) |+
                           («x», ValWord x) |+ («y», ValWord y)`] vint1_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> qexists_tac `ck` >> fs[dec_clock_def] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >>
  drule_then (fn th => rewrite_tac[th]) lookup_vint1 >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED
