(* vec.pnk's float lane function vflt1 against vflt1_val, a word function that follows its code through float.pnk's word mirrors. *)
Theory vmVecFlt
Ancestors
  panSem panLang vmProg vmVecProg vmFloatProg floatOps floatPan machine arith helpers calls
Libs
  preamble vmTacsLib vmLookupLib

(* An f32 lane goes through f64: widened on the way in, narrowed on the way out; a comparison gives all ones or zero. *)
Definition vflt1_val_def:
  vflt1_val (f : word64) (w : word64) (x0 : word64) (y0 : word64) =
    let x = (if w = 4w then stof_w x0 else x0) in
    let y = (if w = 4w then stof_w y0 else y0) in
    if 5w <=+ f then (if fcmp_w (95w + f) x y = 0w then 0w else 0w - 1w)
    else
      let v = (if f = 0w then fadd_w x y else if f = 1w then fadd_w x (y ?? (1w << 63)) else if f = 2w then fmul_w x y
               else if f = 3w then fdiv_w x y else if f = 4w then fsqrt_w x else 0w) in
      if w = 4w then ftos_w v else v
End

(* At most 106 clock ticks: two widenings, a division and a narrowing. *)
Theorem vflt1_correct:
  float_in t.code /\ core_in t.code /\ 106 <= t.clock /\
  t.locals = FEMPTY |+ («f», ValWord f) |+ («w», ValWord w) |+ («x0», ValWord x0) |+ («y0», ValWord y0) ==>
  ?ck. evaluate (vflt1_body, t) = (SOME (Return (ValWord (vflt1_val f w x0 y0))), t with <| locals := FEMPTY; clock := ck |>) /\
       t.clock <= ck + 106 /\ ck <= t.clock
Proof
  rpt strip_tac >> rw[vflt1_body_def] >>
  run_tac [call_stof, call_ftos, call_fadd, call_fmul, call_fdiv, call_fsqrt, call_fcmp] [vmTacsLib.flag] >>
  gvs[vflt1_val_def, panSemTheory.state_component_equality, WORD_LS, WORD_LO]
QED

val lookup_vflt1 = save_thm ("lookup_vflt1", lookup_from vec_in_def vec_code_def "vflt1");

(* At most 107 clock ticks: the call and vflt1's. *)
Theorem call_vflt1:
  float_in t.code /\ core_in t.code /\ vec_in t.code /\ 107 <= t.clock /\
  eval t e1 = SOME (ValWord f) /\ eval t e2 = SOME (ValWord w) /\ eval t e3 = SOME (ValWord x) /\ eval t e4 = SOME (ValWord y) ==>
  ?ck. t.clock <= ck + 107 /\ ck <= t.clock /\
    evaluate (DecCall rt One «vflt1» [e1; e2; e3; e4] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (vflt1_val f w x y)) (t with clock := ck)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («f», ValWord f) |+ («w», ValWord w) |+
                           («x0», ValWord x) |+ («y0», ValWord y)`, `x0` |-> `x`, `y0` |-> `y`] vflt1_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> qexists_tac `ck` >> fs[dec_clock_def] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >>
  drule_then (fn th => rewrite_tac[th]) lookup_vflt1 >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED
