(* Calling fop, float.pnk's entry point, from vm_step. With registers and immediate the instruction allows, fop reads its operands, runs
   the operation, and writes the result through next, which moves the pc on; otherwise it sets status 3, illegal. The operations are the
   mirrors of floatOps, each proved there to be the machine's IEEE function. *)
Theory vmFloatCalls
Ancestors
  panSem panLang vmFloatProg calls floatWord floatOps floatPan funs
Libs
  preamble wordsLib vmTacsLib vmLookupLib floatPanLib

Definition fop_ok_def:
  fop_ok (op : word64) (a : word64) (b : word64) (cc : word64) (imm : word64) <=>
  (op <=+ 102w /\ a <+ 16w /\ b <+ 16w /\ cc <+ 16w /\ imm = 0w) \/ (104w <=+ op /\ a <+ 16w /\ b <+ 16w /\ cc = 0w /\ imm = 0w)
End
Definition fop_val_def:
  fop_val (op : word64) (x : word64) (y : word64) : word64 =
  if op = 96w then fadd_w x y else if op = 97w then fadd_w x (y ?? (1w << 63)) else if op = 98w then fmul_w x y else
  if op = 99w then fdiv_w x y else if op <=+ 102w then fcmp_w op x y else if op = 104w then fsqrt_w x else
  if op = 105w then fitof_w x else if op = 106w then ftoi_w x else if op = 107w then ftos_w x else stof_w x
End
val rn = fn th => fn vs => INST (map (fn (a, b) => mk_var (a, ``:word64``) |-> mk_var (b, ``:word64``)) vs) th;
val xy = [("x", "za0"), ("y", "za1")];
val lems = [rn call_reg [("k", "za2"), ("i", "za3"), ("r", "za4"), ("v", "za5")],
            rn call_next [("k", "za2"), ("a", "za3"), ("v", "za5"), ("r", "za4"), ("pc", "za6"), ("clen", "za7")],
            rn call_fadd xy, rn call_fmul xy, rn call_fdiv xy, rn call_fcmp (("op", "za2") :: xy), rn call_fsqrt xy,
            rn call_fitof xy, rn call_ftoi xy, rn call_ftos xy, rn call_stof xy];
Theorem fop_ok_correct:
  float_in t.code /\ core_in t.code /\ 100 <= t.clock /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («op», ValWord op) |+ («a», ValWord a) |+ («b», ValWord b) |+ («cc», ValWord cc) |+ («imm», ValWord imm) /\
  fop_ok op a b cc imm /\
  k + 32w IN t.memaddrs /\ t.memory (k + 32w) = Word r /\
  r + (b << 3) IN t.memaddrs /\ t.memory (r + (b << 3)) = Word vb /\ r + (cc << 3) IN t.memaddrs /\ t.memory (r + (cc << 3)) = Word vc /\
  r + (a << 3) IN t.memaddrs /\ r + (a << 3) <> k /\ r + (a << 3) <> k + 64w /\ k IN t.memaddrs /\ t.memory k = Word pc /\
  k + 64w IN t.memaddrs /\ t.memory (k + 64w) = Word clen /\ k + 16w IN t.memaddrs ==>
  ?ck. evaluate (fop_body, t) = (SOME (Return (ValWord 0w)),
         t with <| locals := FEMPTY; clock := ck; memory := goto_mem k (pc + 1w) clen ((r + (a << 3) =+ Word (fop_val op vb vc)) t.memory) |>) /\
       t.clock <= ck + 100 /\ ck <= t.clock
Proof
  rpt strip_tac >> rewrite_tac[fop_body_def] >> qabbrev_tac `FW = fop_val op vb vc` >> fs[fop_ok_def] >> rpt BasicProvers.VAR_EQ_TAC >> fs[] >>
  prun_gen lems [] (shb_prove []) >> TRY (CHANGED_TAC (rpt BasicProvers.VAR_EQ_TAC) >> fs[] >> prun_gen lems [] (shb_prove [])) >>
  simp[panSemTheory.state_component_equality] >> unabbrev_all_tac >> simp[fop_val_def] >> TRY (fs[WORD_LS, WORD_LO] >> NO_TAC)
QED

Theorem fop_bad_correct:
  t.locals = FEMPTY |+ («k», ValWord k) |+ («op», ValWord op) |+ («a», ValWord a) |+ («b», ValWord b) |+ («cc», ValWord cc) |+ («imm», ValWord imm) /\
  ~fop_ok op a b cc imm /\ k + 16w IN t.memaddrs ==>
  evaluate (fop_body, t) = (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; memory := (k + 16w =+ Word 3w) t.memory |>)
Proof
  rpt strip_tac >> rewrite_tac[fop_body_def] >> fs[fop_ok_def] >>
  prun_gen [] [mem_store_def, flatten_def, mem_stores_def] (shb_prove []) >>
  simp[panSemTheory.state_component_equality] >> TRY (fs[WORD_LS, WORD_LO] >> NO_TAC)
QED
val lookup_fop = save_thm ("lookup_fop", lookup_from float_in_def float_code_def "fop");
Theorem call_fop_ok:
  float_in t.code /\ core_in t.code /\ 101 <= t.clock /\ eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord op) /\
  eval t e3 = SOME (ValWord a) /\ eval t e4 = SOME (ValWord b) /\ eval t e5 = SOME (ValWord cc) /\ eval t e6 = SOME (ValWord imm) /\
  fop_ok op a b cc imm /\
  k + 32w IN t.memaddrs /\ t.memory (k + 32w) = Word r /\
  r + (b << 3) IN t.memaddrs /\ t.memory (r + (b << 3)) = Word vb /\ r + (cc << 3) IN t.memaddrs /\ t.memory (r + (cc << 3)) = Word vc /\
  r + (a << 3) IN t.memaddrs /\ r + (a << 3) <> k /\ r + (a << 3) <> k + 64w /\ k IN t.memaddrs /\ t.memory k = Word pc /\
  k + 64w IN t.memaddrs /\ t.memory (k + 64w) = Word clen /\ k + 16w IN t.memaddrs ==>
  ?ck. ck < t.clock /\ t.clock <= ck + 101 /\
    evaluate (DecCall rt One «fop» [e1; e2; e3; e4; e5; e6] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord 0w)
           (t with <| clock := ck; memory := goto_mem k (pc + 1w) clen ((r + (a << 3) =+ Word (fop_val op vb vc)) t.memory) |>)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («k», ValWord k) |+ («op», ValWord op) |+ («a», ValWord a) |+
                            («b», ValWord b) |+ («cc», ValWord cc) |+ («imm», ValWord imm)`] fop_ok_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >> qexists_tac `ck` >> simp[] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_fop >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED
Theorem call_fop_bad:
  float_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord op) /\
  eval t e3 = SOME (ValWord a) /\ eval t e4 = SOME (ValWord b) /\ eval t e5 = SOME (ValWord cc) /\ eval t e6 = SOME (ValWord imm) /\
  ~fop_ok op a b cc imm /\ k + 16w IN t.memaddrs ==>
  evaluate (DecCall rt One «fop» [e1; e2; e3; e4; e5; e6] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w) (t with <| clock := t.clock - 1; memory := (k + 16w =+ Word 3w) t.memory |>)))
Proof
  rpt strip_tac >> irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >>
  drule_then (fn th => rewrite_tac[th]) lookup_fop >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> qmatch_goalsub_abbrev_tac `evaluate (fop_body, t0)` >>
  `evaluate (fop_body, t0) = (SOME (Return (ValWord 0w)), t0 with <| locals := FEMPTY; memory := (k + 16w =+ Word 3w) t0.memory |>)`
    by (irule fop_bad_correct >> simp[Abbr`t0`] >> metis_tac[]) >>
  simp[Abbr`t0`] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

(* What fop computes for each float opcode, as the machine's float functions at IEEE. *)
Theorem fop_val_ieee:
  fop_val 96w x y = ieee_ops.f_add x y /\ fop_val 97w x y = ieee_ops.f_sub x y /\ fop_val 98w x y = ieee_ops.f_mul x y /\
  fop_val 99w x y = ieee_ops.f_div x y /\ fop_val 100w x y = fcmp_eval FLt x y /\ fop_val 101w x y = fcmp_eval FLe x y /\
  fop_val 102w x y = fcmp_eval FEq x y /\ fop_val 104w x y = ieee_ops.f_sqrt x /\ fop_val 105w x y = ieee_ops.f_of_long x /\
  fop_val 106w x y = f_to_long x /\ fop_val 107w x y = ieee_ops.f_to_single x /\ fop_val 108w x y = ieee_ops.f_of_single x
Proof
  simp_tac (srw_ss()) [fop_val_def] >> rewrite_tac[SIMP_RULE (srw_ss()) [] fsub_w_correct] >>
  rewrite_tac[fadd_w_correct, fmul_w_correct, fdiv_w_correct, fcmp_w_correct, fsqrt_w_correct, fitof_w_correct,
              ftoi_w_correct, ftos_w_correct, stof_w_correct]
QED
