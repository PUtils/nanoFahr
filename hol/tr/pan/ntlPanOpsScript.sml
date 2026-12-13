(* The backend's inline code, one piece at a time, against NTL: the relation between a machine state and the generated function's
   Pancake state, then each register operation, the fuel charge and the guards. *)
Theory ntlPanOps
Ancestors
  panSem panLang vmProg machine vmStep vmLoop ntl ntlMerge ntlPan
Libs
  preamble wordsLib blastLib vmTacsLib

(* The machine state s, mid-block: the registers and the fuel in locals; memory as rep has it, but for the register words, the pc
   and the fuel in the control block, which are written back only on a hand-over. *)
Definition trel_def:
  trel k r m c h p (s : state) (t : (64, 'ffi) panSem$state) <=>
    (?R P F. rep k r m c h t.memory t.memaddrs t.be p (s with <| regs := R; pc := P; fuel := F |>)) /\
    layout k r m c h t.memaddrs p /\ s.stat = Running /\ s.fuel < 2 ** 64 /\
    FLOOKUP t.locals «k» = SOME (ValWord k) /\ FLOOKUP t.locals «r» = SOME (ValWord r) /\
    FLOOKUP t.locals «m» = SOME (ValWord m) /\ FLOOKUP t.locals «msz» = SOME (ValWord (n2w p.mem_size)) /\
    FLOOKUP t.locals «fuel» = SOME (ValWord (n2w s.fuel)) /\ (?v. FLOOKUP t.locals «pc» = SOME (ValWord v)) /\
    (!a. a < 16 ==> FLOOKUP t.locals (reg_nm a) = SOME (ValWord (s.regs a)))
End

Theorem trel_reg:
  trel k r m c h p s t /\ a < 16 ==> FLOOKUP t.locals (reg_nm a) = SOME (ValWord (s.regs a))
Proof
  rw[trel_def]
QED

Theorem trel_locals:
  trel k r m c h p s t ==>
    FLOOKUP t.locals «k» = SOME (ValWord k) /\ FLOOKUP t.locals «r» = SOME (ValWord r) /\
    FLOOKUP t.locals «m» = SOME (ValWord m) /\ FLOOKUP t.locals «msz» = SOME (ValWord (n2w p.mem_size)) /\
    FLOOKUP t.locals «fuel» = SOME (ValWord (n2w s.fuel))
Proof
  rw[trel_def]
QED

Theorem trel_set_reg:
  trel k r m c h p s t /\ a < 16 /\ v = v' ==>
    trel k r m c h p (s with regs := (a =+ v) s.regs) (t with locals := t.locals |+ (reg_nm a, ValWord v'))
Proof
  rw[trel_def] >> gvs[FLOOKUP_UPDATE, reg_nm_other] >> TRY (metis_tac[]) >> rw[combinTheory.APPLY_UPDATE_THM] >> gvs[reg_nm_inj]
QED

Theorem trel_set_fuel:
  trel k r m c h p s t /\ f < 2 ** 64 ==>
    trel k r m c h p (s with fuel := f) (t with locals := t.locals |+ («fuel», ValWord (n2w f)))
Proof
  rw[trel_def, FLOOKUP_UPDATE, reg_nm_other] >> metis_tac[]
QED

Theorem trel_set_pc_local:
  trel k r m c h p s t ==> trel k r m c h p s (t with locals := t.locals |+ («pc», ValWord v))
Proof
  rw[trel_def, FLOOKUP_UPDATE, reg_nm_other] >> metis_tac[]
QED

(* ---- Register operations ---- *)

val and63 = prove(``w2n (y && 63w : word64) = w2n y MOD 64``,
  `63w = n2w (2 ** 6 - 1) : word64` by simp[] >> pop_assum SUBST1_TAC >> Cases_on `y` >> simp[WORD_AND_EXP_SUB1] >>
  `n MOD 64 < 64` by simp[] >> `n MOD 64 < dimword (:64)` by (irule LESS_TRANS >> qexists_tac `64` >> simp[]) >> fs[]);
val and63c = prove(``w2n (63w && y : word64) = w2n y MOD 64``, ONCE_REWRITE_TAC [WORD_AND_COMM] >> rewrite_tac[and63]);
val mod64 = prove(``n MOD 64 < 64 /\ ~(64 <= n MOD 64) /\ ~(n MOD 64 >= 64)``, `n MOD 64 < 64` by simp[] >> decide_tac);

Theorem op_code_correct:
  trel k r m c h p s t /\ op_code op = SOME b /\ nop_eval fo host p op s w = (res, w') ==>
  ?s'. res = INL s' /\ w' = w /\
    evaluate (b, t) = (NONE, t with locals := (SND (evaluate (b, t))).locals) /\
    trel k r m c h p s' (t with locals := (SND (evaluate (b, t))).locals)
Proof
  rpt strip_tac >> imp_res_tac trel_reg >>
  Cases_on `op` >> gvs[op_code_def, nop_eval_def, set_r_def, set_reg_def, AllCaseEqs()] >>
  TRY (rename1 `alu_exp f _ _ = SOME _` >> Cases_on `f` >> gvs[alu_exp_def]) >>
  simp (and63 :: and63c :: mod64 :: lv_def :: rv_def :: run_ss) >>
  TRY (rename1 `if s.regs bb = 0w then 1w else 0w` >> Cases_on `s.regs bb = 0w` >>
       simp (lv_def :: rv_def :: run_ss) >> irule trel_set_reg >> simp[] >> NO_TAC) >>
  irule trel_set_reg >> simp[alu_eval_def, and63, and63c, mod64] >> rw[]
QED

(* ---- The fuel ---- *)

Theorem fuel_low_eval:
  trel k r m c h p s t /\ n < 2 ** 64 ==> eval t (fuel_low n) = SOME (ValWord (if s.fuel < n then 1w else 0w))
Proof
  rw[fuel_low_def, lv_def] >> imp_res_tac trel_locals >> fs[trel_def] >> simp (word_lo_n2w :: run_ss)
QED

Theorem neg_sub[local]:
  n <= f ==> -1w * n2w n + n2w f = (n2w (f - n) : word64)
Proof
  rpt strip_tac >> `?d. f = d + n` by (qexists_tac `f - n` >> decide_tac) >> rw[] >> simp[GSYM word_add_n2w]
QED

Theorem charge_correct:
  trel k r m c h p s t /\ n <= s.fuel ==>
    evaluate (charge n, t) = (NONE, t with locals := t.locals |+ («fuel», ValWord (n2w (s.fuel - n)))) /\
    trel k r m c h p (s with fuel := s.fuel - n) (t with locals := t.locals |+ («fuel», ValWord (n2w (s.fuel - n))))
Proof
  strip_tac >> imp_res_tac trel_locals >> conj_tac
  >- simp ([charge_def, lv_def, neg_sub] @ run_ss) >>
  irule trel_set_fuel >> fs[trel_def] >> metis_tac[]
QED

(* ---- The bounds guard ---- *)

Theorem sub_lem[local]:
  n <= ms ==> (n2w ms - n2w n : word64) = n2w (ms - n)
Proof
  rw[n2w_sub]
QED

Theorem oob_arith[local]:
  ms < 2 ** 64 /\ nb < 2 ** 64 ==> ((n2w ms <+ (x:word64) \/ n2w ms - x <+ n2w nb) <=> ~(w2n x + nb <= ms))
Proof
  Cases_on `x` >> strip_tac >> Cases_on `n <= ms` >| [drule_then SUBST1_TAC sub_lem >> fs[WORD_LO], fs[WORD_LO]]
QED

Theorem oob_arith2[local]:
  ms < 2 ** 64 /\ nb < 2 ** 64 ==> ((n2w ms <+ (x:word64) \/ n2w ms + -1w * x <+ n2w nb) <=> ~(nb + w2n x <= ms))
Proof
  rpt strip_tac >> mp_tac (Q.INST [`ms` |-> `ms`] (SPEC_ALL oob_arith)) >> simp[] >> rewrite_tac[word_sub_def, WORD_NEG_MUL] >> simp[]
QED

val or01b = prove(``((if a then 1w else 0w) || (if b then 1w else 0w) : word64) = (if a \/ b then 1w else 0w)``,
  Cases_on `a` >> Cases_on `b` >> EVAL_TAC);
val flag = prove(``((if c then 1w else 0w) = (0w : word64) <=> ~c) /\ ((if c then 1w else 0w) <> (0w : word64) <=> c)``, rw[]);

Theorem oob_eval:
  trel k r m c h p s t /\ b < 16 /\ nb < 2 ** 64 ==>
  ?w. eval t (oob b imm nb) = SOME (ValWord w) /\ (w = 0w <=> in_bounds p (ea s b imm) nb)
Proof
  strip_tac >> imp_res_tac trel_locals >> imp_res_tac trel_reg >> `p.mem_size < 2 ** 64` by fs[trel_def, layout_def] >>
  simp ([oob_def, ea_exp_def, lv_def, rv_def, in_bounds_def, ea_def] @ run_ss) >> simp[or01b, flag] >> rewrite_tac[GSYM DE_MORGAN_THM] >>
  mp_tac (Q.INST [`ms` |-> `p.mem_size`, `x` |-> `sw2sw (imm:word32) + s.regs b`] (SPEC_ALL oob_arith2)) >> impl_tac >- simp[] >>
  disch_then (fn th => rewrite_tac[th])
QED

Theorem or_eval:
  eval t e1 = SOME (ValWord w1) /\ eval t e2 = SOME (ValWord w2) ==> eval t (Op asm$Or [e1; e2]) = SOME (ValWord (w1 || w2))
Proof
  simp run_ss
QED

Theorem or_zero:
  (w1 || w2 = 0w : word64) <=> w1 = 0w /\ w2 = 0w
Proof
  blastLib.BBLAST_TAC
QED

Theorem wb_facts:
  (n2w (width_bytes wd) = 1w : word64 \/ n2w (width_bytes wd) = 2w : word64 \/
   n2w (width_bytes wd) = 4w : word64 \/ n2w (width_bytes wd) = 8w : word64) /\
  w2n (n2w (width_bytes wd) : word64) = width_bytes wd /\ width_bytes wd < 2 ** 64
Proof
  Cases_on `wd` >> EVAL_TAC
QED

Theorem wb_mod:
  width_bytes wd MOD 18446744073709551616 = width_bytes wd
Proof
  Cases_on `wd` >> EVAL_TAC
QED

Theorem res_var_other:
  x <> y ==> FLOOKUP (res_var l (x, v)) y = FLOOKUP l y
Proof
  Cases_on `v` >> rw[res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]
QED

Theorem trel_pc:
  trel k r m c h p s t ==> trel k r m c h p (s with pc := q) t
Proof
  rw[trel_def] >> metis_tac[]
QED

(* ---- Loads and stores ---- *)

val ea_var = mk_var ("ea", ``:word64``);

Theorem load_correct:
  trel k r m c h p s t /\ core_in t.code /\ t.clock <> 0 /\ a < 16 /\ b < 16 /\ in_bounds p (ea s b imm) (width_bytes wd) ==>
  ?L. evaluate (DecCall «t» One «load_le» [Op asm$Add [lv «m»; ea_exp b imm]; Const (n2w (width_bytes wd))]
                  (Assign Local (reg_nm a) (lv «t»)), t) = (NONE, t with <| locals := L; clock := t.clock - 1 |>) /\
    FLOOKUP L «pc» = FLOOKUP t.locals «pc» /\
    trel k r m c h p (set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))) (t with <| locals := L; clock := t.clock - 1 |>)
Proof
  rpt strip_tac >> imp_res_tac trel_locals >> imp_res_tac trel_reg >>
  `!j. j < p.mem_size ==> mem_load_byte t.memory t.memaddrs t.be (m + n2w j) = SOME (s.mem j)` by fs[trel_def, rep_def] >>
  mp_tac (INST [ea_var |-> ``s.regs b + sw2sw (imm:word32)``]
           (Q.INST [`rt` |-> `«t»`, `mb` |-> `m`, `n` |-> `n2w (width_bytes wd)`, `msz` |-> `p.mem_size`,
                    `sm` |-> `s.mem`, `p1` |-> `Assign Local (reg_nm a) (lv «t»)`,
                    `e1` |-> `Op asm$Add [lv «m»; ea_exp b imm]`, `e2` |-> `Const (n2w (width_bytes wd))`] (SPEC_ALL call_load_rep))) >>
  impl_tac >- (simp ([lv_def, ea_exp_def, rv_def, wb_facts] @ run_ss) >> fs[in_bounds_def, ea_def, wb_facts]) >>
  disch_then SUBST1_TAC >> simp ([lv_def, reg_nm_other, wb_mod] @ run_ss) >>
  simp[panSemTheory.state_component_equality, res_var_other, reg_nm_other, FLOOKUP_UPDATE] >>
  fs[trel_def, ea_def, set_r_def, set_reg_def, res_var_other, FLOOKUP_UPDATE, reg_nm_other] >> rpt conj_tac >>
  TRY (metis_tac[]) >> rw[combinTheory.APPLY_UPDATE_THM, res_var_other, reg_nm_other, FLOOKUP_UPDATE] >> gvs[reg_nm_inj, reg_nm_other]
QED
