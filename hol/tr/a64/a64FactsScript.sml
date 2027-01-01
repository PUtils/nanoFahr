(* Backend B on Arm64 (docs/design/optimizer.md, pass 3): a second copy of a block, entered with facts about the registers, that
   leaves out each bounds check the facts settle.

   The annotation fa names the facts a copy of the block at each pc is entered with, or NONE for a pc with no copy; cloc is where the copies are.
   The copy of the block at i is the block's path with the facts carried along it (ntlFacts' tf): an access whose check the facts at
   that point settle is its address and the access alone. At each exit the copy goes on to the copy of the target when the facts of
   that edge imply the target's, and to the target's checked block otherwise (eloc), so a copy is only ever entered with its facts
   holding. A compare and the bnz on its result are fused as in the checked block, the bnz's two edges going where eloc says.
   Everything else is the checked block's: the charge, the hand-overs, the exits' code. cblock_correct is a64Block's
   block_at_correct for a copy, with what a run arrives at either a checked block or a copy whose facts hold (carrive). *)
Theory a64Facts
Ancestors
  list rich_list machine theorems ntl ntlFacts a64Step a64Lower a64Data a64Check a64Ops a64Ins a64Block
Libs
  wordsLib a64ChainLib BasicProvers

(* ---- The copy's code ---- *)

Definition cins_code_def:
  cins_code p fs h c i ins =
    if settled p fs ins then
      (case ins of
       | Load wd a b imm => addr_code b imm ++ [load_ins wd a (ea_reg b imm)]
       | Store wd a b imm => addr_code b imm ++ [store_ins wd a (ea_reg b imm)]
       | _ => [])
    else ins_code h c i ins
End

(* The code an edge with facts fs goes to at t: t's copy if fs imply its facts, else t's checked block. *)
Definition cl_def:
  cl loc cloc fa fs t = case fa t of SOME gs => if implies fs gs then cloc t else loc t | NONE => loc t
End

(* The targets of exit x, the facts after the path's last instruction being fs. A bnz's taken edge knows more, when its two
   targets differ. A jr goes to checked blocks. *)
Definition eloc_def:
  eloc loc cloc fa fs x t =
    case x of
    | XGoto t' pc => cl loc cloc fa fs t
    | XBranch a t1 t2 pc => if t = t1 /\ t1 <> t2 then cl loc cloc fa (taken a fs) t else cl loc cloc fa fs t
    | _ => loc t
End

Definition cbody_def:
  cbody nr loc cloc fa lk p fs h c [] = [] /\
  cbody nr loc cloc fa lk p fs h c (i :: ps) =
    let ins = THE (fetch p i) in
    let ic = cins_code p fs h c i ins in
      ic ++ (if ps = [] then
               exit_code nr (eloc loc cloc fa (tf i ins fs) (SND (tr_instr i ins))) (lk i) p.code_len (h + LENGTH ic) c
                 (SND (tr_instr i ins))
             else if fuses nr p ins ps then
               fused_code (THE (fuse ins (THE (fetch p (HD ps))))) (THE (fetch p (HD ps)))
                 (eloc loc cloc fa (tf i ins fs) (SND (tr_instr (HD ps) (THE (fetch p (HD ps)))))) (h + LENGTH ic) (HD ps)
             else cbody nr loc cloc fa lk p (tf i ins fs) (h + LENGTH ic) (c + 4) ps)
End

Definition fentry_def:
  fentry fa i = case fa i of SOME gs => gs | NONE => []
End

Definition cblock_def:
  cblock nr loc cloc fa lk cov p h i =
    let ps = path p (MIN (cov i) 4095) i in
      if ps = [] then li2_code 17w (n2w i) ++ goto_at (h + 2) p_step
      else let c = h + 2 + LENGTH (cbody nr loc cloc fa lk p (fentry fa i) 0 0 ps) in
             charge_code (LENGTH ps) (n2w (c - (h + 1))) ++ cbody nr loc cloc fa lk p (fentry fa i) (h + 2) c ps ++ stubs c ps
End

(* ---- Lengths ---- *)

Theorem cins_len:
  LENGTH (cins_code p fs h c i ins) = LENGTH (cins_code p fs 0 0 i ins)
Proof
  rw [cins_code_def] >> metis_tac [ins_len]
QED

Theorem cbody_len:
  !ps fs h c h' c' loc' cloc'. LENGTH (cbody nr loc cloc fa lk p fs h c ps) = LENGTH (cbody nr loc' cloc' fa lk p fs h' c' ps)
Proof
  `!i ins fs h c h' c'. LENGTH (cins_code p fs h c i ins) = LENGTH (cins_code p fs h' c' i ins)` by metis_tac [cins_len] >>
  `!x lk n h c h' c' loc loc'. LENGTH (exit_code nr loc lk n h c x) = LENGTH (exit_code nr loc' lk n h' c' x)`
    by metis_tac [exit_len] >>
  Induct >> rw [cbody_def] >> metis_tac [fused_len]
QED

Theorem cblock_len:
  LENGTH (cblock nr loc cloc fa lk cov p h i) = LENGTH (cblock nr (K 0) (K 0) fa lk cov p 0 i)
Proof
  rw [cblock_def, li2_len, goto_len, charge_code_def, stubs_len] >> metis_tac [cbody_len]
QED

Theorem eloc_lt:
  (!i. i < n ==> loc i < (B : num) /\ cloc i < B) /\ i < n ==> eloc loc cloc fa fs x i < B
Proof
  rw [eloc_def, cl_def] >> rpt (CASE_TAC >> fs [])
QED

Theorem eloc_lt_all:
  (!i. i < n ==> loc i < (B : num) /\ cloc i < B) ==> !i. i < n ==> eloc loc cloc fa fs x i < B
Proof
  metis_tac [eloc_lt]
QED

(* ---- Where a copy ends ---- *)

Definition carrive_def:
  carrive cx p base loc cloc fa s ms <=>
    arrive cx p base loc s ms \/
    a64_rel cx p s ms /\ s.stat = Running /\ s.pc < p.code_len /\ ms.PC = at base (cloc s.pc) /\
    ?gs. fa s.pc = SOME gs /\ fholds gs s.regs
End

Definition cpost_def:
  cpost fo host cx p base loc cloc fa s (w : 'w) ms <=>
    ?j s' ms'. RTC a64_next ms ms' /\ out cx p ms ms' /\ run fo host j p s w = (s', w) /\
               (0 < j /\ carrive cx p base loc cloc fa s' ms' \/ hand cx p base s' ms')
End

Theorem cpost_hand:
  RTC a64_next ms ms1 /\ out cx p ms ms1 /\ RTC a64_next ms1 ms2 /\ ms2.MEM = ms1.MEM /\ hand cx p base s ms2 ==>
  cpost fo host cx p base loc cloc fa s w ms
Proof
  rw [cpost_def] >> qexistsl_tac [`0`, `s`, `ms2`] >> simp [run_def] >> conj_tac >- chain_tac rtc_trans [] >>
  metis_tac [out_same, out_trans]
QED

(* An exit taken with the facts fs holding arrives at a checked block, or at a copy whose facts hold. *)
Theorem exit_arrive:
  arrive cx p base (eloc loc cloc fa fs x) (nexit_eval p s1 x) ms /\ fholds fs s1.regs ==>
  carrive cx p base loc cloc fa (nexit_eval p s1 x) ms
Proof
  Cases_on `x` >> simp [nexit_eval_def, jump_def, stop_def, arrive_def, carrive_def, eloc_def, cl_def] >>
  rw [] >> gvs [] >> rpt (CASE_TAC >> gvs []) >> metis_tac [implies_sound, taken_sound]
QED

(* ---- An access the facts settle ---- *)

Theorem pc_step[local]:
  (pc : word64) + n2w (4 * l) + 4w = pc + n2w (4 * (l + 1))
Proof
  `4 * (l + 1) = 4 * l + 4` by decide_tac >>
  asm_rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

(* An access with no check: as checked_load_correct and checked_store_correct, with addr_code for guard_code. *)
Theorem uload_correct:
  a < 16 /\ b < 16 /\ a64_rel cx p s ms /\ code_at ms.MEM ms.PC (addr_code b imm ++ [load_ins wd a (ea_reg b imm)]) /\
  in_bounds p (ea s b imm) (width_bytes wd) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p (set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))) ms' /\ ms'.MEM = ms.MEM /\
        ms'.PC = ms.PC + n2w (4 * LENGTH (addr_code b imm ++ [load_ins wd a (ea_reg b imm)]))
Proof
  simp_tac std_ss [code_at_append, code_at_def] >> strip_tac >>
  `a64_regs s ms /\ a64_ok ms` by fs [a64_rel_def, a64_st_def] >>
  drule_all addr_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `a64_rel cx p s ms1` by metis_tac [rel_same] >>
  `ms1.MEM = ms.MEM` by fs [a64_same_def] >>
  mp_tac (Q.INST [`ms` |-> `ms1`, `r` |-> `ea_reg b imm`] load_at_correct) >>
  impl_tac >- (fs [in_bounds_def, ea_def, ea_reg_not]) >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >> conj_tac >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac []) >>
  qpat_x_assum `a64_rel _ _ _ ms2` mp_tac >> asm_rewrite_tac [ea_def, pc_step, LENGTH_APPEND, LENGTH] >>
  simp_tac std_ss [pc_step]
QED

Theorem ustore_correct:
  a < 16 /\ b < 16 /\ a64_rel cx p s ms /\ code_at ms.MEM ms.PC (addr_code b imm ++ [store_ins wd a (ea_reg b imm)]) /\
  in_bounds p (ea s b imm) (width_bytes wd) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p (s with mem := mem_write s.mem (ea s b imm) (width_bytes wd) (s.regs a)) ms' /\
        (!z. ~in_mem p ms z ==> ms'.MEM z = ms.MEM z) /\
        ms'.PC = ms.PC + n2w (4 * LENGTH (addr_code b imm ++ [store_ins wd a (ea_reg b imm)]))
Proof
  simp_tac std_ss [code_at_append, code_at_def] >> strip_tac >>
  `a64_regs s ms /\ a64_ok ms` by fs [a64_rel_def, a64_st_def] >>
  drule_all addr_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `a64_rel cx p s ms1` by metis_tac [rel_same] >>
  `ms1.MEM = ms.MEM /\ ms1.REG 1w = ms.REG 1w` by fs [a64_same_def] >>
  mp_tac (Q.INST [`ms` |-> `ms1`, `r` |-> `ea_reg b imm`] store_at_correct) >>
  impl_tac >- (fs [in_bounds_def, ea_def, ea_reg_not]) >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >> conj_tac >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac []) >>
  qpat_x_assum `a64_rel _ _ _ ms2` mp_tac >> qpat_x_assum `!z. _` mp_tac >>
  asm_rewrite_tac [ea_def, in_mem_def, pc_step, LENGTH_APPEND, LENGTH] >> simp_tac std_ss [pc_step]
QED

Theorem uload_post:
  a < 16 /\ b < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\ in_bounds p (ea s b imm) (width_bytes wd) /\
  code_at ms.MEM ms.PC (addr_code b imm ++ [load_ins wd a (ea_reg b imm)]) ==>
  ins_post fo host cx p s w [NCheck b imm (width_bytes wd) i; NLoad wd a b imm] base
    (h + LENGTH (addr_code b imm ++ [load_ins wd a (ea_reg b imm)])) c ms
Proof
  strip_tac >> drule_all uload_correct >> strip_tac >> rewrite_tac [ins_post_def] >> qexists_tac `ms'` >>
  asm_rewrite_tac [at_add] >> conj_tac >- metis_tac [out_same] >> disj1_tac >>
  qexists_tac `set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))` >>
  asm_rewrite_tac [] >> asm_simp_tac (srw_ss()) [nops_eval_def, nop_eval_def, LET_THM] >> fs [ea_def]
QED

Theorem ustore_post:
  a < 16 /\ b < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\ in_bounds p (ea s b imm) (width_bytes wd) /\
  code_at ms.MEM ms.PC (addr_code b imm ++ [store_ins wd a (ea_reg b imm)]) ==>
  ins_post fo host cx p s w [NCheck b imm (width_bytes wd) i; NStore wd a b imm] base
    (h + LENGTH (addr_code b imm ++ [store_ins wd a (ea_reg b imm)])) c ms
Proof
  strip_tac >> drule_all ustore_correct >> strip_tac >> rewrite_tac [ins_post_def] >> qexists_tac `ms'` >>
  `ms.REG 1w = cx.cx_m` by fs [a64_rel_def, a64_st_def] >>
  asm_rewrite_tac [at_add] >> conj_tac >- (rewrite_tac [out_def, in_im_def] >> fs [in_mem_def]) >> disj1_tac >>
  qexists_tac `s with mem := mem_write s.mem (ea s b imm) (width_bytes wd) (s.regs a)` >>
  asm_rewrite_tac [] >> asm_simp_tac (srw_ss()) [nops_eval_def, nop_eval_def, LET_THM] >> fs [ea_def]
QED

(* One instruction of a copy: as ins_correct, with the facts holding. *)
Theorem cins_correct:
  ok_ins n i ins /\ fholds fs s.regs /\ a64_rel cx p s ms /\ ms.PC = at base h /\
  code_at ms.MEM ms.PC (cins_code p fs h c i ins) /\
  h + LENGTH (cins_code p fs h c i ins) <= c /\ c < h + 2 ** 18 /\ c < 2 ** 25 /\ low_base base ==>
  ins_post fo host cx p s w (FST (tr_instr i ins)) base (h + LENGTH (cins_code p fs h c i ins)) c ms
Proof
  strip_tac >> Cases_on `settled p fs ins`
  >- (`(?wd a b imm. ins = Load wd a b imm) \/ (?wd a b imm. ins = Store wd a b imm)`
        by (Cases_on `ins` >> fs [settled_def]) >>
      `a < 16 /\ b < 16` by fs [ok_ins_def] >>
      `in_bounds p (ea s b imm) (width_bytes wd)` by (irule settles_sound >> qexists_tac `fs` >> fs [settled_def]) >>
      qpat_x_assum `ins = _` SUBST_ALL_TAC
      >- (`cins_code p fs h c i (Load wd a b imm) = addr_code b imm ++ [load_ins wd a (ea_reg b imm)] /\
           FST (tr_instr i (Load wd a b imm)) = [NCheck b imm (width_bytes wd) i; NLoad wd a b imm]`
            by fs [cins_code_def, tr_instr_def] >>
          pop_assum (fn t2 => pop_assum (fn t1 => RULE_ASSUM_TAC (REWRITE_RULE [t1, t2]) >> REWRITE_TAC [t1, t2])) >>
          irule uload_post >> asm_rewrite_tac [])
      >> `cins_code p fs h c i (Store wd a b imm) = addr_code b imm ++ [store_ins wd a (ea_reg b imm)] /\
          FST (tr_instr i (Store wd a b imm)) = [NCheck b imm (width_bytes wd) i; NStore wd a b imm]`
           by fs [cins_code_def, tr_instr_def] >>
      pop_assum (fn t2 => pop_assum (fn t1 => RULE_ASSUM_TAC (REWRITE_RULE [t1, t2]) >> REWRITE_TAC [t1, t2])) >>
      irule ustore_post >> asm_rewrite_tac []) >>
  `cins_code p fs h c i ins = ins_code h c i ins` by asm_simp_tac std_ss [cins_code_def] >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> REWRITE_TAC [th]) >>
  match_mp_tac ins_correct >> asm_rewrite_tac []
QED

(* ---- A fused compare and bnz ---- *)

(* a64Block's fused_post, saying which state the two steps end in: the bnz's exit from the state the compare leaves. *)
Theorem fused_run:
  fuses nr p ins [j] /\ fetch p i = SOME ins /\ ok_ins p.code_len i ins /\ i < p.code_len /\
  SND (tr_instr i ins) = XGoto j pc /\ chain p [j] /\ s.stat = Running /\ s.pc = i /\ mid cx p 2 s ms /\
  ms.PC = at base h /\ low_base base /\
  code_at ms.MEM ms.PC (ins_code h c i ins ++
    fused_code (THE (fuse ins (THE (fetch p j)))) (THE (fetch p j)) loc (h + LENGTH (ins_code h c i ins)) j) /\
  h + LENGTH (ins_code h c i ins) + 2 < 2 ** 18 /\ (!i. i < p.code_len ==> loc i < 2 ** 18) ==>
  ?ms' s1. RTC a64_next ms ms' /\ out cx p ms ms' /\
           nops_eval fo host p (FST (tr_instr i ins)) (s with fuel := s.fuel - 2) w = (INL s1, w) /\
           run fo host 2 p s w = (nexit_eval p s1 (SND (tr_instr j (THE (fetch p j)))), w) /\
           arrive cx p base loc (nexit_eval p s1 (SND (tr_instr j (THE (fetch p j))))) ms'
Proof
  strip_tac >> qpat_x_assum `chain p [j]` (strip_assume_tac o REWRITE_RULE [chain_def]) >> rename1 `fetch p j = SOME ins'` >>
  `?f a b d t cnd. ins = Alu f a b d /\ ins' = Bnz a t /\ cmp_cnd f = SOME cnd`
    by (qpat_x_assum `fuses _ _ _ _` mp_tac >> asm_rewrite_tac [fuses_def, HD, TL, optionTheory.THE_DEF] >>
        Cases_on `ins` >> Cases_on `ins'` >> rw [fuse_def, optionTheory.IS_SOME_EXISTS] >> metis_tac []) >>
  qpat_x_assum `ins = _` SUBST_ALL_TAC >> qpat_x_assum `ins' = _` SUBST_ALL_TAC >>
  `j = i + 1 /\ pc = i` by fs [tr_instr_def] >> qpat_x_assum `j = _` SUBST_ALL_TAC >> qpat_x_assum `pc = _` SUBST_ALL_TAC >>
  `a < 16 /\ b < 16 /\ d < 16 /\ i + 1 < p.code_len /\ alu_code f a b d <> NONE /\ t < p.code_len /\ i + 1 + 1 < p.code_len`
    by fs [ok_ins_def] >>
  `fuse (Alu f a b d) (Bnz a t) = SOME cnd` by simp [fuse_def] >>
  Cases_on `alu_code f a b d` >- fs [] >> rename1 `alu_code f a b d = SOME is` >>
  qpat_x_assum `code_at _ _ _` mp_tac >>
  asm_simp_tac (srw_ss()) [ins_code_def, optionTheory.THE_DEF, fused_code_def] >>
  simp_tac std_ss [code_at_append] >> strip_tac >>
  qpat_x_assum `mid _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [mid_def]) >>
  qabbrev_tac `s0 = s with fuel := s.fuel - 2` >>
  `a64_ok ms /\ a64_regs s0 ms` by fs [a64_rel_def, a64_st_def] >>
  inst_mp cmp_flags [`s` |-> `s0`, `c` |-> `d`] >> impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  qabbrev_tac `v = alu_eval f (s0.regs b) (s0.regs d)` >>
  `a64_rel cx p (set_r s0 a v) ms1` by (ex_tac rel_keeps [`ms`] >> asm_rewrite_tac []) >>
  `ms1.MEM = ms.MEM` by fs [a64_keeps_def] >>
  `ms1.PC = at base (h + LENGTH is)` by asm_rewrite_tac [at_add] >>
  `ConditionTest (cnd ?? 1w, ms1.PSTATE.N, ms1.PSTATE.Z, ms1.PSTATE.C, ms1.PSTATE.V) <=> v <> 0w`
    by (`cnd = 1w \/ cnd = 2w \/ cnd = 10w` by (Cases_on `f` >> fs [cmp_cnd_def]) >> metis_tac [cond_flip]) >>
  `(set_r s0 a v).regs a = v` by simp [set_r_def, set_reg_def, combinTheory.APPLY_UPDATE_THM] >>
  inst_mp fused_branch_correct [`s` |-> `set_r s0 a v`, `ms` |-> `ms1`, `h` |-> `h + LENGTH (is : instruction list)`,
                                `t1` |-> `loc (t : num)`, `t2` |-> `loc (i + 1 + 1)`] >>
  `loc t < 2 ** 18 /\ loc (i + 1 + 1) < 2 ** 18` by (conj_tac >> first_assum irule >> asm_rewrite_tac []) >>
  impl_tac >- (asm_rewrite_tac [] >> rpt conj_tac >> fs [ins_code_def]) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  (* The machine: the compare, then the bnz. *)
  qabbrev_tac `tg = if v = 0w then i + 1 + 1 else t` >>
  `tg < p.code_len` by (qunabbrev_tac `tg` >> rw []) >>
  `step fo host p s w = (set_r s0 a v with <| fuel := s.fuel - 1; pc := i + 1; stat := Running |>, w)`
    by (inst_mp step_ins [`f` |-> `s.fuel - 2`, `s1` |-> `set_r s0 a v`, `ins` |-> `Alu f a b d`] >>
        impl_tac >- (fs [ok_ins_def, tr_instr_def, nops_eval_def, nop_eval_def, Abbr `s0`, Abbr `v`] >> decide_tac) >>
        strip_tac >> fs [tr_instr_def, nexit_eval_def, jump_def]) >>
  qabbrev_tac `s2 = set_r s0 a v with <| fuel := s.fuel - 1; pc := i + 1; stat := Running |>` >>
  `step fo host p s2 w = (s2 with <| fuel := s.fuel - 2; pc := tg; stat := Running |>, w)`
    by (inst_mp step_ins [`s` |-> `s2`, `f` |-> `s.fuel - 2`, `s1` |-> `s2 with fuel := s.fuel - 2`, `ins` |-> `Bnz a t`] >>
        impl_tac >- (fs [Abbr `s2`, ok_ins_def, tr_instr_def, nops_eval_def] >> decide_tac) >>
        strip_tac >> asm_rewrite_tac [] >> fs [tr_instr_def, nexit_eval_def, jump_def, Abbr `s2`, Abbr `tg`] >>
        rw [] >> fs [set_r_def, set_reg_def, combinTheory.APPLY_UPDATE_THM]) >>
  (* The bnz's exit, from the state the compare leaves. *)
  `nexit_eval p (set_r s0 a v) (SND (tr_instr (i + 1) (Bnz a t))) = s2 with <| fuel := s.fuel - 2; pc := tg; stat := Running |>`
    by (simp_tac (srw_ss()) [tr_instr_def, nexit_eval_def] >> asm_rewrite_tac [] >>
        `(if v = 0w then i + 1 + 1 else t) = tg` by simp [Abbr `tg`] >> asm_rewrite_tac [jump_def] >>
        simp [Abbr `s2`, Abbr `s0`, set_r_def, state_component_equality]) >>
  qexistsl_tac [`ms2`, `set_r s0 a v`] >> asm_rewrite_tac [optionTheory.THE_DEF] >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule arithmeticTheory.NRC_RTC >> goal_assum drule)
  >- (irule out_same >> fs [])
  >- simp [tr_instr_def, nops_eval_def, nop_eval_def, Abbr `s0`, Abbr `v`]
  >- (rewrite_tac [arithmeticTheory.TWO, arithmeticTheory.ONE, run_def] >> asm_simp_tac std_ss [LET_THM, run_def])
  >> `ms2.PC = at base (loc tg)` by (qunabbrev_tac `tg` >> Cases_on `v = 0w` >> fs []) >>
  rewrite_tac [arrive_def] >> rpt conj_tac
  >- (qpat_x_assum `a64_rel _ _ (set_r _ _ _) ms2` mp_tac >> match_mp_tac (DECIDE ``(a <=> b) ==> (b ==> a)``) >>
      irule rel_vm >> simp [Abbr `s2`, Abbr `s0`, set_r_def])
  >- simp []
  >- simp []
  >> disj1_tac >> simp []
QED

(* The fused pair in a copy: its edges go where eloc says for the facts after the compare (a bnz changes none). *)
Theorem cfused_post:
  fuses nr p ins [j] /\ fetch p i = SOME ins /\ ok_ins p.code_len i ins /\ i < p.code_len /\
  SND (tr_instr i ins) = XGoto j pc /\ chain p [j] /\ s.stat = Running /\ s.pc = i /\ mid cx p 2 s ms /\
  fholds fs s.regs /\ ms.PC = at base h /\ low_base base /\
  code_at ms.MEM ms.PC (ins_code h c i ins ++
    fused_code (THE (fuse ins (THE (fetch p j)))) (THE (fetch p j))
      (eloc loc cloc fa (tf i ins fs) (SND (tr_instr j (THE (fetch p j))))) (h + LENGTH (ins_code h c i ins)) j) /\
  h + LENGTH (ins_code h c i ins) + 2 < 2 ** 18 /\ (!i. i < p.code_len ==> loc i < 2 ** 18 /\ cloc i < 2 ** 18) ==>
  cpost fo host cx p base loc cloc fa s w ms
Proof
  strip_tac >> qabbrev_tac `el = eloc loc cloc fa (tf i ins fs) (SND (tr_instr j (THE (fetch p j))))` >>
  `!i. i < p.code_len ==> el i < 2 ** 18` by (qunabbrev_tac `el` >> match_mp_tac eloc_lt_all >> metis_tac []) >>
  mp_tac (Q.INST [`loc` |-> `el : num -> num`] fused_run) >> impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`ms'`, `s1`] strip_assume_tac) >>
  `fholds fs (s with fuel := s.fuel - 2).regs` by simp [] >>
  `fholds (tf i ins fs) s1.regs` by metis_tac [tf_sound] >>
  rewrite_tac [cpost_def] >> qexistsl_tac [`2`, `nexit_eval p s1 (SND (tr_instr j (THE (fetch p j))))`, `ms'`] >>
  asm_rewrite_tac [] >> disj1_tac >> conj_tac >- simp [] >>
  irule exit_arrive >> qexists_tac `tf i ins fs` >> fs [Abbr `el`]
QED

(* ---- A copy's path ---- *)

Theorem cbody_correct:
  !ps fs h c s ms.
    ps <> [] /\ chain p ps /\ s.stat = Running /\ s.pc = HD ps /\ LENGTH ps < 4096 /\ mid cx p (LENGTH ps) s ms /\
    fholds fs s.regs /\ ms.PC = at base h /\ words_at ms.MEM base ws /\ code_safe cx p base ws /\ low_base base /\
    sub_at ws h (MAP enc (cbody nr loc cloc fa lk p fs h c ps)) /\ sub_at ws c (MAP enc (stubs c ps)) /\
    h + LENGTH (cbody nr loc cloc fa lk p fs h c ps) <= c /\ c + 4 * LENGTH ps < h + 2 ** 18 /\ c + 4 * LENGTH ps < 2 ** 25 /\
    p.code_len < 2 ** 25 /\ (!i. i < p.code_len ==> loc i < 2 ** 25 /\ cloc i < 2 ** 25) /\
    (nr ==> c + 4 * LENGTH ps < 2 ** 18 /\ !i. i < p.code_len ==> loc i < 2 ** 18 /\ cloc i < 2 ** 18) ==>
    cpost fo host cx p base loc cloc fa s w ms
Proof
  Induct >- simp [] >> rpt strip_tac >> rename1 `i :: ps` >> rename1 `ms.PC = at base h` >>
  fs [chain_def] >>
  Cases_on `fuses nr p ins ps`
  >- (`?j. ps = [j]` by (Cases_on `ps` >> fs [fuses_def]) >> BasicProvers.VAR_EQ_TAC >> fs [] >>
      `cins_code p fs h c i ins = ins_code h c i ins`
        by (`?f a b d. ins = Alu f a b d`
              by (qpat_x_assum `fuses _ _ _ _` mp_tac >> Cases_on `ins` >> simp [fuses_def, fuse_def]) >>
            simp [cins_code_def, settled_def]) >>
      qpat_x_assum `sub_at ws h _` mp_tac >> qpat_x_assum `h + _ <= c` mp_tac >>
      simp_tac std_ss [cbody_def, LET_THM] >> asm_simp_tac std_ss [optionTheory.THE_DEF, HD] >> rpt strip_tac >>
      qabbrev_tac `el = eloc loc cloc fa (tf i ins fs) (SND (tr_instr j (THE (fetch p j))))` >>
      `code_at ms.MEM (at base h) (ins_code h c i ins ++
         fused_code (THE (fuse ins (THE (fetch p j)))) (THE (fetch p j)) el (h + LENGTH (ins_code h c i ins)) j)`
        by (irule code_of_sub >> qexists_tac `ws` >> asm_rewrite_tac [] >> fs [optionTheory.THE_DEF]) >>
      `LENGTH (fused_code (THE (fuse ins (THE (fetch p j)))) (THE (fetch p j)) el (h + LENGTH (ins_code h c i ins)) j) = 2`
        by (qpat_x_assum `fuses _ _ _ _` mp_tac >> rw [fuses_def, optionTheory.IS_SOME_EXISTS] >>
            Cases_on `ins` >> fs [fuse_def] >> Cases_on `THE (fetch p j)` >> fs [] >> rw [fused_code_def, goto_len]) >>
      qunabbrev_tac `el` >>
      mp_tac cfused_post >> impl_tac >- (asm_rewrite_tac [] >> rpt strip_tac >> `nr` by fs [fuses_def] >> fs [chain_def]) >>
      simp []) >>
  qpat_x_assum `sub_at ws h _` mp_tac >> qpat_x_assum `sub_at ws c _` mp_tac >> qpat_x_assum `h + _ <= c` mp_tac >>
  simp_tac std_ss [cbody_def, stubs_def, LET_THM] >> asm_simp_tac std_ss [MAP_APPEND, LENGTH_APPEND, optionTheory.THE_DEF] >>
  rpt strip_tac >>
  imp_res_tac sub_split >> qabbrev_tac `ic = cins_code p fs h c i ins` >>
  `code_at ms.MEM (at base h) ic` by metis_tac [code_of_sub] >>
  qpat_x_assum `mid _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [mid_def]) >>
  qabbrev_tac `s0 = s with fuel := s.fuel - SUC (LENGTH ps)` >>
  `fholds fs s0.regs` by simp [Abbr `s0`] >>
  inst_mp cins_correct [`n` |-> `p.code_len`, `s` |-> `s0`] >>
  impl_tac >- (fs [Abbr `ic`] >> fs []) >>
  rewrite_tac [ins_post_def] >> asm_rewrite_tac [] >>
  (* The hand-over of instruction i, from any state that still holds s. *)
  `!ms1. RTC a64_next ms ms1 /\ out cx p ms ms1 /\ a64_rel cx p s0 ms1 /\ ms1.PC = at base c ==>
         cpost fo host cx p base loc cloc fa s w ms`
    by (rpt strip_tac >>
        `code_at ms1.MEM (at base c) (stub c (SUC (LENGTH ps)) i)`
          by (ex_tac code_of_sub [`ws`] >> asm_rewrite_tac [] >> conj_tac >- metis_tac [words_out] >>
              qpat_x_assum `sub_at ws c (MAP enc (stub _ _ _))` mp_tac >> simp_tac std_ss [LENGTH]) >>
        `a64_st cx p s ms1 /\ ms1.REG 15w = n2w s.fuel - n2w (SUC (LENGTH ps))`
          by (qpat_x_assum `a64_rel _ _ _ ms1` (strip_assume_tac o REWRITE_RULE [a64_rel_def]) >>
              inst_mp st_vm [`s'` |-> `s0`, `ms` |-> `ms1`] >>
              impl_tac >- simp [Abbr `s0`] >> strip_tac >> asm_rewrite_tac [] >> conj_tac >- metis_tac [] >>
              qunabbrev_tac `s0` >> rewrite_tac [state_accfupds, combinTheory.K_THM] >>
              irule wordsTheory.n2w_sub >> asm_rewrite_tac []) >>
        inst_mp stub_correct [`ms` |-> `ms1`, `n` |-> `SUC (LENGTH (ps : num list))`] >>
        impl_tac >- (asm_rewrite_tac [] >> fs []) >> strip_tac >>
        ex_tac cpost_hand [`ms1`, `ms'`] >> asm_rewrite_tac []) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac)
  >- ((* The operations are done. *)
      inst_mp step_ins [`f` |-> `s.fuel - SUC (LENGTH (ps : num list))`] >>
      impl_tac >- (fs [Abbr `s0`] >> fs []) >> strip_tac >>
      `fholds (tf i ins fs) s1.regs` by (irule tf_sound >> metis_tac []) >>
      `words_at ms1.MEM base ws` by metis_tac [words_out] >>
      Cases_on `ps = []`
      >- (fs [] >>
          qabbrev_tac `el = eloc loc cloc fa (tf i ins fs) (SND (tr_instr i ins))` >>
          `code_at ms1.MEM (at base (h + LENGTH ic)) (exit_code nr el (lk i) p.code_len (h + LENGTH ic) c (SND (tr_instr i ins)))`
            by metis_tac [code_of_sub] >>
          `(!i. i < p.code_len ==> el i < 2 ** 25) /\ (nr ==> !i. i < p.code_len ==> el i < 2 ** 18)`
            by (qunabbrev_tac `el` >> conj_tac >- (match_mp_tac eloc_lt_all >> fs []) >>
                strip_tac >> match_mp_tac eloc_lt_all >> fs []) >>
          inst_mp exit_correct [`ms` |-> `ms1`, `h` |-> `h + LENGTH (ic : instruction list)`, `lk` |-> `lk (i : num)`,
                                `loc` |-> `el`] >>
          impl_tac >- (asm_rewrite_tac [] >> rpt strip_tac >> fs []) >>
          `s1 with fuel := s.fuel - 1 = s1` by simp [state_component_equality] >>
          disch_then (qx_choose_then `ms2` strip_assume_tac)
          >- (rewrite_tac [cpost_def] >>
              qexistsl_tac [`1`, `nexit_eval p s1 (SND (tr_instr i ins))`, `ms2`] >> asm_simp_tac std_ss [run_1] >>
              conj_tac >- chain_tac rtc_trans [] >>
              conj_tac >- metis_tac [out_same, out_trans] >>
              disj1_tac >> irule exit_arrive >> qexists_tac `tf i ins fs` >> fs [Abbr `el`]) >>
          `s1 = s0` by fs [tr_instr_def, nops_eval_def, Abbr `s0`] >>
          first_x_assum match_mp_tac >> qexists_tac `ms2` >> fs [] >> chain_tac rtc_trans [out_same, out_trans]) >>
      fs [] >>
      qabbrev_tac `s2 = nexit_eval p (s1 with fuel := s.fuel - 1) (XGoto (HD ps) pc)` >>
      `HD ps < p.code_len` by (Cases_on `ps` >> fs [chain_def]) >>
      `s2 = s1 with <| fuel := s.fuel - 1; pc := HD ps |>`
        by (qunabbrev_tac `s2` >> simp [nexit_eval_def, jump_def, state_component_equality]) >>
      `mid cx p (LENGTH ps) s2 ms1`
        by (rewrite_tac [mid_def] >> asm_simp_tac (srw_ss()) [] >> fs [] >>
            qpat_x_assum `a64_rel cx p s1 ms1` mp_tac >>
            match_mp_tac (DECIDE ``(a <=> b) ==> (b ==> a)``) >> irule rel_vm >> simp []) >>
      `fholds (tf i ins fs) s2.regs` by simp [] >>
      first_x_assum (qspecl_then [`tf i ins fs`, `h + LENGTH ic`, `c + 4`, `s2`, `ms1`] mp_tac) >>
      impl_tac >- (asm_rewrite_tac [] >> fs [] >>
                   qpat_x_assum `sub_at ws (c + _) _` mp_tac >>
                   simp [stub_def, refund_code_def, li2_len, goto_len] >> rpt strip_tac >> fs [arithmeticTheory.MULT_SUC]) >>
      rewrite_tac [cpost_def] >> strip_tac >>
      qexistsl_tac [`SUC j`, `s'`, `ms'`] >> asm_rewrite_tac [run_def] >> asm_simp_tac std_ss [LET_THM] >>
      chain_tac rtc_trans [out_trans])
  >> first_x_assum match_mp_tac >> qexists_tac `ms1` >> asm_rewrite_tac []
QED

(* ---- A copy of a block ---- *)

Theorem cblock_correct:
  s.stat = Running /\ s.pc < p.code_len /\ a64_rel cx p s ms /\ ms.PC = at base h /\ fholds (fentry fa s.pc) s.regs /\
  words_at ms.MEM base ws /\ code_safe cx p base ws /\ low_base base /\
  sub_at ws h (MAP enc (cblock nr loc cloc fa lk cov p h s.pc)) /\
  LENGTH (cblock nr (K 0) (K 0) fa lk cov p 0 s.pc) < 2 ** 18 /\ h + LENGTH (cblock nr (K 0) (K 0) fa lk cov p 0 s.pc) < 2 ** 25 /\
  p.code_len < 2 ** 25 /\ (!i. i < p.code_len ==> loc i < 2 ** 25 /\ cloc i < 2 ** 25) /\
  (nr ==> h + LENGTH (cblock nr (K 0) (K 0) fa lk cov p 0 s.pc) < 2 ** 18 /\
          !i. i < p.code_len ==> loc i < 2 ** 18 /\ cloc i < 2 ** 18) ==>
  cpost fo host cx p base loc cloc fa s w ms
Proof
  strip_tac >> qabbrev_tac `ps = path p (MIN (cov s.pc) 4095) s.pc` >> qabbrev_tac `fs = fentry fa s.pc` >>
  `LENGTH (cblock nr loc cloc fa lk cov p h s.pc) = LENGTH (cblock nr (K 0) (K 0) fa lk cov p 0 s.pc)` by metis_tac [cblock_len] >>
  `code_at ms.MEM (at base h) (cblock nr loc cloc fa lk cov p h s.pc)` by metis_tac [code_of_sub] >>
  Cases_on `ps = []`
  >- (`cblock nr loc cloc fa lk cov p h s.pc = li2_code 17w (n2w s.pc) ++ goto_at (h + 2) p_step` by simp [cblock_def] >> fs [] >>
      mp_tac to_step >> impl_tac >- (asm_rewrite_tac [] >> fs [li2_len, goto_len]) >> strip_tac >>
      ex_tac cpost_hand [`ms`, `ms'`] >> simp [out_def]) >>
  qabbrev_tac `c = h + 2 + LENGTH (cbody nr loc cloc fa lk p fs 0 0 ps)` >>
  `cblock nr loc cloc fa lk cov p h s.pc =
     charge_code (LENGTH ps) (n2w (c - (h + 1))) ++ cbody nr loc cloc fa lk p fs (h + 2) c ps ++ stubs c ps`
    by (simp [cblock_def, Abbr `c`, Abbr `fs`] >> metis_tac [cbody_len]) >>
  `LENGTH (cbody nr loc cloc fa lk p fs (h + 2) c ps) = LENGTH (cbody nr loc cloc fa lk p fs 0 0 ps)` by metis_tac [cbody_len] >>
  `LENGTH (charge_code (LENGTH ps) (n2w (c - (h + 1)))) = 2` by simp [charge_code_def] >>
  `LENGTH (cblock nr (K 0) (K 0) fa lk cov p 0 s.pc) = 2 + LENGTH (cbody nr loc cloc fa lk p fs 0 0 ps) + 4 * LENGTH ps`
    by (qpat_x_assum `LENGTH (cblock nr loc _ _ _ _ _ _ _) = _` (assume_tac o SYM) >> asm_rewrite_tac [LENGTH_APPEND, stubs_len]) >>
  `h + 2 + LENGTH (cbody nr loc cloc fa lk p fs 0 0 ps) = c` by simp [Abbr `c`] >>
  qpat_x_assum `sub_at _ _ _` mp_tac >> asm_rewrite_tac [MAP_APPEND] >> strip_tac >>
  drule sub_split >> strip_tac >> drule sub_split >> strip_tac >>
  fs [] >>
  `LENGTH ps < 4096`
    by (`LENGTH ps <= MIN (cov s.pc) 4095` by metis_tac [path_len] >> fs [arithmeticTheory.MIN_DEF] >>
        BasicProvers.EVERY_CASE_TAC >> decide_tac) >>
  `chain p ps` by metis_tac [path_chain] >>
  `HD ps = s.pc` by metis_tac [path_hd] >>
  `code_at ms.MEM ms.PC (charge_code (LENGTH ps) (n2w (c - (h + 1))))` by metis_tac [code_of_sub] >>
  `low (ms.PC + 4w + off19 (n2w (c - (h + 1))))` by (asm_rewrite_tac [at_add] >> irule low_off19 >> fs []) >>
  drule_all charge_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `s.fuel < dimword (:64)` by fs [a64_rel_def] >>
  `h + 1 <= c /\ c < h + 1 + 2 ** 18` by simp [] >>
  `ms1.PC = if s.fuel < LENGTH ps then at base c else at base (h + 2)` by asm_simp_tac std_ss [at_add, at_off19] >>
  `sub_at ws c (MAP enc (stubs c ps))`
    by (`h + (LENGTH (charge_code (LENGTH ps) (n2w (c - (h + 1)))) + LENGTH (cbody nr loc cloc fa lk p fs (h + 2) c ps)) = c`
          by decide_tac >>
        qpat_x_assum `sub_at ws _ (MAP enc (stubs _ _))` mp_tac >> pop_assum (fn th => rewrite_tac [th])) >>
  `sub_at ws (h + 2) (MAP enc (cbody nr loc cloc fa lk p fs (h + 2) c ps))`
    by (qpat_x_assum `sub_at ws (h + LENGTH _) _` mp_tac >> asm_rewrite_tac []) >>
  Cases_on `s.fuel < LENGTH ps`
  >- (`?r. stubs c ps = stub c (LENGTH ps) s.pc ++ r`
        by (Cases_on `ps` >- fs [] >> qexists_tac `stubs (c + 4) t` >> fs [stubs_def]) >>
      `sub_at ws c (MAP enc (stub c (LENGTH ps) s.pc))`
        by (qpat_x_assum `sub_at ws c (MAP enc (stubs _ _))` mp_tac >> asm_rewrite_tac [MAP_APPEND] >> strip_tac >>
            drule sub_split >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
      `code_at ms.MEM (at base c) (stub c (LENGTH ps) s.pc)` by metis_tac [code_of_sub] >>
      `ms1.PC = at base c` by (qpat_x_assum `ms1.PC = if _ then at base c else _` mp_tac >> asm_rewrite_tac []) >>
      rpt (qpat_x_assum `ms1.PC = if _ then _ else _` kall_tac) >>
      inst_mp stub_correct [`ms` |-> `ms1`, `n` |-> `LENGTH (ps : num list)`] >>
      impl_tac >- (asm_rewrite_tac [] >> fs []) >> strip_tac >>
      ex_tac cpost_hand [`ms1`, `ms'`] >> asm_rewrite_tac [] >> metis_tac [out_same]) >>
  `mid cx p (LENGTH ps) s ms1`
    by (rewrite_tac [mid_def] >> asm_rewrite_tac [] >> conj_tac >- (irule charge_done >> asm_rewrite_tac []) >> decide_tac) >>
  mp_tac (Q.SPECL [`ps`, `fs`, `h + 2`, `c`, `s`, `ms1`] cbody_correct) >>
  impl_tac >- (asm_rewrite_tac [] >> rpt strip_tac >> fs []) >>
  rewrite_tac [cpost_def] >> strip_tac >> qexistsl_tac [`j`, `s'`, `ms'`] >> asm_rewrite_tac [] >>
  chain_tac rtc_trans [out_same, out_trans]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("cins_len", cins_len), ("cbody_len", cbody_len), ("cblock_len", cblock_len), ("eloc_lt", eloc_lt), ("eloc_lt_all", eloc_lt_all),
           ("cpost_hand", cpost_hand), ("exit_arrive", exit_arrive),
           ("fused_run", fused_run), ("cfused_post", cfused_post), ("uload_correct", uload_correct), ("ustore_correct", ustore_correct), ("uload_post", uload_post), ("ustore_post", ustore_post),
           ("cins_correct", cins_correct), ("cbody_correct", cbody_correct), ("cblock_correct", cblock_correct)];
