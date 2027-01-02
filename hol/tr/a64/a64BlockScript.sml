(* Backend B, NTL to Arm64 (docs/design/translator.md): a block of code for each pc, and what it does.

   The block at pc i covers a path of instructions, i and then the target of each exit that has only one, fall-through, jmp and jal
   alike, as far as a bound chosen per pc. The whole path's fuel is charged at once. Each instruction has a hand-over of its own after
   the block, which gives back the fuel from that instruction on and goes to the shared code that calls vm_step. A path of no
   instruction at all is a block that only hands over.

   block_correct holds for any choice of bounds, and of the likely targets a jr tries first, so whatever chooses them is not in the
   proof. *)
Theory a64Block
Ancestors
  list rich_list machine theorems ntl a64Step a64Lower a64Data a64Check a64Ops a64Ins
Libs
  wordsLib blastLib a64ChainLib

(* ---- Code in memory, as a list of words from base ---- *)

Definition words_at_def:
  words_at m base ws <=> !i. i < LENGTH ws ==> word_at m (at base i) (EL i ws)
End

(* xs is the part of ws from position h. *)
Definition sub_at_def:
  sub_at ws (h : num) xs <=> ?u v. ws = u ++ xs ++ v /\ LENGTH u = h
End

Theorem sub_split:
  sub_at ws h (xs ++ ys) ==> sub_at ws h xs /\ sub_at ws (h + LENGTH xs) ys
Proof
  rw [sub_at_def]
  >- (qexistsl_tac [`u`, `ys ++ v`] >> simp [])
  >> qexistsl_tac [`u ++ xs`, `v`] >> simp []
QED

Theorem sub_word:
  sub_at ws h (x :: xs) ==> h < LENGTH ws /\ EL h ws = x
Proof
  rw [sub_at_def] >- simp [] >>
  rewrite_tac [GSYM APPEND_ASSOC, APPEND] >> `LENGTH u <= LENGTH u` by simp [] >> asm_simp_tac std_ss [EL_APPEND2, EL, HD]
QED

Theorem code_of_sub:
  !is k. words_at m base ws /\ sub_at ws k (MAP enc is) ==> code_at m (at base k) is
Proof
  Induct >- simp [code_at_def] >> rpt gen_tac >> rename1 `i :: is` >> strip_tac >> fs [] >> rewrite_tac [code_at_def] >> conj_tac
  >- (drule sub_word >> strip_tac >> fs [words_at_def] >> metis_tac []) >>
  rewrite_tac [at_add] >> first_x_assum irule >> asm_rewrite_tac [] >>
  `sub_at ws k ([enc i] ++ MAP enc is)` by simp [] >> drule sub_split >> simp []
QED

(* ---- Branches anywhere in the code ---- *)

Definition rel26_def:
  rel26 (h : num) (t : num) : 26 word = n2w t - n2w h
End

Theorem at_off26:
  h < 2 ** 25 /\ t < 2 ** 25 ==> at base h + off26 (rel26 h t) = at base t
Proof
  strip_tac >>
  `!x y : word64. x <+ 0x2000000w /\ y <+ 0x2000000w ==> off26 (w2w x - w2w y) = 4w * x - 4w * y`
    by (rewrite_tac [off26_def] >> rpt strip_tac >> FULL_BBLAST_TAC) >>
  pop_assum (qspecl_then [`n2w t`, `n2w h`] mp_tac) >> impl_tac >- fs [wordsTheory.WORD_LO] >>
  `w2w (n2w t : word64) = n2w t : 26 word /\ w2w (n2w h : word64) = n2w h : 26 word`
    by (rewrite_tac [wordsTheory.w2w_def, wordsTheory.w2n_n2w] >>
        `t < dimword (:64) /\ h < dimword (:64)` by fs [] >> asm_simp_tac std_ss [arithmeticTheory.LESS_MOD]) >>
  asm_rewrite_tac [rel26_def] >> disch_then SUBST1_TAC >> rewrite_tac [at_def, wordsTheory.word_mul_n2w] >>
  rewrite_tac [wordsTheory.word_sub_def] >>
  `!a b c : word64. a + b + (c + -b) = a + c` by BBLAST_TAC >> asm_rewrite_tac []
QED

(* A conditional branch, cbz or cbnz reaches 1 MB either way: anywhere in code under 1 MB. *)
Definition rel19_def:
  rel19 (h : num) (t : num) : 19 word = n2w t - n2w h
End

Theorem at_rel19:
  h < 2 ** 18 /\ t < 2 ** 18 ==> at base h + off19 (rel19 h t) = at base t
Proof
  strip_tac >>
  `!x y : word64. x <+ 0x40000w /\ y <+ 0x40000w ==> off19 (w2w x - w2w y) = 4w * x - 4w * y`
    by (rewrite_tac [off19_def] >> rpt strip_tac >> FULL_BBLAST_TAC) >>
  pop_assum (qspecl_then [`n2w t`, `n2w h`] mp_tac) >> impl_tac >- fs [wordsTheory.WORD_LO] >>
  `w2w (n2w t : word64) = n2w t : 19 word /\ w2w (n2w h : word64) = n2w h : 19 word`
    by (rewrite_tac [wordsTheory.w2w_def, wordsTheory.w2n_n2w] >>
        `t < dimword (:64) /\ h < dimword (:64)` by fs [] >> asm_simp_tac std_ss [arithmeticTheory.LESS_MOD]) >>
  asm_rewrite_tac [rel19_def] >> disch_then SUBST1_TAC >> rewrite_tac [at_def, wordsTheory.word_mul_n2w] >>
  rewrite_tac [wordsTheory.word_sub_def] >>
  `!a b c : word64. a + b + (c + -b) = a + c` by BBLAST_TAC >> asm_rewrite_tac []
QED

Definition bcond_at_def:
  bcond_at h t cnd = Branch (BranchConditional (off19 (rel19 h t), cnd))
End

Definition cbnz_at_def:
  cbnz_at a h t = Branch (CompareAndBranch@64 (1w, F, off19 (rel19 h t), vreg a))
End

(* ---- Positions in the shared code ---- *)

(* Where the code that calls vm_step starts, with a pc in x17, and the jump through the table. a64RunScript.sml has both. *)
Definition p_step_def:
  p_step = 45n
End

Definition p_jump_def:
  p_jump = 88n
End

(* ---- Exits ---- *)

Definition goto_at_def:
  goto_at h t = goto_code (rel26 h t)
End

(* jr: a compare and a branch for each likely target, then the check, then the table. In code under 1 MB (nr) the branch goes
   straight to the target's block; else it jumps over a b. *)
Definition jr_code_def:
  jr_code nr loc n h c a [] =
    (cmpv_code (vreg a) n ++ [Branch (BranchConditional (off19 (n2w (c - (h + LENGTH (cmpv_code (vreg a) n)))), 2w))]) ++
    (Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, vreg a, 31w, 17w)) ::
     goto_at (h + LENGTH (cmpv_code (vreg a) n) + 2) p_jump) /\
  jr_code nr loc n h c a (r :: rs) =
    if nr then (cmpv_code (vreg a) r ++ [bcond_at (h + LENGTH (cmpv_code (vreg a) r)) (loc r) 0w]) ++
               jr_code nr loc n (h + LENGTH (cmpv_code (vreg a) r) + 1) c a rs
    else (cmpv_code (vreg a) r ++ [Branch (BranchConditional (off19 2w, 1w))]) ++
         (goto_at (h + LENGTH (cmpv_code (vreg a) r) + 1) (loc r) ++
          jr_code nr loc n (h + LENGTH (cmpv_code (vreg a) r) + 2) c a rs)
End

(* jnz: in code under 1 MB, cbnz to the first target, then b to the second; else cbz over a b to the first. *)
Definition exit_code_def:
  exit_code nr loc lk n h c x =
    case x of
    | XGoto t pc => goto_at h (loc t)
    | XBranch a t1 t2 pc =>
        if nr then cbnz_at a h (loc t1) :: goto_at (h + 1) (loc t2)
        else zero_code a 2w ++ goto_at (h + 1) (loc t1) ++ goto_at (h + 2) (loc t2)
    | XJump a pc => jr_code nr loc n h c a (FILTER (\r. r < n) lk)
    | _ => []
End

(* A compare whose result a bnz right after it tests: the bnz branches on the compare's flags, in code under 1 MB. *)
Definition fuse_def:
  fuse ins ins' =
    case ins of
    | Alu f a b c => (case ins' of Bnz a' t => if a' = a then cmp_cnd f else NONE | _ => NONE)
    | _ => NONE
End

Definition fuses_def:
  fuses nr p ins ps <=> nr /\ ps <> [] /\ TL ps = [] /\ IS_SOME (fuse ins (THE (fetch p (HD ps))))
End

(* The bnz at j, after the compare: b.cnd to its target when the result is not 0, then b to j + 1. *)
Definition fused_code_def:
  fused_code cnd ins' loc h (j : num) =
    case ins' of Bnz a t => bcond_at h (loc t) (cnd ?? 1w) :: goto_at (h + 1) (loc (j + 1)) | _ => []
End

(* ---- The path, its code and its hand-overs ---- *)

Definition path_def:
  path p 0 i = [] /\
  path p (SUC k) i =
    if ~(i < p.code_len) then []
    else case fetch p i of
         | NONE => []
         | SOME ins =>
             if ok_ins p.code_len i ins then
               i :: (case SND (tr_instr i ins) of XGoto t pc => path p k t | _ => [])
             else []
End

Definition body_def:
  body nr loc lk p h c [] = [] /\
  body nr loc lk p h c (i :: ps) =
    let ins = THE (fetch p i) in
    let ic = ins_code h c i ins in
      ic ++ (if ps = [] then exit_code nr loc (lk i) p.code_len (h + LENGTH ic) c (SND (tr_instr i ins))
             else if fuses nr p ins ps then
               fused_code (THE (fuse ins (THE (fetch p (HD ps))))) (THE (fetch p (HD ps))) loc (h + LENGTH ic) (HD ps)
             else body nr loc lk p (h + LENGTH ic) (c + 4) ps)
End

(* The hand-over at pc i, n of the block's charge to give back: the pc goes in x17. *)
Definition stub_def:
  stub c n i = refund_code n ++ li2_code 17w (n2w i) ++ goto_at (c + 3) p_step
End

Definition stubs_def:
  stubs c [] = [] /\
  stubs c (i :: ps) = stub c (LENGTH (i :: ps)) i ++ stubs (c + 4) ps
End

Definition block_def:
  block nr loc lk cov p h i =
    let ps = path p (MIN (cov i) 4095) i in
      if ps = [] then li2_code 17w (n2w i) ++ goto_at (h + 2) p_step
      else let c = h + 2 + LENGTH (body nr loc lk p 0 0 ps) in
             charge_code (LENGTH ps) (n2w (c - (h + 1))) ++ body nr loc lk p (h + 2) c ps ++ stubs c ps
End

(* ---- Lengths do not depend on where the code is ---- *)

Theorem ins_len:
  LENGTH (ins_code h c i ins) = LENGTH (ins_code 0 0 i ins)
Proof
  Cases_on `ins` >> simp [ins_code_def, zero_code_def, guard_len]
QED

Theorem goto_len:
  LENGTH (goto_at h t) = 1
Proof
  simp [goto_at_def, goto_code_def]
QED

Theorem jr_len:
  !rs h c h' c' loc'. LENGTH (jr_code nr loc n h c a rs) = LENGTH (jr_code nr loc' n h' c' a rs)
Proof
  Induct >> rw [jr_code_def, goto_len] >> metis_tac []
QED

Theorem exit_len:
  LENGTH (exit_code nr loc lk n h c x) = LENGTH (exit_code nr (K 0) lk n 0 0 x)
Proof
  Cases_on `x` >> rw [exit_code_def, goto_len, zero_code_def] >> metis_tac [jr_len]
QED

Theorem fused_len:
  LENGTH (fused_code cnd ins loc h j) = LENGTH (fused_code cnd ins loc' h' j)
Proof
  Cases_on `ins` >> simp [fused_code_def, goto_len]
QED

Theorem body_len:
  !ps h c h' c' loc'. LENGTH (body nr loc lk p h c ps) = LENGTH (body nr loc' lk p h' c' ps)
Proof
  `!i ins h c h' c'. LENGTH (ins_code h c i ins) = LENGTH (ins_code h' c' i ins)` by metis_tac [ins_len] >>
  `!x lk n h c h' c' loc loc'. LENGTH (exit_code nr loc lk n h c x) = LENGTH (exit_code nr loc' lk n h' c' x)`
    by metis_tac [exit_len] >>
  Induct >> rw [body_def] >> metis_tac [fused_len]
QED

Theorem stubs_len:
  !ps c. LENGTH (stubs c ps) = 4 * LENGTH ps
Proof
  Induct >> simp [stubs_def, stub_def, refund_code_def, li2_len, goto_len]
QED

Theorem block_len:
  LENGTH (block nr loc lk cov p h i) = LENGTH (block nr (K 0) lk cov p 0 i)
Proof
  rw [block_def, li2_len, goto_len, charge_code_def, stubs_len] >> metis_tac [body_len]
QED

(* ---- The path runs on: each instruction is translated, and each but the last goes to the next ---- *)

Definition chain_def:
  chain p [] = T /\
  chain p (i :: ps) =
    (i < p.code_len /\ (?ins. fetch p i = SOME ins /\ ok_ins p.code_len i ins /\
       (ps <> [] ==> ?pc. SND (tr_instr i ins) = XGoto (HD ps) pc)) /\ chain p ps)
End

Theorem path_hd:
  path p k i <> [] ==> HD (path p k i) = i
Proof
  Cases_on `k` >> rw [path_def] >> BasicProvers.EVERY_CASE_TAC >> fs []
QED

Theorem path_chain:
  !k i. chain p (path p k i)
Proof
  Induct >> rw [path_def, chain_def] >> Cases_on `fetch p i` >> rw [chain_def] >> fs []
  >- (Cases_on `SND (tr_instr i x)` >> fs [] >> metis_tac [path_hd])
  >> Cases_on `SND (tr_instr i x)` >> simp [chain_def]
QED

Theorem path_len:
  !k i. LENGTH (path p k i) <= k
Proof
  Induct >> rw [path_def] >> Cases_on `fetch p i` >> rw [] >> Cases_on `SND (tr_instr i x)` >> simp []
QED

(* ---- One machine step, from the operations and the exit ---- *)

Theorem rel_vm:
  s'.regs = s.regs /\ s'.mem = s.mem /\ s'.fuel = s.fuel ==> (a64_rel cx p s' ms <=> a64_rel cx p s ms)
Proof
  strip_tac >> rewrite_tac [a64_rel_def] >> imp_res_tac st_vm >> asm_rewrite_tac []
QED

(* The operations do not read the fuel, so they may run with any. *)
Theorem ops_fuel:
  ok_ins n i ins /\ nops_eval fo host p (FST (tr_instr i ins)) (s with fuel := f) w = (INL s1, w) ==>
  nops_eval fo host p (FST (tr_instr i ins)) (s with fuel := g) w = (INL (s1 with fuel := g), w) /\ s1.fuel = f /\ s1.stat = s.stat
Proof
  Cases_on `ins` >>
  simp_tac (srw_ss()) [ok_ins_def, tr_instr_def, nops_eval_def, nop_eval_def, LET_THM, set_r_def, ea_def, stop_def] >>
  rpt COND_CASES_TAC >> simp_tac (srw_ss()) [] >>
  rpt (disch_then (map_every (fn th => if is_eq (concl th) andalso is_var (rhs (concl th)) then SUBST_ALL_TAC (SYM th)
                                       else if is_eq (concl th) andalso is_var (lhs (concl th)) then SUBST_ALL_TAC th
                                       else assume_tac th) o CONJUNCTS)) >>
  simp_tac (srw_ss()) []
QED

Theorem step_ins:
  s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME ins /\ ok_ins p.code_len s.pc ins /\ 0 < s.fuel /\
  nops_eval fo host p (FST (tr_instr s.pc ins)) (s with fuel := f) w = (INL s1, w) ==>
  step fo host p s w = (nexit_eval p (s1 with fuel := s.fuel - 1) (SND (tr_instr s.pc ins)), w) /\
  s1.fuel = f /\ s1.stat = Running
Proof
  strip_tac >> drule_all (Q.GEN `g` ops_fuel) >> disch_then (qspec_then `s.fuel - 1` strip_assume_tac) >>
  `cost ins = 1` by (qpat_x_assum `ok_ins _ _ _` mp_tac >> Cases_on `ins` >> simp [ok_ins_def, cost_def, opcode_cost_def]) >>
  `~is_q64 ins` by (qpat_x_assum `ok_ins _ _ _` mp_tac >> Cases_on `ins` >> simp [ok_ins_def, isolationTheory.is_q64_def]) >>
  `~(s.fuel < 1)` by decide_tac >> Cases_on `tr_instr s.pc ins` >>
  `step fo host p s w = nstep fo host p (translate p) s w` by (irule (GSYM nstep_step_fetch) >> simp []) >>
  pop_assum SUBST1_TAC >>
  fs [nstep_def, translate_def, tr_block_def, nops_eval_def, nop_eval_def]
QED

(* ---- Where a block ends ---- *)

(* At the code of the state's own pc, or at the jump through the table with the pc in x17; or at the hand-over with it in x17. *)
Definition arrive_def:
  arrive cx p base loc s ms <=>
    a64_rel cx p s ms /\ s.stat = Running /\ s.pc < p.code_len /\
    (ms.PC = at base (loc s.pc) \/ (ms.PC = at base p_jump /\ ms.REG 17w = n2w s.pc))
End

Definition hand_def:
  hand cx p base s ms <=> a64_rel cx p s ms /\ s.stat = Running /\ ms.PC = at base p_step /\ ms.REG 17w = n2w s.pc
End

Theorem li17:
  a64_ok ms /\ code_at ms.MEM ms.PC (li2_code 17w v) /\ v <+ 0x100000000w ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG 17w = v /\ ms'.PC = ms.PC + 8w
Proof
  strip_tac >> inst_mp li2_correct [`r` |-> `17w`] >> impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >>
  strip_tac >> qexists_tac `ms'` >> asm_rewrite_tac [a64_same_def, combinTheory.APPLY_UPDATE_THM] >> rw []
QED

(* A branch to anywhere. x17 is as it was. *)
Theorem goto_at_correct:
  a64_ok ms /\ low_base base /\ ms.PC = at base h /\ code_at ms.MEM ms.PC (goto_at h t) /\ h < 2 ** 25 /\ t < 2 ** 25 ==>
  ?ms'. RTC a64_next ms ms' /\ a64_same ms ms' /\ ms'.REG = ms.REG /\ ms'.PC = at base t
Proof
  rewrite_tac [goto_at_def, goto_code_def, code_at_def] >> strip_tac >>
  `low (ms.PC + off26 (rel26 h t))` by (asm_simp_tac std_ss [at_off26] >> fs [low_base_def]) >> drule_all step_b >> strip_tac >>
  `aligned 2 ms.PC` by fs [a64_ok_def] >>
  qexists_tac `goto_pc ms (ms.PC + off26 (rel26 h t))` >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (irule same_goto >> metis_tac [aligned_off])
  >- simp [goto_pc_def]
  >> asm_simp_tac std_ss [goto_pc_def, at_off26, arm8Theory.arm8_state_accfupds, combinTheory.K_THM]
QED

Theorem small_word:
  i < 2 ** 25 ==> (n2w i : word64) <+ 0x100000000w
Proof
  rw [wordsTheory.WORD_LO]
QED

(* The shared end of every hand-over. *)
Theorem to_step:
  low_base base /\ a64_rel cx p s ms /\ s.stat = Running /\ s.pc < 2 ** 25 /\ ms.PC = at base h /\ h + 2 < 2 ** 25 /\
  code_at ms.MEM ms.PC (li2_code 17w (n2w s.pc) ++ goto_at (h + 2) p_step) ==>
  ?ms'. RTC a64_next ms ms' /\ ms'.MEM = ms.MEM /\ hand cx p base s ms'
Proof
  simp_tac std_ss [code_at_append, li2_len] >> strip_tac >> `a64_ok ms` by fs [a64_rel_def, a64_st_def] >>
  inst_mp li17 [`v` |-> `n2w s.pc`] >> impl_tac >- asm_simp_tac std_ss [small_word] >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >> imp_res_tac same_ok >>
  `ms1.PC = at base (h + 2)` by asm_rewrite_tac [at_add] >>
  inst_mp goto_at_correct [`ms` |-> `ms1`, `h` |-> `h + 2`, `t` |-> `p_step`] >>
  impl_tac >- (qpat_x_assum `code_at _ _ (goto_at _ _)` mp_tac >> asm_rewrite_tac [at_add] >> simp [p_step_def]) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >> imp_res_tac same_ok >>
  qexists_tac `ms2` >> asm_rewrite_tac [hand_def] >> conj_tac >- chain_tac rtc_trans [] >> metis_tac [rel_same]
QED

Theorem stub_correct:
  low_base base /\ a64_st cx p s ms /\ ms.REG 15w = n2w s.fuel - n2w n /\ s.fuel < dimword (:64) /\ n < 4096 /\ s.stat = Running /\
  s.pc < 2 ** 25 /\ ms.PC = at base c /\ c + 3 < 2 ** 25 /\ code_at ms.MEM ms.PC (stub c n s.pc) ==>
  ?ms'. RTC a64_next ms ms' /\ ms'.MEM = ms.MEM /\ hand cx p base s ms'
Proof
  rewrite_tac [stub_def] >> once_rewrite_tac [GSYM APPEND_ASSOC] >> once_rewrite_tac [code_at_append] >> strip_tac >>
  drule_all refund_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `LENGTH (refund_code n) = 1` by simp [refund_code_def] >>
  inst_mp to_step [`ms` |-> `ms1`, `h` |-> `c + 1`] >>
  impl_tac >- (asm_rewrite_tac [at_add] >> qpat_x_assum `code_at _ _ (_ ++ _)` mp_tac >> asm_rewrite_tac [at_add] >>
               `c + 1 + 2 = c + 3` by decide_tac >> asm_rewrite_tac []) >>
  strip_tac >> qexists_tac `ms'` >> asm_rewrite_tac [] >> chain_tac rtc_trans []
QED

(* ---- The exits ---- *)

Theorem off2:
  at base h + off19 2w = at base (h + 2)
Proof
  inst_mp at_off19 [`t` |-> `h + 2`] >> impl_tac >- simp [] >> `h + 2 - h = 2` by decide_tac >> asm_rewrite_tac []
QED

Theorem branch_at_correct:
  low_base base /\ a < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\ h + 2 < 2 ** 25 /\ t1 < 2 ** 25 /\ t2 < 2 ** 25 /\
  code_at ms.MEM ms.PC (zero_code a 2w ++ goto_at (h + 1) t1 ++ goto_at (h + 2) t2) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p s ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = at base (if s.regs a = 0w then t2 else t1)
Proof
  `LENGTH (zero_code a 2w) = 1` by simp [zero_code_def] >>
  asm_simp_tac std_ss [code_at_append, LENGTH_APPEND, goto_len] >> strip_tac >>
  `low (at base h + off19 2w)` by (rewrite_tac [off2] >> fs [low_base_def]) >>
  inst_mp zero_correct [`c` |-> `a`, `d` |-> `2w`] >> impl_tac >- asm_rewrite_tac [] >>
  asm_rewrite_tac [off2, at_add] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `a64_ok ms1` by fs [a64_rel_def, a64_st_def] >>
  Cases_on `s.regs a = 0w` >> fs []
  >- (inst_mp goto_at_correct [`ms` |-> `ms1`, `h` |-> `h + 2`, `t` |-> `t2`] >>
      impl_tac >- (asm_rewrite_tac [] >> qpat_x_assum `code_at _ _ (goto_at (h + 2) _)` mp_tac >> simp [at_add]) >> strip_tac >>
      imp_res_tac same_ok >> qexists_tac `ms'` >> asm_rewrite_tac [] >> chain_tac rtc_trans [rel_same])
  >> inst_mp goto_at_correct [`ms` |-> `ms1`, `h` |-> `h + 1`, `t` |-> `t1`] >>
  impl_tac >- (asm_rewrite_tac [] >> qpat_x_assum `code_at _ _ (goto_at (h + 1) _)` mp_tac >> simp [at_add]) >> strip_tac >>
  imp_res_tac same_ok >> qexists_tac `ms'` >> asm_rewrite_tac [] >> chain_tac rtc_trans [rel_same]
QED

(* jr: the block of the pc in the register, the table with it in x17, or the hand-over when it is no pc at all. *)
(* Code at a position of the code, with no word sums. *)
Theorem code_at_at:
  (code_at m (at base h) (xs ++ ys) <=> code_at m (at base h) xs /\ code_at m (at base (h + LENGTH xs)) ys) /\
  (code_at m (at base h) (x :: xs) <=> word_at m (at base h) (enc x) /\ code_at m (at base (h + 1)) xs)
Proof
  rw [code_at_append, code_at_def, at_add]
QED

(* Facts a compare with a pc gives. *)
Theorem tests_lt:
  m < 2 ** 25 ==>
  !f x. (ConditionTest (2w, (sub_flags f x (n2w m)).N, (sub_flags f x (n2w m)).Z, (sub_flags f x (n2w m)).C, (sub_flags f x (n2w m)).V)
           <=> ~(w2n (x : word64) < m)) /\
        (ConditionTest (0w, (sub_flags f x (n2w m)).N, (sub_flags f x (n2w m)).Z, (sub_flags f x (n2w m)).C, (sub_flags f x (n2w m)).V)
           <=> w2n x = m) /\
        (ConditionTest (1w, (sub_flags f x (n2w m)).N, (sub_flags f x (n2w m)).Z, (sub_flags f x (n2w m)).C, (sub_flags f x (n2w m)).V)
           <=> w2n x <> m)
Proof
  strip_tac >> rpt gen_tac >> irule cmp_tests >> fs []
QED

Theorem jr_correct:
  !rs h ms. low_base base /\ a < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\
    h + LENGTH (jr_code nr loc n h c a rs) <= c /\ c < h + 2 ** 18 /\ c < 2 ** 25 /\
    n < 2 ** 25 /\ (!i. i < n ==> loc i < 2 ** 25) /\ (nr ==> c < 2 ** 18 /\ !i. i < n ==> loc i < 2 ** 18) /\
    EVERY (\r. r < n) rs /\ code_at ms.MEM ms.PC (jr_code nr loc n h c a rs) ==>
    ?ms'. RTC a64_next ms ms' /\ a64_rel cx p s ms' /\ ms'.MEM = ms.MEM /\
          if w2n (s.regs a) < n then
            (ms'.PC = at base (loc (w2n (s.regs a))) \/ (ms'.PC = at base p_jump /\ ms'.REG 17w = s.regs a))
          else ms'.PC = at base c
Proof
  Induct
  >- (rpt strip_tac >> `a64_ok ms /\ ms.REG (vreg a) = s.regs a` by fs [a64_rel_def, a64_st_def, a64_regs_def] >>
      `vreg a <> 31w /\ vreg a <> 16w /\ vreg a <> 17w` by metis_tac [vreg_not] >>
      qpat_x_assum `h + _ <= c` mp_tac >> qpat_x_assum `code_at _ _ _` mp_tac >> asm_rewrite_tac [] >>
      simp_tac std_ss [jr_code_def, code_at_at, LENGTH_APPEND, LENGTH, goto_len, code_at_def] >>
      qabbrev_tac `k = LENGTH (cmpv_code (vreg a) n)` >> rpt strip_tac >>
      `h + k <= c /\ c < h + k + 2 ** 18 /\ c <= 2 ** 25` by decide_tac >>
      `at base (h + k) + off19 (n2w (c - (h + k))) = at base c` by (irule at_off19 >> asm_rewrite_tac []) >>
      mp_tac (Q.INST [`r` |-> `vreg a`, `cnd` |-> `2w`, `d` |-> `n2w (c - (h + k))`] cmpvb_correct) >>
      impl_tac >- (asm_rewrite_tac [at_add, code_at_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                   fs [low_base_def, markerTheory.Abbrev_def]) >>
      disch_then (qx_choose_then `ms1` strip_assume_tac) >> imp_res_tac same_ok >>
      `a64_rel cx p s ms1 /\ ms1.MEM = ms.MEM` by metis_tac [rel_same, a64_same_def] >>
      qpat_x_assum `ms1.PC = _` mp_tac >> asm_rewrite_tac [UNDISCH (Q.INST [`m` |-> `n`] tests_lt), at_add] >> strip_tac >>
      reverse (Cases_on `w2n (s.regs a) < n`) >- (qexists_tac `ms1` >> fs []) >>
      `ms1.PC = at base (h + k + 1)` by (qpat_x_assum `ms1.PC = _` mp_tac >> asm_rewrite_tac []) >>
      `ms1.REG (vreg a) = s.regs a` by fs [a64_rel_def, a64_st_def, a64_regs_def] >>
      inst_mp step_mov [`ra` |-> `17w`, `rb` |-> `vreg a`, `ms` |-> `ms1`] >>
      impl_tac >- (asm_rewrite_tac [] >> fs []) >>
      asm_rewrite_tac [] >> strip_tac >>
      qabbrev_tac `ms2 = set_x ms1 17w (s.regs a)` >>
      `RTC a64_next ms1 ms2 /\ a64_same ms1 ms2 /\ ms2.PC = at base (h + k + 2) /\ ms2.REG 17w = s.regs a /\ ms2.MEM = ms.MEM`
        by (qunabbrev_tac `ms2` >> rpt conj_tac
            >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
            >- (rewrite_tac [a64_same_def] >> rpt conj_tac
                >- simp [set_x_def] >- simp [set_x_def] >- (irule ok_set_x >> asm_rewrite_tac []) >>
                rw [set_x_def, combinTheory.APPLY_UPDATE_THM])
            >- (asm_simp_tac (srw_ss()) [set_x_def] >> `h + k + 2 = h + k + 1 + 1` by decide_tac >> asm_rewrite_tac [] >>
                rewrite_tac [at_add])
            >- simp [set_x_def, combinTheory.APPLY_UPDATE_THM]
            >> simp [set_x_def]) >>
      imp_res_tac same_ok >>
      `code_at ms2.MEM ms2.PC (goto_at (h + k + 2) p_jump)` by (asm_rewrite_tac [] >> fs []) >>
      inst_mp goto_at_correct [`ms` |-> `ms2`, `h` |-> `h + k + 2`, `t` |-> `p_jump`] >>
      impl_tac >- (asm_rewrite_tac [] >> fs [p_jump_def]) >>
      disch_then (qx_choose_then `ms3` strip_assume_tac) >> imp_res_tac same_ok >>
      qexists_tac `ms3` >> rpt conj_tac
      >- (irule rtc_trans >> qexists_tac `ms2` >> asm_rewrite_tac [] >> irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- (irule rel_same >> qexists_tac `ms2` >> asm_rewrite_tac [] >> irule rel_same >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- fs [a64_same_def]
      >> asm_rewrite_tac [] >> fs [a64_same_def]) >>
  rpt strip_tac >> rename1 `jr_code nr loc n k0 c a (q :: rs)` >>
  `a64_ok ms /\ ms.REG (vreg a) = s.regs a` by fs [a64_rel_def, a64_st_def, a64_regs_def] >>
  `vreg a <> 31w /\ vreg a <> 16w` by metis_tac [vreg_not] >>
  `q < n /\ EVERY (\r. r < n) rs /\ q < 2 ** 25` by fs [] >>
  qpat_x_assum `k0 + _ <= c` mp_tac >> qpat_x_assum `code_at _ _ _` mp_tac >> asm_rewrite_tac [] >>
  Cases_on `nr` >> simp_tac std_ss [jr_code_def, code_at_at, LENGTH_APPEND, LENGTH, goto_len, bcond_at_def, code_at_def] >>
  qabbrev_tac `k = LENGTH (cmpv_code (vreg a) q)` >> rpt strip_tac
  >- ((* near: b.eq straight to the target's block *)
      qunabbrev_tac `k` >>
      `k0 + LENGTH (cmpv_code (vreg a) q) < 2 ** 18 /\ loc q < 2 ** 18` by (fs [] >> decide_tac) >>
      `at base (k0 + LENGTH (cmpv_code (vreg a) q)) + off19 (rel19 (k0 + LENGTH (cmpv_code (vreg a) q)) (loc q)) = at base (loc q)` by (irule at_rel19 >> asm_rewrite_tac []) >>
      `low (at base (loc q))` by (qpat_x_assum `low_base _` mp_tac >> rewrite_tac [low_base_def] >> disch_then irule >> fs []) >>
      mp_tac (Q.INST [`r` |-> `vreg a`, `n` |-> `q`, `cnd` |-> `0w`, `d` |-> `rel19 (k0 + LENGTH (cmpv_code (vreg a) q)) (loc q)`,
                      `k` |-> `LENGTH (cmpv_code (vreg a) q)`] cmpvb_correct) >>
      impl_tac >- (asm_rewrite_tac [at_add, code_at_def] >> fs []) >>
      disch_then (qx_choose_then `ms1` strip_assume_tac) >> imp_res_tac same_ok >>
      `a64_rel cx p s ms1 /\ ms1.MEM = ms.MEM` by metis_tac [rel_same, a64_same_def] >>
      qpat_x_assum `ms1.PC = _` mp_tac >> asm_rewrite_tac [UNDISCH (Q.INST [`m` |-> `q`] tests_lt), at_add] >> strip_tac >>
      Cases_on `w2n (s.regs a) = q`
      >- (qexists_tac `ms1` >> fs []) >>
      `ms1.PC = at base (k0 + LENGTH (cmpv_code (vreg a) q) + 1)` by (qpat_x_assum `ms1.PC = _` mp_tac >> asm_rewrite_tac []) >>
      first_x_assum (qspecl_then [`k0 + LENGTH (cmpv_code (vreg a) q) + 1`, `ms1`] mp_tac) >>
      impl_tac >- (asm_rewrite_tac [] >> fs []) >>
      disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >> rpt conj_tac
      >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >> asm_rewrite_tac [] >> fs [])
  >> `at base (k0 + k) + off19 2w = at base (k0 + k + 2)` by rewrite_tac [off2] >>
  mp_tac (Q.INST [`r` |-> `vreg a`, `n` |-> `q`, `cnd` |-> `1w`, `d` |-> `2w`] cmpvb_correct) >>
  impl_tac >- (asm_rewrite_tac [at_add, code_at_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                   fs [low_base_def, markerTheory.Abbrev_def]) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >> imp_res_tac same_ok >>
  `a64_rel cx p s ms1 /\ ms1.MEM = ms.MEM` by metis_tac [rel_same, a64_same_def] >>
  qpat_x_assum `ms1.PC = _` mp_tac >> asm_rewrite_tac [UNDISCH (Q.INST [`m` |-> `q`] tests_lt), at_add] >> strip_tac >>
  Cases_on `w2n (s.regs a) = q`
  >- (`ms1.PC = at base (k0 + k + 1)` by (qpat_x_assum `ms1.PC = _` mp_tac >> asm_rewrite_tac []) >>
      `loc q < 2 ** 25` by fs [] >>
      `code_at ms1.MEM ms1.PC (goto_at (k0 + k + 1) (loc q))` by (asm_rewrite_tac [] >> fs []) >>
      inst_mp goto_at_correct [`ms` |-> `ms1`, `h` |-> `k0 + k + 1`, `t` |-> `loc (q : num)`] >>
      impl_tac >- (asm_rewrite_tac [] >> fs []) >>
      disch_then (qx_choose_then `ms2` strip_assume_tac) >> imp_res_tac same_ok >>
      qexists_tac `ms2` >> rpt conj_tac
      >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- (irule rel_same >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- fs [a64_same_def]
      >> fs []) >>
  `ms1.PC = at base (k0 + k + 2)` by (qpat_x_assum `ms1.PC = _` mp_tac >> asm_rewrite_tac []) >>
  first_x_assum (qspecl_then [`k0 + k + 2`, `ms1`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac [] >> fs []) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >> asm_rewrite_tac [] >> fs []
QED

(* cbnz to the first target, then b to the second, in code under 1 MB. *)
Theorem cbnz_branch_correct:
  low_base base /\ a < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\ h + 1 < 2 ** 18 /\ t1 < 2 ** 18 /\ t2 < 2 ** 25 /\
  code_at ms.MEM ms.PC (cbnz_at a h t1 :: goto_at (h + 1) t2) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p s ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = at base (if s.regs a = 0w then t2 else t1)
Proof
  rewrite_tac [code_at_def, cbnz_at_def] >> strip_tac >>
  `a64_ok ms /\ ms.REG (vreg a) = s.regs a` by fs [a64_rel_def, a64_st_def, a64_regs_def] >>
  `aligned 2 ms.PC /\ vreg a <> 31w` by (fs [a64_ok_def] >> metis_tac [vreg_not]) >>
  `h < 2 ** 18` by decide_tac >>
  `ms.PC + off19 (rel19 h t1) = at base t1` by (asm_rewrite_tac [] >> irule at_rel19 >> asm_rewrite_tac []) >>
  `aligned 2 (ms.PC + off19 (rel19 h t1))` by metis_tac [aligned_off] >>
  `low (ms.PC + off19 (rel19 h t1))` by (asm_rewrite_tac [] >> fs [low_base_def]) >>
  `code_at ms.MEM (at base (h + 1)) (goto_at (h + 1) t2)`
    by (qpat_x_assum `code_at _ (_ + 4w) _` mp_tac >> asm_rewrite_tac [at_add]) >>
  mp_tac (Q.INST [`rt` |-> `vreg a`, `d` |-> `rel19 h t1`] step_cbnz) >> impl_tac >- asm_rewrite_tac [] >>
  asm_rewrite_tac [] >> strip_tac >> Cases_on `s.regs a = 0w`
  >- (qabbrev_tac `ms1 = next_pc ms` >>
      `RTC a64_next ms ms1 /\ a64_same ms ms1 /\ ms1.PC = at base (h + 1) /\ ms1.MEM = ms.MEM`
        by (qunabbrev_tac `ms1` >> rpt conj_tac
            >- (irule relationTheory.RTC_SINGLE >> rfs [a64_next_def])
            >- (irule same_next >> asm_rewrite_tac [])
            >- asm_rewrite_tac [next_pc_def, arm8Theory.arm8_state_accfupds, combinTheory.K_THM, at_add]
            >> simp [next_pc_def]) >>
      `a64_ok ms1 /\ a64_rel cx p s ms1` by metis_tac [same_ok, rel_same] >>
      inst_mp goto_at_correct [`ms` |-> `ms1`, `h` |-> `h + 1`, `t` |-> `t2`] >>
      impl_tac >- (asm_rewrite_tac [] >> fs []) >>
      disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >> rpt conj_tac
      >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- (irule rel_same >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- fs [a64_same_def]
      >> asm_rewrite_tac []) >>
  qexists_tac `goto_pc ms (at base t1)` >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> rfs [a64_next_def])
  >- (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac [] >> irule same_goto >> metis_tac [])
  >- simp [goto_pc_def]
  >> asm_rewrite_tac [goto_pc_def, arm8Theory.arm8_state_accfupds, combinTheory.K_THM]
QED

(* The flags of a compare decide cnd; its opposite is cnd with the low bit flipped. *)
Theorem cond_flip:
  (cnd = 1w \/ cnd = 2w \/ cnd = 10w : word4) ==> (ConditionTest (cnd ?? 1w, n, z, c, v) <=> ~ConditionTest (cnd, n, z, c, v))
Proof
  rw [] >> simp [arm8_stepTheory.ConditionTest]
QED

(* b.cnd to the first target when the compare's result is not 0, then b to the second. *)
Theorem fused_branch_correct:
  low_base base /\ a64_rel cx p s ms /\ ms.PC = at base h /\ h + 1 < 2 ** 18 /\ t1 < 2 ** 18 /\ t2 < 2 ** 25 /\
  (ConditionTest (cnd ?? 1w, ms.PSTATE.N, ms.PSTATE.Z, ms.PSTATE.C, ms.PSTATE.V) <=> (v : word64) <> 0w) /\
  code_at ms.MEM ms.PC (bcond_at h t1 (cnd ?? 1w) :: goto_at (h + 1) t2) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p s ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = at base (if v = 0w then t2 else t1)
Proof
  rewrite_tac [code_at_def, bcond_at_def] >> strip_tac >> `a64_ok ms` by fs [a64_rel_def, a64_st_def] >>
  `h < 2 ** 18` by decide_tac >>
  `ms.PC + off19 (rel19 h t1) = at base t1` by (asm_rewrite_tac [] >> irule at_rel19 >> asm_rewrite_tac []) >>
  `low (ms.PC + off19 (rel19 h t1))` by (asm_rewrite_tac [] >> fs [low_base_def]) >>
  `code_at ms.MEM (at base (h + 1)) (goto_at (h + 1) t2)`
    by (qpat_x_assum `code_at _ (_ + 4w) _` mp_tac >> asm_rewrite_tac [at_add]) >>
  drule_all bcond_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `a64_ok ms1 /\ a64_rel cx p s ms1 /\ ms1.MEM = ms.MEM` by metis_tac [same_ok, rel_same, a64_same_def] >>
  qpat_x_assum `ms1.PC = _` mp_tac >> asm_rewrite_tac [] >> Cases_on `v = 0w` >> asm_rewrite_tac [] >> strip_tac
  >- (`ms1.PC = at base (h + 1)` by asm_rewrite_tac [at_add] >>
      inst_mp goto_at_correct [`ms` |-> `ms1`, `h` |-> `h + 1`, `t` |-> `t2`] >>
      impl_tac >- (asm_rewrite_tac [] >> fs []) >>
      disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >> rpt conj_tac
      >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- (irule rel_same >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- fs [a64_same_def]
      >> asm_rewrite_tac []) >>
  qexists_tac `ms1` >> asm_rewrite_tac []
QED

(* The exit of the last instruction of a path: s1 is the state its operations leave. A jr has none, so its hand-over finds the state
   the jr itself started from. *)
Theorem exit_correct:
  low_base base /\ ok_ins p.code_len i ins /\ a64_rel cx p s1 ms /\ s1.stat = Running /\ ms.PC = at base h /\
  h + LENGTH (exit_code nr loc lk p.code_len h c (SND (tr_instr i ins))) <= c /\ c < h + 2 ** 18 /\ c < 2 ** 25 /\
  p.code_len < 2 ** 25 /\ (!i. i < p.code_len ==> loc i < 2 ** 25) /\
  (nr ==> c < 2 ** 18 /\ !i. i < p.code_len ==> loc i < 2 ** 18) /\
  code_at ms.MEM ms.PC (exit_code nr loc lk p.code_len h c (SND (tr_instr i ins))) ==>
  ?ms'. RTC a64_next ms ms' /\ ms'.MEM = ms.MEM /\
        (arrive cx p base loc (nexit_eval p s1 (SND (tr_instr i ins))) ms' \/
         (?a. ins = Jr a) /\ a64_rel cx p s1 ms' /\ ms'.PC = at base c)
Proof
  strip_tac >>
  `(?t pc. SND (tr_instr i ins) = XGoto t pc /\ t < p.code_len) \/
   (?a t1 t2 pc. SND (tr_instr i ins) = XBranch a t1 t2 pc /\ a < 16 /\ t1 < p.code_len /\ t2 < p.code_len) \/
   (?a pc. SND (tr_instr i ins) = XJump a pc /\ a < 16 /\ ins = Jr a)`
    by (Cases_on `ins` >> fs [ok_ins_def, tr_instr_def])
  >- (fs [exit_code_def, goto_len] >> `a64_ok ms` by fs [a64_rel_def, a64_st_def] >>
      inst_mp goto_at_correct [`t` |-> `loc (t : num)`] >> impl_tac >- fs [] >> strip_tac >> imp_res_tac same_ok >>
      qexists_tac `ms'` >> asm_rewrite_tac [] >> disj1_tac >> `a64_rel cx p s1 ms'` by metis_tac [rel_same] >>
      fs [arrive_def, nexit_eval_def, jump_def] >>
      inst_mp rel_vm [`s'` |-> `s1 with <| pc := t; stat := Running |>`, `s` |-> `s1`, `ms` |-> `ms'`] >> simp [])
  >- (fs [exit_code_def] >>
      `?ms'. RTC a64_next ms ms' /\ a64_rel cx p s1 ms' /\ ms'.MEM = ms.MEM /\
             ms'.PC = at base (if s1.regs a = 0w then loc t2 else loc t1)`
        by (Cases_on `nr` >> fs [goto_len, zero_code_def]
            >- (inst_mp cbnz_branch_correct [`s` |-> `s1`, `t1` |-> `loc (t1 : num)`, `t2` |-> `loc (t2 : num)`] >>
                impl_tac >- (fs [] >> decide_tac) >> metis_tac [])
            >> inst_mp branch_at_correct [`s` |-> `s1`, `t1` |-> `loc (t1 : num)`, `t2` |-> `loc (t2 : num)`] >>
            impl_tac >- (fs [zero_code_def] >> metis_tac []) >> metis_tac []) >>
      pop_assum strip_assume_tac >>
      qexists_tac `ms'` >> asm_rewrite_tac [] >> disj1_tac >>
      qabbrev_tac `t = if s1.regs a = 0w then t2 else t1` >>
      `t < p.code_len /\ ms'.PC = at base (loc t)` by (qunabbrev_tac `t` >> rw [] >> fs []) >>
      asm_simp_tac (srw_ss()) [arrive_def, nexit_eval_def, jump_def] >>
      inst_mp rel_vm [`s'` |-> `s1 with <| pc := t; stat := Running |>`, `s` |-> `s1`, `ms` |-> `ms'`] >> simp [])
  >> fs [exit_code_def] >>
  mp_tac (Q.SPECL [`FILTER (\r. r < p.code_len) lk`, `h`, `ms`] (Q.INST [`s` |-> `s1`, `n` |-> `p.code_len`] jr_correct)) >>
  impl_tac >- fs [EVERY_FILTER] >> strip_tac >>
  qexists_tac `ms'` >> asm_rewrite_tac [] >>
  Cases_on `w2n (s1.regs a) < p.code_len` >> fs []
  >- (disj1_tac >> simp [arrive_def, nexit_eval_def, jump_def] >>
      inst_mp rel_vm [`s'` |-> `s1 with <| pc := w2n (s1.regs a); stat := Running |>`, `s` |-> `s1`, `ms` |-> `ms'`] >>
      simp [])
  >- (disj1_tac >> simp [arrive_def, nexit_eval_def, jump_def] >>
      inst_mp rel_vm [`s'` |-> `s1 with <| pc := w2n (s1.regs a); stat := Running |>`, `s` |-> `s1`, `ms` |-> `ms'`] >>
      simp [])
QED

(* ---- A path ---- *)

(* The state half way along a path: the machine's, but for the fuel of the k instructions still to come, taken off already. *)
Definition mid_def:
  mid cx p k s ms <=> a64_rel cx p (s with fuel := s.fuel - k) ms /\ k <= s.fuel /\ s.fuel < dimword (:64)
End

(* Memory that keeps the code is memory that differs inside the instance's memory only. *)
Definition code_safe_def:
  code_safe cx p base (ws : word32 list) <=> !j. j < 4 * LENGTH ws ==> ~in_im cx p (base + n2w j)
End

Theorem words_out:
  words_at ms.MEM base ws /\ code_safe cx p base ws /\ out cx p ms ms' ==> words_at ms'.MEM base ws
Proof
  strip_tac >> rewrite_tac [words_at_def] >> rpt strip_tac >> `word_at ms.MEM (at base i) (EL i ws)` by fs [words_at_def] >>
  `!k. k < 4 ==> ms'.MEM (at base i + n2w k) = ms.MEM (at base i + n2w k)`
    by (rpt strip_tac >> `4 * i + k < 4 * LENGTH ws` by decide_tac >>
        `at base i + n2w k = base + n2w (4 * i + k)`
          by rewrite_tac [at_def, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
        pop_assum SUBST1_TAC >> fs [out_def, code_safe_def]) >>
  first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >> first_assum (qspec_then `2` mp_tac) >>
  first_x_assum (qspec_then `3` mp_tac) >> qpat_x_assum `word_at _ _ _` mp_tac >> rewrite_tac [word_at_def] >> simp []
QED

Definition path_post_def:
  path_post fo host cx p base loc s (w : 'w) ms strict <=>
    ?j s' ms'. RTC a64_next ms ms' /\ out cx p ms ms' /\ run fo host j p s w = (s', w) /\
               ((strict ==> 0 < j) /\ arrive cx p base loc s' ms' \/ hand cx p base s' ms')
End

Theorem run_1:
  run fo host 1 p s w = step fo host p s w
Proof
  rewrite_tac [arithmeticTheory.ONE, run_def] >> Cases_on `step fo host p s w` >> simp [run_def]
QED

Theorem post_hand_here:
  RTC a64_next ms ms1 /\ out cx p ms ms1 /\ RTC a64_next ms1 ms2 /\ ms2.MEM = ms1.MEM /\ hand cx p base s ms2 ==>
  path_post fo host cx p base loc s w ms b
Proof
  rw [path_post_def] >> qexistsl_tac [`0`, `s`, `ms2`] >> simp [run_def] >> conj_tac >- chain_tac rtc_trans [] >>
  metis_tac [out_same, out_trans]
QED

(* A compare and the bnz on its result, which branches on the compare's flags: two steps of the machine. *)
Theorem fused_post:
  fuses nr p ins [j] /\ fetch p i = SOME ins /\ ok_ins p.code_len i ins /\ i < p.code_len /\
  SND (tr_instr i ins) = XGoto j pc /\ chain p [j] /\ s.stat = Running /\ s.pc = i /\ mid cx p 2 s ms /\
  ms.PC = at base h /\ low_base base /\
  code_at ms.MEM ms.PC (ins_code h c i ins ++
    fused_code (THE (fuse ins (THE (fetch p j)))) (THE (fetch p j)) loc (h + LENGTH (ins_code h c i ins)) j) /\
  h + LENGTH (ins_code h c i ins) + 2 < 2 ** 18 /\ (!i. i < p.code_len ==> loc i < 2 ** 18) ==>
  path_post fo host cx p base loc s w ms T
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
  rewrite_tac [path_post_def] >>
  qexistsl_tac [`2`, `s2 with <| fuel := s.fuel - 2; pc := tg; stat := Running |>`, `ms2`] >>
  rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule arithmeticTheory.NRC_RTC >> goal_assum drule)
  >- (irule out_same >> fs [])
  >- (rewrite_tac [arithmeticTheory.TWO, arithmeticTheory.ONE, run_def] >> asm_simp_tac std_ss [LET_THM, run_def])
  >> disj1_tac >> conj_tac >- simp [] >>
  `ms2.PC = at base (loc tg)` by (qunabbrev_tac `tg` >> Cases_on `v = 0w` >> fs []) >>
  rewrite_tac [arrive_def] >> rpt conj_tac
  >- (qpat_x_assum `a64_rel _ _ (set_r _ _ _) ms2` mp_tac >> match_mp_tac (DECIDE ``(a <=> b) ==> (b ==> a)``) >>
      irule rel_vm >> simp [Abbr `s2`, Abbr `s0`, set_r_def])
  >- simp []
  >- simp []
  >> disj1_tac >> simp []
QED

Theorem body_correct:
  !ps h c s ms.
    ps <> [] /\ chain p ps /\ s.stat = Running /\ s.pc = HD ps /\ LENGTH ps < 4096 /\ mid cx p (LENGTH ps) s ms /\
    ms.PC = at base h /\ words_at ms.MEM base ws /\ code_safe cx p base ws /\ low_base base /\
    sub_at ws h (MAP enc (body nr loc lk p h c ps)) /\ sub_at ws c (MAP enc (stubs c ps)) /\
    h + LENGTH (body nr loc lk p h c ps) <= c /\ c + 4 * LENGTH ps < h + 2 ** 18 /\ c + 4 * LENGTH ps < 2 ** 25 /\
    p.code_len < 2 ** 25 /\ (!i. i < p.code_len ==> loc i < 2 ** 25) /\
    (nr ==> c + 4 * LENGTH ps < 2 ** 18 /\ !i. i < p.code_len ==> loc i < 2 ** 18) ==>
    path_post fo host cx p base loc s w ms T
Proof
  Induct >- simp [] >> rpt strip_tac >> rename1 `i :: ps` >> rename1 `ms.PC = at base h` >>
  fs [chain_def] >>
  Cases_on `fuses nr p ins ps`
  >- (`?j. ps = [j]` by (Cases_on `ps` >> fs [fuses_def]) >> BasicProvers.VAR_EQ_TAC >> fs [] >>
      qpat_x_assum `sub_at ws h _` mp_tac >> qpat_x_assum `h + _ <= c` mp_tac >>
      simp_tac std_ss [body_def, LET_THM] >> asm_simp_tac std_ss [optionTheory.THE_DEF, HD] >> rpt strip_tac >>
      `code_at ms.MEM (at base h) (ins_code h c i ins ++
         fused_code (THE (fuse ins (THE (fetch p j)))) (THE (fetch p j)) loc (h + LENGTH (ins_code h c i ins)) j)`
        by (irule code_of_sub >> qexists_tac `ws` >> asm_rewrite_tac [] >> fs [optionTheory.THE_DEF]) >>
      `LENGTH (fused_code (THE (fuse ins (THE (fetch p j)))) (THE (fetch p j)) loc (h + LENGTH (ins_code h c i ins)) j) = 2`
        by (qpat_x_assum `fuses _ _ _ _` mp_tac >> rw [fuses_def, optionTheory.IS_SOME_EXISTS] >>
            Cases_on `ins` >> fs [fuse_def] >> Cases_on `THE (fetch p j)` >> fs [] >> rw [fused_code_def, goto_len]) >>
      mp_tac fused_post >> impl_tac >- (asm_rewrite_tac [] >> rpt strip_tac >> `nr` by fs [fuses_def] >> fs [chain_def]) >> simp []) >>
  qpat_x_assum `sub_at ws h _` mp_tac >> qpat_x_assum `sub_at ws c _` mp_tac >> qpat_x_assum `h + _ <= c` mp_tac >>
  simp_tac std_ss [body_def, stubs_def, LET_THM] >> asm_simp_tac std_ss [MAP_APPEND, LENGTH_APPEND] >> rpt strip_tac >>
  imp_res_tac sub_split >> qabbrev_tac `ic = ins_code h c i ins` >>
  `code_at ms.MEM (at base h) ic` by metis_tac [code_of_sub] >>
  qpat_x_assum `mid _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [mid_def]) >>
  inst_mp ins_correct [`n` |-> `p.code_len`, `s` |-> `s with fuel := s.fuel - SUC (LENGTH (ps : num list))`] >>
  impl_tac >- (asm_rewrite_tac [] >> fs []) >>
  rewrite_tac [ins_post_def] >> asm_rewrite_tac [] >>
  (* The hand-over of instruction i, from any state that still holds s. *)
  `!ms1. RTC a64_next ms ms1 /\ out cx p ms ms1 /\ a64_rel cx p (s with fuel := s.fuel - SUC (LENGTH ps)) ms1 /\
         ms1.PC = at base c ==> path_post fo host cx p base loc s w ms T`
    by (rpt strip_tac >>
        `code_at ms1.MEM (at base c) (stub c (SUC (LENGTH ps)) i)`
          by (ex_tac code_of_sub [`ws`] >> asm_rewrite_tac [] >> conj_tac >- metis_tac [words_out] >>
              qpat_x_assum `sub_at ws c (MAP enc (stub _ _ _))` mp_tac >> simp_tac std_ss [LENGTH]) >>
        `a64_st cx p s ms1 /\ ms1.REG 15w = n2w s.fuel - n2w (SUC (LENGTH ps))`
          by (qpat_x_assum `a64_rel _ _ _ ms1` (strip_assume_tac o REWRITE_RULE [a64_rel_def]) >>
              inst_mp st_vm [`s'` |-> `s with fuel := s.fuel - SUC (LENGTH (ps : num list))`, `ms` |-> `ms1`] >>
              impl_tac >- simp [] >> strip_tac >> asm_rewrite_tac [] >> conj_tac >- metis_tac [] >>
              rewrite_tac [state_accfupds, combinTheory.K_THM] >> irule wordsTheory.n2w_sub >> asm_rewrite_tac []) >>
        inst_mp stub_correct [`ms` |-> `ms1`, `n` |-> `SUC (LENGTH (ps : num list))`] >>
        impl_tac >- (asm_rewrite_tac [] >> fs []) >> strip_tac >>
        ex_tac post_hand_here [`ms1`, `ms'`] >> asm_rewrite_tac []) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac)
  >- ((* The operations are done. *)
      inst_mp step_ins [`f` |-> `s.fuel - SUC (LENGTH (ps : num list))`] >>
      impl_tac >- (asm_rewrite_tac [] >> fs []) >> strip_tac >>
      `words_at ms1.MEM base ws` by metis_tac [words_out] >>
      Cases_on `ps = []`
      >- (fs [] >>
          `code_at ms1.MEM (at base (h + LENGTH ic)) (exit_code nr loc (lk i) p.code_len (h + LENGTH ic) c (SND (tr_instr i ins)))`
            by metis_tac [code_of_sub] >>
          inst_mp exit_correct [`ms` |-> `ms1`, `h` |-> `h + LENGTH (ic : instruction list)`, `lk` |-> `lk (i : num)`] >>
          impl_tac >- (asm_rewrite_tac [] >> rpt strip_tac >> fs []) >>
          `s1 with fuel := s.fuel - 1 = s1` by simp [state_component_equality] >>
          disch_then (qx_choose_then `ms2` strip_assume_tac)
          >- (rewrite_tac [path_post_def] >>
              qexistsl_tac [`1`, `nexit_eval p s1 (SND (tr_instr i ins))`, `ms2`] >> asm_simp_tac std_ss [run_1] >>
              chain_tac rtc_trans [out_same, out_trans])
          >> `s1 = s with fuel := s.fuel - 1` by fs [tr_instr_def, nops_eval_def] >>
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
      first_x_assum (qspecl_then [`h + LENGTH ic`, `c + 4`, `s2`, `ms1`] mp_tac) >>
      impl_tac >- (asm_rewrite_tac [] >> fs [] >>
                   qpat_x_assum `sub_at ws (c + _) _` mp_tac >>
                   simp [stub_def, refund_code_def, li2_len, goto_len] >> rpt strip_tac >> fs [arithmeticTheory.MULT_SUC]) >>
      rewrite_tac [path_post_def] >> strip_tac >>
      qexistsl_tac [`SUC j`, `s'`, `ms'`] >> asm_rewrite_tac [run_def] >> asm_simp_tac std_ss [LET_THM] >>
      chain_tac rtc_trans [out_trans])
  >> first_x_assum match_mp_tac >> qexists_tac `ms1` >> asm_rewrite_tac []
QED

(* ---- A block ---- *)

(* The block at any position h, so that it can follow other code. *)
Theorem block_at_correct:
  s.stat = Running /\ s.pc < p.code_len /\ a64_rel cx p s ms /\ ms.PC = at base h /\
  words_at ms.MEM base ws /\ code_safe cx p base ws /\ low_base base /\
  sub_at ws h (MAP enc (block nr loc lk cov p h s.pc)) /\
  LENGTH (block nr (K 0) lk cov p 0 s.pc) < 2 ** 18 /\ h + LENGTH (block nr (K 0) lk cov p 0 s.pc) < 2 ** 25 /\
  p.code_len < 2 ** 25 /\ (!i. i < p.code_len ==> loc i < 2 ** 25) /\
  (nr ==> h + LENGTH (block nr (K 0) lk cov p 0 s.pc) < 2 ** 18 /\ !i. i < p.code_len ==> loc i < 2 ** 18) ==>
  path_post fo host cx p base loc s w ms T
Proof
  strip_tac >> qabbrev_tac `ps = path p (MIN (cov s.pc) 4095) s.pc` >>
  `LENGTH (block nr loc lk cov p h s.pc) = LENGTH (block nr (K 0) lk cov p 0 s.pc)` by metis_tac [block_len] >>
  `code_at ms.MEM (at base h) (block nr loc lk cov p h s.pc)` by metis_tac [code_of_sub] >>
  Cases_on `ps = []`
  >- (`block nr loc lk cov p h s.pc = li2_code 17w (n2w s.pc) ++ goto_at (h + 2) p_step` by simp [block_def] >> fs [] >>
      mp_tac to_step >> impl_tac >- (asm_rewrite_tac [] >> fs [li2_len, goto_len]) >> strip_tac >>
      ex_tac post_hand_here [`ms`, `ms'`] >> simp [out_def]) >>
  qabbrev_tac `c = h + 2 + LENGTH (body nr loc lk p 0 0 ps)` >>
  `block nr loc lk cov p h s.pc = charge_code (LENGTH ps) (n2w (c - (h + 1))) ++ body nr loc lk p (h + 2) c ps ++ stubs c ps`
    by simp [block_def] >>
  `LENGTH (body nr loc lk p (h + 2) c ps) = LENGTH (body nr loc lk p 0 0 ps)` by metis_tac [body_len] >>
  `LENGTH (charge_code (LENGTH ps) (n2w (c - (h + 1)))) = 2` by simp [charge_code_def] >>
  `LENGTH (block nr (K 0) lk cov p 0 s.pc) = 2 + LENGTH (body nr loc lk p 0 0 ps) + 4 * LENGTH ps`
    by (qpat_x_assum `LENGTH (block nr loc _ _ _ _ _) = _` (assume_tac o SYM) >> asm_rewrite_tac [LENGTH_APPEND, stubs_len]) >>
  `h + 2 + LENGTH (body nr loc lk p 0 0 ps) = c` by simp [Abbr `c`] >>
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
    by (`h + (LENGTH (charge_code (LENGTH ps) (n2w (c - (h + 1)))) + LENGTH (body nr loc lk p (h + 2) c ps)) = c` by decide_tac >>
        qpat_x_assum `sub_at ws _ (MAP enc (stubs _ _))` mp_tac >> pop_assum (fn th => rewrite_tac [th])) >>
  `sub_at ws (h + 2) (MAP enc (body nr loc lk p (h + 2) c ps))`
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
      ex_tac post_hand_here [`ms1`, `ms'`] >> asm_rewrite_tac [] >> metis_tac [out_same]) >>
  `mid cx p (LENGTH ps) s ms1`
    by (rewrite_tac [mid_def] >> asm_rewrite_tac [] >> conj_tac >- (irule charge_done >> asm_rewrite_tac []) >> decide_tac) >>
  mp_tac (Q.SPECL [`ps`, `h + 2`, `c`, `s`, `ms1`] body_correct) >>
  impl_tac >- (asm_rewrite_tac [] >> rpt strip_tac >> fs []) >>
  rewrite_tac [path_post_def] >> strip_tac >> qexistsl_tac [`j`, `s'`, `ms'`] >> asm_rewrite_tac [] >>
  chain_tac rtc_trans [out_same, out_trans]
QED

(* From the start of the block of the state's pc: on to the code for another pc after at least one step, or to the hand-over, after any
   number of steps, none included. *)
Theorem block_correct:
  s.stat = Running /\ s.pc < p.code_len /\ a64_rel cx p s ms /\ ms.PC = at base (loc s.pc) /\
  words_at ms.MEM base ws /\ code_safe cx p base ws /\ low_base base /\
  sub_at ws (loc s.pc) (MAP enc (block nr loc lk cov p (loc s.pc) s.pc)) /\
  LENGTH (block nr (K 0) lk cov p 0 s.pc) < 2 ** 18 /\ loc s.pc + LENGTH (block nr (K 0) lk cov p 0 s.pc) < 2 ** 25 /\
  p.code_len < 2 ** 25 /\ (!i. i < p.code_len ==> loc i < 2 ** 25) /\
  (nr ==> loc s.pc + LENGTH (block nr (K 0) lk cov p 0 s.pc) < 2 ** 18 /\ !i. i < p.code_len ==> loc i < 2 ** 18) ==>
  path_post fo host cx p base loc s w ms T
Proof
  MATCH_ACCEPT_TAC block_at_correct
QED
