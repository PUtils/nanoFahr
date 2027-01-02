(* The NTL backend for 32-bit ARM (docs/design/translator-armv6k.md): a block of code for each pc, and what it does.

   The block at pc i covers a path of instructions, i and then the target of each exit that has only one, fall-through, jmp and jal
   alike, up to a bound chosen per pc and at most 255 (the charge's immediate). The whole path's fuel is charged at once. Each
   instruction has a hand-over of its own after the block, which gives back the fuel from that instruction on, puts its pc in r0 and
   goes to the shared code that calls vm_step. A path of no instruction at all is a block that only hands over.

   block_correct holds for any choice of bounds, so whatever chooses them is not in the proof. *)
Theory arm32Block
Ancestors
  list rich_list machine theorems ntl arm32Step arm32Ops arm32Check arm32Mem arm32Exit arm32Ins
Libs
  wordsLib blastLib arm32ChainLib

val _ = augment_srw_ss [rewrites [combinTheory.APPLY_UPDATE_THM]];

Theorem rtc_trans[local]:
  RTC arm32_next x y /\ RTC arm32_next y z ==> RTC arm32_next x z
Proof
  metis_tac [relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]
QED

(* ---- One step at a time, as in arm32Exit ---- *)

val upd = SIMP_TAC (std_ss ++ simpLib.type_ssfrag ``:RName``)
  [armTheory.arm_state_accfupds, armTheory.PSR_accfupds, combinTheory.K_THM, combinTheory.APPLY_UPDATE_THM];

fun step lem (asl, g) =
  let val count_conv = QUANT_CONV (LAND_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.num_CONV))))
      val al = [arm32_ok_def, aligned4, aligned_add, aligned_lits]
      fun go (asl, g) =
        let val X = rand (find_term (fn t => is_comb t andalso is_const (rator t) andalso
                                             fst (dest_const (rator t)) = "NextStateARM") g) in
          (mp_tac (lem X) >> impl_tac
           >- (rpt conj_tac >> ((fs al >> NO_TAC) ORELSE (fs (COND_RAND :: al) >> NO_TAC))) >>
           strip_tac >> asm_simp_tac (srw_ss()) []) (asl, g)
        end
  in (TRY (CONV_TAC count_conv) >>
      rewrite_tac [arithmeticTheory.NRC, arm32_next_def] >> simp_tac bool_ss [PULL_EXISTS] >> go) (asl, g) end;

fun at th = fn X => SPEC X th;

fun at_rel_k k = SIMP_RULE std_ss [] (Q.SPEC [QUOTE (Int.toString k)] at_rel);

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
  `at base k + 4w = at base (k + 1)` by (mp_tac (Q.INST [`h` |-> `k`, `k` |-> `1`] at_add) >> simp []) >>
  asm_rewrite_tac [] >> first_x_assum irule >> asm_rewrite_tac [] >>
  `sub_at ws k ([enc i] ++ MAP enc is)` by simp [] >> drule sub_split >> simp []
QED

(* ---- Positions in the shared code ---- *)

(* Where the code that calls vm_step starts, with a pc in r0, and the jump through the table, with a pc below the code's length in
   r0. arm32RunScript.sml has both. *)
Definition p_step_def:
  p_step = 14n
End

Definition p_jump_def:
  p_jump = 60n
End

(* ---- Exits ---- *)

(* jr: the test against the code's length, which hands over at or above it, and else b to the shared table with the pc in r0. *)
Definition exit_code_def:
  exit_code loc n h c x =
    case x of
    | XGoto t pc => goto_code h (loc t)
    | XBranch a t1 t2 pc => branch_code a h (loc t1) (loc t2)
    | XJump a pc => jtest_code a n h c ++ goto_code (h + 8) p_jump
    | _ => []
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
  body loc p h c [] = [] /\
  body loc p h c (i :: ps) =
    let ins = THE (fetch p i) in
    let ic = ins_code h c i ins in
      ic ++ (if ps = [] then exit_code loc p.code_len (h + LENGTH ic) c (SND (tr_instr i ins))
             else body loc p (h + LENGTH ic) (c + 7) ps)
End

(* A pc into r0: mov and three orr, a byte each. *)
Definition li0_code_def:
  li0_code (v : word32) =
    [(14w : word4, Data (Move (F, F, 0w, w2w ((7 >< 0) v : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, 0w, 0w, 0xC00w || w2w ((15 >< 8) v : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, 0w, 0w, 0x800w || w2w ((23 >< 16) v : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, 0w, 0w, 0x400w || w2w ((31 >< 24) v : word8))))]
End

(* The hand-over at pc i, n of the block's charge to give back. *)
Definition stub_def:
  stub c n i = refund_code n ++ li0_code (n2w i) ++ goto_code (c + 6) p_step
End

Definition stubs_def:
  stubs c [] = [] /\
  stubs c (i :: ps) = stub c (LENGTH (i :: ps)) i ++ stubs (c + 7) ps
End

Definition block_def:
  block loc cov p h i =
    let ps = path p (MIN (cov i) 255) i in
      if ps = [] then li0_code (n2w i) ++ goto_code (h + 4) p_step
      else let c = h + 3 + LENGTH (body loc p 0 0 ps) in
             charge_code (LENGTH ps) (rel24 (h + 2) c) ++ body loc p (h + 3) c ps ++ stubs c ps
End

(* ---- Lengths do not depend on where the code is ---- *)

Theorem align_len[local]:
  LENGTH (align_code wd w) = if wd = W8 then 0 else 2
Proof
  Cases_on `wd` >> simp [align_code_def]
QED

Theorem ins_len[local]:
  LENGTH (ins_code h c i ins) = LENGTH (ins_code 0 0 i ins)
Proof
  Cases_on `ins` >> simp [ins_code_def, guard_at_def, check_code_def, align_len]
QED

Theorem goto_len:
  LENGTH (goto_code h t) = 1
Proof
  simp [goto_code_def]
QED

Theorem li0_len:
  LENGTH (li0_code v) = 4
Proof
  simp [li0_code_def]
QED

Theorem exit_len[local]:
  LENGTH (exit_code loc n h c x) = LENGTH (exit_code (K 0) n 0 0 x)
Proof
  Cases_on `x` >> simp [exit_code_def, goto_code_def, branch_code_def, jtest_code_def]
QED

Theorem body_len:
  !ps h c h' c' loc'. LENGTH (body loc p h c ps) = LENGTH (body loc' p h' c' ps)
Proof
  `!i ins h c h' c'. LENGTH (ins_code h c i ins) = LENGTH (ins_code h' c' i ins)` by metis_tac [ins_len] >>
  `!x n h c h' c' loc loc'. LENGTH (exit_code loc n h c x) = LENGTH (exit_code loc' n h' c' x)` by metis_tac [exit_len] >>
  Induct >> rw [body_def] >> metis_tac []
QED

Theorem stubs_len:
  !ps c. LENGTH (stubs c ps) = 7 * LENGTH ps
Proof
  Induct >> simp [stubs_def, stub_def, refund_code_def, li0_len, goto_len, arithmeticTheory.MULT_SUC]
QED

Theorem block_len:
  LENGTH (block loc cov p h i) = LENGTH (block (K 0) cov p 0 i)
Proof
  rw [block_def, li0_len, goto_len, charge_code_def, stubs_len] >> metis_tac [body_len]
QED

(* ---- The path runs on: each instruction is translated, and each but the last goes to the next ---- *)

Definition chain_def:
  chain p [] = T /\
  chain p (i :: ps) =
    (i < p.code_len /\ (?ins. fetch p i = SOME ins /\ ok_ins p.code_len i ins /\
       (ps <> [] ==> ?pc. SND (tr_instr i ins) = XGoto (HD ps) pc)) /\ chain p ps)
End

Theorem path_hd[local]:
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
  s'.regs = s.regs /\ s'.mem = s.mem /\ s'.fuel = s.fuel ==> (arm32_rel cx p s' ms <=> arm32_rel cx p s ms)
Proof
  strip_tac >> rewrite_tac [arm32_rel_def] >> imp_res_tac st_vm >> asm_rewrite_tac []
QED

(* The operations do not read the fuel, so they may run with any. *)
Theorem ops_fuel[local]:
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

(* At the code of the state's own pc, or at the jump through the table with the pc in r0; or at the hand-over with it in r0. *)
Definition arrive_def:
  arrive cx p base loc s ms <=>
    arm32_rel cx p s ms /\ s.stat = Running /\ s.pc < p.code_len /\
    (ms.REG RName_PC = at base (loc s.pc) \/ (ms.REG RName_PC = at base p_jump /\ ms.REG RName_0usr = n2w s.pc))
End

Definition hand_def:
  hand cx p base s ms <=>
    arm32_rel cx p s ms /\ s.stat = Running /\ ms.REG RName_PC = at base p_step /\ ms.REG RName_0usr = n2w s.pc
End

Theorem li0_correct:
  arm32_st cx p s ms /\ code_at ms.MEM (ms.REG RName_PC) (li0_code v) ==>
  ?ms'. NRC arm32_next 4 ms ms' /\ arm32_st cx p s ms' /\ ms'.MEM = ms.MEM /\ fuel_of ms' = fuel_of ms /\
        ms'.REG RName_0usr = v /\ ms'.REG RName_PC = ms.REG RName_PC + 16w
Proof
  rewrite_tac [li0_code_def, code_at_def] >> strip_tac >> `arm32_ok ms` by fs [arm32_st_def] >>
  map_every step [at (Q.INST [`b` |-> `(7 >< 0) (v : word32)`] step_mov0_b), at (Q.INST [`b` |-> `(15 >< 8) (v : word32)`] step_orr0_b8),
                  at (Q.INST [`b` |-> `(23 >< 16) (v : word32)`] step_orr0_b16),
                  at (Q.INST [`b` |-> `(31 >< 24) (v : word32)`] step_orr0_b24)] >>
  rpt conj_tac >> upd
  >- (qpat_x_assum `arm32_st _ _ _ _` (fn th => match_mp_tac (MATCH_MP st_frame' th)) >> upd >>
      fs [arm32_ok_def, scratch_def, aligned4, aligned_add, aligned_lits] >> rw [])
  >- (rewrite_tac [fuel_of_def] >> upd)
  >- (rpt (pop_assum kall_tac) >> BBLAST_TAC)
  >> simp [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]
QED

(* The shared end of every hand-over. *)
Theorem to_step[local]:
  arm32_rel cx p s ms /\ s.stat = Running /\ ms.REG RName_PC = at base h /\ h + 4 < 4194304 /\
  code_at ms.MEM (ms.REG RName_PC) (li0_code (n2w s.pc) ++ goto_code (h + 4) p_step) ==>
  ?ms'. RTC arm32_next ms ms' /\ ms'.MEM = ms.MEM /\ hand cx p base s ms'
Proof
  rewrite_tac [code_at_append, li0_len] >> strip_tac >> `arm32_st cx p s ms` by fs [arm32_rel_def] >>
  drule_all li0_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.REG RName_PC = at base (h + 4)` by (asm_rewrite_tac [GSYM at_add] >> simp []) >>
  `code_at ms1.MEM (ms1.REG RName_PC) (goto_code (h + 4) p_step)`
    by (qpat_x_assum `code_at _ _ (goto_code _ _)` mp_tac >> asm_rewrite_tac [at_add]) >>
  inst_mp goto_correct [`ms` |-> `ms1`, `h` |-> `h + 4`, `t` |-> `p_step`] >>
  impl_tac >- (asm_rewrite_tac [] >> simp [p_step_def]) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >> imp_res_tac arithmeticTheory.NRC_RTC >>
  qexists_tac `ms2` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >- asm_rewrite_tac []
  >> fs [hand_def, arm32_rel_def]
QED

Theorem stub_correct:
  arm32_st cx p s ms /\ fuel_of ms = n2w s.fuel - n2w n /\ s.fuel < dimword (:64) /\ n < 256 /\ s.stat = Running /\
  ms.REG RName_PC = at base c /\ c + 6 < 4194304 /\ code_at ms.MEM (ms.REG RName_PC) (stub c n s.pc) ==>
  ?ms'. RTC arm32_next ms ms' /\ ms'.MEM = ms.MEM /\ hand cx p base s ms'
Proof
  rewrite_tac [stub_def, GSYM APPEND_ASSOC] >> once_rewrite_tac [code_at_append] >> strip_tac >>
  `LENGTH (refund_code n) = 2` by simp [refund_code_def] >>
  mp_tac (Q.SPEC `ms` refund_correct) >> impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >> imp_res_tac arithmeticTheory.NRC_RTC >>
  `ms1.REG RName_PC = at base (c + 2)` by (asm_rewrite_tac [GSYM at_add] >> simp []) >>
  inst_mp to_step [`ms` |-> `ms1`, `h` |-> `c + 2`] >>
  impl_tac >- (asm_rewrite_tac [] >> `c + 2 + 4 = c + 6 /\ c + 2 + 4 < 4194304` by decide_tac >> asm_rewrite_tac [] >>
               qpat_x_assum `code_at _ _ (li0_code _ ++ _)` mp_tac >> asm_rewrite_tac [at_add]) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >> asm_rewrite_tac [] >>
  irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac []
QED

(* ---- The exits ---- *)

Theorem lo_n2w[local]:
  !v : word64. ((31 >< 0) v : word32) = n2w (w2n v)
Proof
  gen_tac >> `((31 >< 0) v : word32) = w2w v` by BBLAST_TAC >> asm_rewrite_tac [wordsTheory.w2w_def]
QED

Theorem branch_len[local]:
  LENGTH (branch_code a h t1 t2) = 4
Proof
  simp [branch_code_def]
QED

Theorem jtest_len[local]:
  LENGTH (jtest_code a n h c) = 8
Proof
  simp [jtest_code_def]
QED

(* The exit of the last instruction of a path: s1 is the state its operations leave. A jr that hands over finds the state the jr
   itself started from. *)
Theorem exit_correct[local]:
  ok_ins p.code_len i ins /\ arm32_rel cx p s1 ms /\ s1.stat = Running /\ ms.REG RName_PC = at base h /\
  h + LENGTH (exit_code loc p.code_len h c (SND (tr_instr i ins))) <= c /\ c < 4194304 /\
  p.code_len < 4194304 /\ (!i. i < p.code_len ==> loc i < 4194304) /\
  code_at ms.MEM (ms.REG RName_PC) (exit_code loc p.code_len h c (SND (tr_instr i ins))) ==>
  ?ms'. RTC arm32_next ms ms' /\ ms'.MEM = ms.MEM /\
        (arrive cx p base loc (nexit_eval p s1 (SND (tr_instr i ins))) ms' \/
         (?a. ins = Jr a) /\ arm32_rel cx p s1 ms' /\ ms'.REG RName_PC = at base c)
Proof
  strip_tac >> `arm32_st cx p s1 ms` by fs [arm32_rel_def] >>
  `(?t pc. SND (tr_instr i ins) = XGoto t pc /\ t < p.code_len) \/
   (?a t1 t2 pc. SND (tr_instr i ins) = XBranch a t1 t2 pc /\ a < 16 /\ t1 < p.code_len /\ t2 < p.code_len) \/
   (?a pc. SND (tr_instr i ins) = XJump a pc /\ a < 16 /\ ins = Jr a)`
    by (Cases_on `ins` >> fs [ok_ins_def, tr_instr_def])
  >- (fs [exit_code_def, goto_len] >>
      inst_mp goto_correct [`s` |-> `s1`, `t` |-> `loc (t : num)`] >> impl_tac >- fs [] >> strip_tac >>
      imp_res_tac arithmeticTheory.NRC_RTC >>
      qexists_tac `ms'` >> asm_rewrite_tac [] >> disj1_tac >> `arm32_rel cx p s1 ms'` by fs [arm32_rel_def] >>
      fs [arrive_def, nexit_eval_def, jump_def] >>
      inst_mp rel_vm [`s'` |-> `s1 with <| pc := t; stat := Running |>`, `s` |-> `s1`, `ms` |-> `ms'`] >> simp [])
  >- (fs [exit_code_def, branch_len] >>
      inst_mp branch_correct [`s` |-> `s1`, `t1` |-> `loc (t1 : num)`, `t2` |-> `loc (t2 : num)`] >>
      impl_tac >- fs [] >> strip_tac >>
      qexists_tac `ms'` >> asm_rewrite_tac [] >> disj1_tac >>
      `arm32_rel cx p s1 ms'` by fs [arm32_rel_def] >>
      qabbrev_tac `t = if s1.regs a = 0w then t2 else t1` >>
      `t < p.code_len /\ ms'.REG RName_PC = at base (loc t)` by (qunabbrev_tac `t` >> rw [] >> fs []) >>
      asm_simp_tac (srw_ss()) [arrive_def, nexit_eval_def, jump_def] >>
      inst_mp rel_vm [`s'` |-> `s1 with <| pc := t; stat := Running |>`, `s` |-> `s1`, `ms` |-> `ms'`] >> simp [])
  >> fs [exit_code_def, jtest_len, goto_len] >>
  qpat_x_assum `code_at _ _ (_ ++ _)` (strip_assume_tac o REWRITE_RULE [code_at_append]) >>
  inst_mp jtest_correct [`s` |-> `s1`, `n` |-> `p.code_len`] >> impl_tac >- fs [] >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >> imp_res_tac arithmeticTheory.NRC_RTC >>
  Cases_on `w2n (s1.regs a) < p.code_len`
  >- (`ms1.REG RName_PC = at base (h + 8)` by (qpat_x_assum `ms1.REG RName_PC = _` mp_tac >> asm_rewrite_tac []) >>
      `code_at ms1.MEM (ms1.REG RName_PC) (goto_code (h + 8) p_jump)`
        by (qpat_x_assum `code_at _ (_ + _) (goto_code _ _)` mp_tac >> asm_rewrite_tac [jtest_len, at_add]) >>
      inst_mp goto_correct [`ms` |-> `ms1`, `s` |-> `s1`, `h` |-> `h + 8`, `t` |-> `p_jump`] >>
      impl_tac >- (asm_rewrite_tac [] >> fs [p_jump_def]) >>
      disch_then (qx_choose_then `ms2` strip_assume_tac) >> imp_res_tac arithmeticTheory.NRC_RTC >>
      qexists_tac `ms2` >> rpt conj_tac
      >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- fs [] >>
      disj1_tac >> `arm32_rel cx p s1 ms2` by fs [arm32_rel_def] >>
      `arm32_rel cx p (s1 with <| pc := w2n (s1.regs a); stat := Running |>) ms2`
        by (inst_mp rel_vm [`s'` |-> `s1 with <| pc := w2n (s1.regs a); stat := Running |>`, `s` |-> `s1`, `ms` |-> `ms2`] >>
            simp []) >>
      fs [arrive_def, nexit_eval_def, jump_def, lo_n2w]) >>
  qexists_tac `ms1` >> fs [arm32_rel_def]
QED

(* ---- A path ---- *)

(* The state half way along a path: the machine's, but for the fuel of the k instructions still to come, taken off already. *)
Definition mid_def:
  mid cx p k s ms <=> arm32_rel cx p (s with fuel := s.fuel - k) ms /\ k <= s.fuel /\ s.fuel < dimword (:64)
End

(* Memory that keeps the code is memory that differs inside the instance's memory and the register block only. *)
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
    ?j s' ms'. RTC arm32_next ms ms' /\ out cx p ms ms' /\ run fo host j p s w = (s', w) /\
               ((strict ==> 0 < j) /\ arrive cx p base loc s' ms' \/ hand cx p base s' ms')
End

Theorem run_1[local]:
  run fo host 1 p s w = step fo host p s w
Proof
  rewrite_tac [arithmeticTheory.ONE, run_def] >> Cases_on `step fo host p s w` >> simp [run_def]
QED

Theorem post_hand_here[local]:
  RTC arm32_next ms ms1 /\ out cx p ms ms1 /\ RTC arm32_next ms1 ms2 /\ ms2.MEM = ms1.MEM /\ hand cx p base s ms2 ==>
  path_post fo host cx p base loc s w ms b
Proof
  rw [path_post_def] >> qexistsl_tac [`0`, `s`, `ms2`] >> simp [run_def] >> conj_tac >- chain_tac rtc_trans [] >>
  metis_tac [out_same, out_trans]
QED

Theorem body_correct[local]:
  !ps h c s ms.
    ps <> [] /\ chain p ps /\ s.stat = Running /\ s.pc = HD ps /\ LENGTH ps < 256 /\ mid cx p (LENGTH ps) s ms /\
    ms.REG RName_PC = at base h /\ words_at ms.MEM base ws /\ code_safe cx p base ws /\ aligned 3 cx.cx_m /\
    sub_at ws h (MAP enc (body loc p h c ps)) /\ sub_at ws c (MAP enc (stubs c ps)) /\
    h + LENGTH (body loc p h c ps) <= c /\ c + 7 * LENGTH ps < 4194304 /\
    p.code_len < 4194304 /\ (!i. i < p.code_len ==> loc i < 4194304) ==>
    path_post fo host cx p base loc s w ms T
Proof
  Induct >- simp [] >> rpt strip_tac >> rename1 `i :: ps` >> rename1 `ms.REG RName_PC = at base h` >>
  fs [chain_def] >>
  qpat_x_assum `sub_at ws h _` mp_tac >> qpat_x_assum `sub_at ws c _` mp_tac >> qpat_x_assum `h + _ <= c` mp_tac >>
  simp_tac std_ss [body_def, stubs_def, LET_THM] >> asm_simp_tac std_ss [MAP_APPEND, LENGTH_APPEND] >> rpt strip_tac >>
  imp_res_tac sub_split >> qabbrev_tac `ic = ins_code h c i ins` >>
  `code_at ms.MEM (at base h) ic` by metis_tac [code_of_sub] >>
  qpat_x_assum `mid _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [mid_def]) >>
  inst_mp ins_correct [`n` |-> `p.code_len`, `s` |-> `s with fuel := s.fuel - SUC (LENGTH (ps : num list))`] >>
  impl_tac >- (asm_rewrite_tac [] >> fs []) >>
  rewrite_tac [ins_post_def] >> asm_rewrite_tac [] >>
  (* The hand-over of instruction i, from any state that still holds s. *)
  `!ms1. RTC arm32_next ms ms1 /\ out cx p ms ms1 /\ arm32_rel cx p (s with fuel := s.fuel - SUC (LENGTH ps)) ms1 /\
         ms1.REG RName_PC = at base c ==> path_post fo host cx p base loc s w ms T`
    by (rpt strip_tac >>
        `code_at ms1.MEM (at base c) (stub c (SUC (LENGTH ps)) i)`
          by (ex_tac code_of_sub [`ws`] >> asm_rewrite_tac [] >> conj_tac >- metis_tac [words_out] >>
              qpat_x_assum `sub_at ws c (MAP enc (stub _ _ _))` mp_tac >> simp_tac std_ss [LENGTH]) >>
        `arm32_st cx p s ms1 /\ fuel_of ms1 = n2w s.fuel - n2w (SUC (LENGTH ps))`
          by (qpat_x_assum `arm32_rel _ _ _ ms1` (strip_assume_tac o REWRITE_RULE [arm32_rel_def]) >>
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
          `code_at ms1.MEM (at base (h + LENGTH ic)) (exit_code loc p.code_len (h + LENGTH ic) c (SND (tr_instr i ins)))`
            by metis_tac [code_of_sub] >>
          inst_mp exit_correct [`ms` |-> `ms1`, `h` |-> `h + LENGTH ic`] >>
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
            qpat_x_assum `arm32_rel cx p s1 ms1` mp_tac >>
            match_mp_tac (DECIDE ``(a <=> b) ==> (b ==> a)``) >> irule rel_vm >> simp []) >>
      first_x_assum (qspecl_then [`h + LENGTH ic`, `c + 7`, `s2`, `ms1`] mp_tac) >>
      impl_tac >- (asm_rewrite_tac [] >> fs [] >>
                   qpat_x_assum `sub_at ws (c + _) _` mp_tac >>
                   simp [stub_def, refund_code_def, li0_len, goto_len] >> rpt strip_tac >> fs [arithmeticTheory.MULT_SUC]) >>
      rewrite_tac [path_post_def] >> strip_tac >>
      qexistsl_tac [`SUC j`, `s'`, `ms'`] >> asm_rewrite_tac [run_def] >> asm_simp_tac std_ss [LET_THM] >>
      chain_tac rtc_trans [out_trans])
  >> first_x_assum match_mp_tac >> qexists_tac `ms1` >> asm_rewrite_tac []
QED

(* ---- A block ---- *)

(* From the start of the block of the state's pc: on to the code for another pc after at least one step, or to the hand-over, after any
   number of steps, none included. *)
Theorem block_correct:
  s.stat = Running /\ s.pc < p.code_len /\ arm32_rel cx p s ms /\ ms.REG RName_PC = at base (loc s.pc) /\
  words_at ms.MEM base ws /\ code_safe cx p base ws /\ aligned 3 cx.cx_m /\
  sub_at ws (loc s.pc) (MAP enc (block loc cov p (loc s.pc) s.pc)) /\
  loc s.pc + LENGTH (block (K 0) cov p 0 s.pc) < 4194304 /\
  p.code_len < 4194304 /\ (!i. i < p.code_len ==> loc i < 4194304) ==>
  path_post fo host cx p base loc s w ms T
Proof
  strip_tac >> qabbrev_tac `h = loc s.pc` >> qabbrev_tac `ps = path p (MIN (cov s.pc) 255) s.pc` >>
  `LENGTH (block loc cov p h s.pc) = LENGTH (block (K 0) cov p 0 s.pc)` by metis_tac [block_len] >>
  `code_at ms.MEM (at base h) (block loc cov p h s.pc)` by metis_tac [code_of_sub] >>
  Cases_on `ps = []`
  >- (`block loc cov p h s.pc = li0_code (n2w s.pc) ++ goto_code (h + 4) p_step` by simp [block_def] >> fs [] >>
      mp_tac to_step >> impl_tac >- (asm_rewrite_tac [] >> fs [li0_len, goto_len]) >> strip_tac >>
      ex_tac post_hand_here [`ms`, `ms'`] >> simp [out_def]) >>
  qabbrev_tac `c = h + 3 + LENGTH (body loc p 0 0 ps)` >>
  `block loc cov p h s.pc = charge_code (LENGTH ps) (rel24 (h + 2) c) ++ body loc p (h + 3) c ps ++ stubs c ps`
    by simp [block_def] >>
  `LENGTH (body loc p (h + 3) c ps) = LENGTH (body loc p 0 0 ps)` by metis_tac [body_len] >>
  `LENGTH (charge_code (LENGTH ps) (rel24 (h + 2) c)) = 3` by simp [charge_code_def] >>
  `LENGTH (block (K 0) cov p 0 s.pc) = 3 + LENGTH (body loc p 0 0 ps) + 7 * LENGTH ps`
    by (qpat_x_assum `LENGTH (block loc _ _ _ _) = _` (assume_tac o SYM) >> asm_rewrite_tac [LENGTH_APPEND, stubs_len]) >>
  `h + 3 + LENGTH (body loc p 0 0 ps) = c` by simp [Abbr `c`] >>
  qpat_x_assum `sub_at _ _ _` mp_tac >> asm_rewrite_tac [MAP_APPEND] >> strip_tac >>
  drule sub_split >> strip_tac >> drule sub_split >> strip_tac >>
  fs [] >>
  `LENGTH ps < 256`
    by (`LENGTH ps <= MIN (cov s.pc) 255` by metis_tac [path_len] >> fs [arithmeticTheory.MIN_DEF] >>
        BasicProvers.EVERY_CASE_TAC >> decide_tac) >>
  `0 < LENGTH ps` by (Cases_on `ps` >> fs []) >>
  `chain p ps` by metis_tac [path_chain] >>
  `HD ps = s.pc` by metis_tac [path_hd] >>
  `code_at ms.MEM (ms.REG RName_PC) (charge_code (LENGTH ps) (rel24 (h + 2) c))` by metis_tac [code_of_sub] >>
  inst_mp (Q.SPEC `ms` charge_correct) [`n` |-> `LENGTH (ps : num list)`, `w` |-> `rel24 (h + 2) c`] >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >> imp_res_tac arithmeticTheory.NRC_RTC >>
  `s.fuel < dimword (:64)` by fs [arm32_rel_def] >>
  `h + 2 < 4194304 /\ c < 4194304 /\ c + 7 * LENGTH ps < 4194304` by decide_tac >>
  `at base h + (sw2sw (rel24 (h + 2) c) : word32) << 2 + 16w = at base c`
    by (mp_tac (Q.INST [`t` |-> `c`] (at_rel_k 2)) >> impl_tac >- decide_tac >> simp []) >>
  `at base h + 12w = at base (h + 3)` by (mp_tac (Q.INST [`k` |-> `3`] at_add) >> simp []) >>
  `ms1.REG RName_PC = if s.fuel < LENGTH ps then at base c else at base (h + 3)`
    by (qpat_x_assum `ms1.REG RName_PC = _` mp_tac >> asm_rewrite_tac []) >>
  `sub_at ws c (MAP enc (stubs c ps))`
    by (`h + (LENGTH (charge_code (LENGTH ps) (rel24 (h + 2) c)) + LENGTH (body loc p (h + 3) c ps)) = c` by decide_tac >>
        qpat_x_assum `sub_at ws _ (MAP enc (stubs _ _))` mp_tac >> pop_assum (fn th => rewrite_tac [th])) >>
  `sub_at ws (h + 3) (MAP enc (body loc p (h + 3) c ps))`
    by (qpat_x_assum `sub_at ws (h + LENGTH _) _` mp_tac >> asm_rewrite_tac []) >>
  Cases_on `s.fuel < LENGTH ps`
  >- (`?r. stubs c ps = stub c (LENGTH ps) s.pc ++ r`
        by (Cases_on `ps` >- fs [] >> qexists_tac `stubs (c + 7) t` >> fs [stubs_def]) >>
      `sub_at ws c (MAP enc (stub c (LENGTH ps) s.pc))`
        by (qpat_x_assum `sub_at ws c (MAP enc (stubs _ _))` mp_tac >> asm_rewrite_tac [MAP_APPEND] >> strip_tac >>
            drule sub_split >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
      `code_at ms.MEM (at base c) (stub c (LENGTH ps) s.pc)` by metis_tac [code_of_sub] >>
      `ms1.REG RName_PC = at base c` by (qpat_x_assum `ms1.REG RName_PC = if _ then at base c else _` mp_tac >> asm_rewrite_tac []) >>
      rpt (qpat_x_assum `ms1.REG RName_PC = if _ then _ else _` kall_tac) >>
      inst_mp stub_correct [`ms` |-> `ms1`, `n` |-> `LENGTH (ps : num list)`] >>
      impl_tac >- (asm_rewrite_tac [] >> fs []) >> strip_tac >>
      ex_tac post_hand_here [`ms1`, `ms'`] >> asm_rewrite_tac [] >> metis_tac [out_same]) >>
  `ms1.REG RName_PC = at base (h + 3)` by (qpat_x_assum `ms1.REG RName_PC = if _ then _ else _` mp_tac >> asm_rewrite_tac []) >>
  `mid cx p (LENGTH ps) s ms1`
    by (rewrite_tac [mid_def] >> asm_rewrite_tac [] >> conj_tac >- (irule charge_done >> asm_rewrite_tac []) >> decide_tac) >>
  mp_tac (Q.SPECL [`ps`, `h + 3`, `c`, `s`, `ms1`] body_correct) >>
  impl_tac >- (asm_rewrite_tac [] >> rpt strip_tac >> fs []) >>
  rewrite_tac [path_post_def] >> strip_tac >> qexistsl_tac [`j`, `s'`, `ms'`] >> asm_rewrite_tac [] >>
  chain_tac rtc_trans [out_same, out_trans]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("block_correct", block_correct), ("stub_correct", stub_correct), ("li0_correct", li0_correct)];
