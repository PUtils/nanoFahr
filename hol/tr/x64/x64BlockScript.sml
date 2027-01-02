(* Backend B on x86-64 (docs/design/translator.md): a block of code for each pc, and what it does.

   As on Arm64: the block at pc i covers a path of instructions, i and then the target of each exit that has only one, as far as a
   bound chosen per pc; the whole path's fuel is charged at once; each instruction has a hand-over of its own after the block, which
   gives back the fuel from that instruction on, puts the pc in rax and goes to the shared code that calls vm_step. Positions count
   bytes. Every branch is the 32-bit form, so a block's length does not depend on where it is or where it goes; a jr checks its pc
   and goes through the table.

   block_correct holds for any choice of bounds and of places (vloc), so whatever chooses them is not in the proof. *)
Theory x64Block
Ancestors
  list rich_list machine ntl x64_step x64Step x64Ops x64Check x64Ins
Libs
  wordsLib blastLib x64ChainLib

(* decide_tac, with powers of two worked out first. *)
val dtac = CONV_TAC (DEPTH_CONV reduceLib.EXP_CONV) >> RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV reduceLib.EXP_CONV)) >>
           decide_tac;

(* ---- Code in memory, as bytes from base ---- *)

Theorem bytes_el:
  !bs a. bytes_at m a bs <=> !i. i < LENGTH bs ==> m (a + n2w i) = EL i bs
Proof
  Induct >> simp [bytes_at_def] >> rpt gen_tac >> eq_tac >> rpt strip_tac
  >- (Cases_on `i` >> fs [] >> first_x_assum (qspec_then `n` mp_tac) >> simp [wordsTheory.n2w_SUC] >>
      rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC] >> metis_tac [wordsTheory.WORD_ADD_COMM])
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp [])
  >> rpt strip_tac >> first_x_assum (qspec_then `SUC i` mp_tac) >> simp [wordsTheory.n2w_SUC] >>
  rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC] >> metis_tac [wordsTheory.WORD_ADD_COMM]
QED

(* xs is the part of bs from position h. *)
Definition sub_at_def:
  sub_at bs (h : num) xs <=> ?u v. bs = u ++ xs ++ v /\ LENGTH u = h
End

Theorem sub_split:
  sub_at bs h (xs ++ ys) ==> sub_at bs h xs /\ sub_at bs (h + LENGTH xs) ys
Proof
  rw [sub_at_def]
  >- (qexistsl_tac [`u`, `ys ++ v`] >> simp [])
  >> qexistsl_tac [`u ++ xs`, `v`] >> simp []
QED

Theorem code_of_sub:
  bytes_at m base bs /\ sub_at bs h xs ==> bytes_at m (at base h) xs
Proof
  rw [sub_at_def] >> fs [bytes_at_append, at_def]
QED

(* Memory that keeps the code: the code is outside the instance's memory and the slots. *)
Definition code_safe_def:
  code_safe cx p base bs <=> !j. j < LENGTH bs ==> ~mine cx p (base + n2w j)
End

Theorem bytes_out:
  bytes_at ms.MEM base bs /\ code_safe cx p base bs /\ out cx p ms ms' ==> bytes_at ms'.MEM base bs
Proof
  rw [bytes_el, code_safe_def, out_def]
QED

(* ---- Positions in the shared code ---- *)

(* Where the code that calls vm_step starts, with a pc in rax, and the jump through the table. x64RunScript.sml has both. *)
Definition p_step_def:
  p_step = 132n
End

Definition p_jump_def:
  p_jump = 137n
End

(* ---- Exits ---- *)

Definition goto_at_def:
  goto_at h t = jcc Z_ALWAYS (rel (h + 5) t)
End

Definition movi_def:
  movi (i : num) = Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RAX, sw2sw (n2w i : word32)))
End

Theorem movi_n_len:
  LENGTH (encode (movi i)) = 10
Proof
  rewrite_tac [movi_def, movi_len]
QED

Definition cmpi_def:
  cmpi (n : num) = Zbinop (Zcmp, Z64, Zrm_i (Zr RAX, sw2sw (n2w n : word32)))
End

(* jr: the pc into rax; when it is below n, through the table with it in rax, else to the hand-over at c. *)
Definition jr_code_def:
  jr_code vloc n h c a =
    let tc = enc_all [ld RAX (vloc a); cmpi n] in
      tc ++ jcc Z_NB (rel (h + LENGTH tc + 6) c) ++ goto_at (h + LENGTH tc + 6) p_jump
End

Definition exit_code_def:
  exit_code vloc loc n h c x =
    case x of
    | XGoto t pc => goto_at h (loc t)
    | XBranch a t1 t2 pc =>
        branch_code vloc a (rel (h + LENGTH (test_code vloc a) + 6) (loc t1)) (rel (h + LENGTH (test_code vloc a) + 11) (loc t2))
    | XJump a pc => jr_code vloc n h c a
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

(* The hand-over at pc i, n of the block's charge to give back: the pc goes in rax. *)
Definition stub_def:
  stub c n i = refund_code n ++ encode (movi i) ++ goto_at (c + LENGTH (refund_code n) + LENGTH (encode (movi i))) p_step
End

Definition stubs_def:
  stubs c [] = [] /\
  stubs c (i :: ps) = stub c (SUC (LENGTH ps)) i ++ stubs (c + LENGTH (stub c (SUC (LENGTH ps)) i)) ps
End

Definition body_def:
  body vloc loc p h c [] = [] /\
  body vloc loc p h c (i :: ps) =
    let ins = THE (fetch p i) in
    let ic = ins_code vloc h c i ins in
      ic ++ (if ps = [] then exit_code vloc loc p.code_len (h + LENGTH ic) c (SND (tr_instr i ins))
             else body vloc loc p (h + LENGTH ic) (c + LENGTH (stub c (SUC (LENGTH ps)) i)) ps)
End

Definition block_def:
  block vloc loc cov p h i =
    let ps = path p (MIN (cov i) 4095) i in
      if ps = [] then encode (movi i) ++ goto_at (h + LENGTH (encode (movi i))) p_step
      else let lc = LENGTH (charge_code (LENGTH ps) 0w) in
           let c = h + lc + LENGTH (body vloc loc p 0 0 ps) in
             charge_code (LENGTH ps) (rel (h + lc) c) ++ body vloc loc p (h + lc) c ps ++ stubs c ps
End

(* ---- Lengths do not depend on where the code is ---- *)

Theorem goto_len:
  LENGTH (goto_at h t) = 5
Proof
  simp [goto_at_def, jcc_len]
QED

Theorem charge_len:
  LENGTH (charge_code n d) = LENGTH (charge_code n 0w)
Proof
  simp [charge_code_def, jcc_len]
QED

Theorem guard_len:
  LENGTH (guard_code vloc wd b imm d) = LENGTH (guard_code vloc wd b imm 0w)
Proof
  simp [guard_code_def, check_len]
QED

Theorem ins_len:
  LENGTH (ins_code vloc h c i ins) = LENGTH (ins_code vloc 0 0 i ins)
Proof
  Cases_on `ins` >> simp [ins_code_def, guard_at_def] >> metis_tac [guard_len]
QED

Theorem jr_len:
  LENGTH (jr_code vloc n h c a) = LENGTH (jr_code vloc n 0 0 a)
Proof
  simp [jr_code_def, jcc_len, goto_len]
QED

Theorem exit_len:
  LENGTH (exit_code vloc loc n h c x) = LENGTH (exit_code vloc (K 0) n 0 0 x)
Proof
  Cases_on `x` >> simp [exit_code_def, goto_len, branch_code_def, jcc_len] >> metis_tac [jr_len]
QED

Theorem stub_len:
  LENGTH (stub c n i) = LENGTH (stub 0 n 0)
Proof
  rewrite_tac [stub_def, listTheory.LENGTH_APPEND, goto_len, movi_n_len]
QED

Theorem body_len:
  !ps h c h' c' loc'. LENGTH (body vloc loc p h c ps) = LENGTH (body vloc loc' p h' c' ps)
Proof
  `!i ins h c h' c'. LENGTH (ins_code vloc h c i ins) = LENGTH (ins_code vloc h' c' i ins)` by metis_tac [ins_len] >>
  `!x n h c h' c' loc loc'. LENGTH (exit_code vloc loc n h c x) = LENGTH (exit_code vloc loc' n h' c' x)`
    by metis_tac [exit_len] >>
  Induct >> rw [body_def] >> metis_tac []
QED

Theorem stubs_len:
  !ps c c'. LENGTH (stubs c ps) = LENGTH (stubs c' ps)
Proof
  Induct >> rw [stubs_def] >> metis_tac [stub_len]
QED

Theorem block_len:
  LENGTH (block vloc loc cov p h i) = LENGTH (block vloc (K 0) cov p 0 i)
Proof
  rw [block_def, goto_len, LET_THM] >> metis_tac [body_len, stubs_len, charge_len]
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
  s'.regs = s.regs /\ s'.mem = s.mem /\ s'.fuel = s.fuel ==> (x64_rel vloc cx p s' ms <=> x64_rel vloc cx p s ms)
Proof
  strip_tac >> rewrite_tac [x64_rel_def] >> imp_res_tac st_vm >> asm_rewrite_tac []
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

(* At the code of the state's own pc, or at the jump through the table with the pc in rax; or at the hand-over with it in rax. *)
Definition arrive_def:
  arrive vloc cx p base loc s ms <=>
    x64_rel vloc cx p s ms /\ s.stat = Running /\ s.pc < p.code_len /\
    (ms.RIP = at base (loc s.pc) \/ (ms.RIP = at base p_jump /\ ms.REG RAX = n2w s.pc))
End

Definition hand_def:
  hand vloc cx p base s ms <=> x64_rel vloc cx p s ms /\ s.stat = Running /\ ms.RIP = at base p_step /\ ms.REG RAX = n2w s.pc
End

Theorem shared_lt[local]:
  p_step < 2 ** 31 /\ p_jump < 2 ** 31
Proof
  simp [p_step_def, p_jump_def]
QED

(* A jmp to anywhere: rip alone changes. *)
Theorem goto_at_correct:
  x64_ok ms /\ ms.RIP = at base h /\ bytes_at ms.MEM ms.RIP (goto_at h t) /\ h + 5 < 2 ** 31 /\ t < 2 ** 31 ==>
  NextStateX64 ms = SOME (ms with RIP := at base t)
Proof
  rewrite_tac [goto_at_def] >> strip_tac >> drule_all step_jmp >> disch_then SUBST1_TAC >>
  `at base (h + 5) + sw2sw (rel (h + 5) t) = at base t` by (irule at_rel >> decide_tac) >>
  `ms.RIP + 5w = at base (h + 5)` by asm_rewrite_tac [at_add] >>
  asm_rewrite_tac []
QED

Theorem goto_run:
  x64_ok ms /\ ms.RIP = at base h /\ bytes_at ms.MEM ms.RIP (goto_at h t) /\ h + 5 < 2 ** 31 /\ t < 2 ** 31 ==>
  ?ms'. RTC x64_next ms ms' /\ x64_same ms ms' /\ ms'.MEM = ms.MEM /\ ms'.REG = ms.REG /\ ms'.RIP = at base t
Proof
  strip_tac >> drule_all goto_at_correct >> strip_tac >> qexists_tac `ms with RIP := at base t` >> rpt conj_tac
  >- (irule rtc1 >> asm_rewrite_tac [])
  >- simp [same_upd]
  >> simp []
QED

(* The shared end of every hand-over: the pc into rax, then to the code that calls vm_step. *)
Theorem to_step:
  x64_rel vloc cx p s ms /\ s.stat = Running /\ s.pc < 2 ** 31 /\ ms.RIP = at base h /\ h + 15 < 2 ** 31 /\
  bytes_at ms.MEM ms.RIP (encode (movi s.pc) ++ goto_at (h + 10) p_step) ==>
  ?ms'. RTC x64_next ms ms' /\ ms'.MEM = ms.MEM /\ hand vloc cx p base s ms'
Proof
  rewrite_tac [bytes_at_append, movi_len, movi_n_len] >> strip_tac >>
  `x64_ok ms` by fs [x64_rel_def, x64_st_def] >>
  `bytes_at ms.MEM ms.RIP (encode (Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RAX, sw2sw (n2w s.pc : word32)))))` by fs [movi_def] >>
  drule_all step_movi >> rewrite_tac [movi_len] >> imp_res_tac imm31 >> asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `ms1 = ms with <|REG := (RAX =+ n2w s.pc) ms.REG; RIP := ms.RIP + 10w|>` >>
  `x64_same ms ms1` by (qunabbrev_tac `ms1` >> simp [same_upd]) >>
  `ms1.MEM = ms.MEM /\ ms1.RIP = at base (h + 10) /\ ms1.REG RAX = n2w s.pc /\ x64_ok ms1`
    by (qunabbrev_tac `ms1` >> simp [combinTheory.APPLY_UPDATE_THM, at_add] >> fs [x64_ok_def, at_add]) >>
  `bytes_at ms1.MEM ms1.RIP (goto_at (h + 10) p_step)`
    by (qpat_x_assum `bytes_at _ (ms.RIP + 10w) _` mp_tac >> asm_rewrite_tac [at_add]) >>
  `h + 10 + 5 < 2 ** 31` by decide_tac >> assume_tac shared_lt >>
  mp_tac (Q.INST [`ms` |-> `ms1`, `h` |-> `h + 10`, `t` |-> `p_step`] goto_run) >> impl_tac >- fs [] >> strip_tac >>
  qexists_tac `ms'` >> rpt conj_tac
  >- (irule rtc_step >> qexists_tac `ms1` >> asm_rewrite_tac [] >> qunabbrev_tac `ms1` >> asm_rewrite_tac [])
  >- fs []
  >> rewrite_tac [hand_def] >> rpt conj_tac
  >- (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac [] >> irule same_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >> fs []
QED

Theorem stub_correct:
  x64_st vloc cx p s ms /\ ms.REG zR10 = n2w s.fuel - n2w n /\ s.fuel < dimword (:64) /\ n < 2 ** 31 /\ s.stat = Running /\
  s.pc < 2 ** 31 /\ ms.RIP = at base c /\ c + LENGTH (stub c n s.pc) < 2 ** 31 /\ bytes_at ms.MEM ms.RIP (stub c n s.pc) ==>
  ?ms'. RTC x64_next ms ms' /\ ms'.MEM = ms.MEM /\ hand vloc cx p base s ms'
Proof
  rewrite_tac [stub_def] >> once_rewrite_tac [GSYM listTheory.APPEND_ASSOC] >> rewrite_tac [bytes_at_append] >> strip_tac >>
  drule_all refund_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  mp_tac (Q.INST [`ms` |-> `ms1`, `h` |-> `c + LENGTH (refund_code n)`] to_step) >>
  impl_tac
  >- (RULE_ASSUM_TAC (REWRITE_RULE [movi_n_len, listTheory.LENGTH_APPEND, goto_len]) >>
      asm_rewrite_tac [bytes_at_append, movi_n_len, at_add] >>
      qpat_x_assum `ms.RIP = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th, at_add]) >> assume_tac th) >>
      asm_rewrite_tac [] >> decide_tac) >>
  strip_tac >> qexists_tac `ms'` >> fs [] >> irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac []
QED

(* ---- The exits ---- *)

Theorem lo_n2w[local]:
  n < 2 ** 31 ==> (x <+ (n2w n : word64) <=> w2n x < n)
Proof
  strip_tac >> `n < dimword (:64)` by fs [] >> simp [wordsTheory.WORD_LO, arithmeticTheory.LESS_MOD]
QED

(* jr: through the table with the pc in rax when it is one, else to the hand-over. *)
Theorem jr_correct:
  a < 16 /\ x64_rel vloc cx p s ms /\ ms.RIP = at base h /\ h + LENGTH (jr_code vloc n h c a) <= c /\ c < 2 ** 31 /\
  n < 2 ** 31 /\ bytes_at ms.MEM ms.RIP (jr_code vloc n h c a) ==>
  ?ms'. RTC x64_next ms ms' /\ x64_rel vloc cx p s ms' /\ ms'.MEM = ms.MEM /\
        if w2n (s.regs a) < n then ms'.RIP = at base p_jump /\ ms'.REG RAX = s.regs a else ms'.RIP = at base c
Proof
  simp_tac std_ss [jr_code_def, LET_THM, bytes_at_append, listTheory.LENGTH_APPEND, jcc_len, goto_len] >>
  qabbrev_tac `tc = enc_all [ld RAX (vloc a); cmpi n]` >> strip_tac >>
  `x64_ok ms /\ vloc_ok vloc /\ x64_regs vloc s ms` by fs [x64_rel_def, x64_st_def] >>
  `loc_ok (vloc a) /\ loc_val ms (vloc a) = s.regs a` by fs [vloc_ok_def, x64_regs_def] >>
  qpat_x_assum `bytes_at _ ms.RIP tc` mp_tac >>
  qpat_assum `Abbrev (tc = _)` (fn th => rewrite_tac [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
  simp_tac std_ss [GSYM code_at_bytes, code_at_def, ld_def, cmpi_def] >> strip_tac >>
  qabbrev_tac `L1 = LENGTH (encode (Zmov (Z_ALWAYS,Z64,Zr_rm (RAX,loc_rm (vloc a)))))` >>
  qabbrev_tac `L2 = LENGTH (encode (Zbinop (Zcmp,Z64,Zrm_i (Zr RAX,sw2sw (n2w n : word32)))))` >>
  `LENGTH tc = L1 + L2` by simp [Abbr `tc`, Abbr `L1`, Abbr `L2`, enc_all_def, ld_def, cmpi_def] >>
  (* mov rax, a *)
  mp_tac (Q.INST [`l` |-> `(vloc : num -> loc) (a : num)`, `t` |-> `RAX`] step_load) >> impl_tac >- asm_rewrite_tac [] >>
  asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `ms1 = ms with <|REG := (RAX =+ s.regs a) ms.REG; RIP := ms.RIP + n2w L1|>` >>
  `NextStateX64 ms = SOME ms1` by (qunabbrev_tac `ms1` >> qunabbrev_tac `L1` >> asm_rewrite_tac []) >>
  `x64_same ms ms1` by (qunabbrev_tac `ms1` >> simp [same_upd]) >>
  `ms1.REG RAX = s.regs a /\ ms1.MEM = ms.MEM /\ ms1.RIP = ms.RIP + n2w L1 /\ x64_ok ms1`
    by (qunabbrev_tac `ms1` >> simp [combinTheory.APPLY_UPDATE_THM] >> fs [x64_ok_def]) >>
  (* cmp rax, n *)
  `bytes_at ms1.MEM ms1.RIP (encode (Zbinop (Zcmp,Z64,Zrm_i (Zr RAX,sw2sw (n2w n : word32)))))`
    by (qpat_x_assum `bytes_at _ (ms.RIP + n2w L1) _` mp_tac >> asm_rewrite_tac []) >>
  drule_all step_cmpi >> strip_tac >>
  qabbrev_tac `ms2 = ms1 with <|EFLAGS := fl; RIP := ms1.RIP + n2w L2|>` >>
  `NextStateX64 ms1 = SOME ms2` by (qunabbrev_tac `ms2` >> qunabbrev_tac `L2` >> asm_rewrite_tac []) >>
  `x64_same ms1 ms2` by (qunabbrev_tac `ms2` >> simp [same_upd]) >>
  `ms2.REG = ms1.REG /\ ms2.MEM = ms.MEM /\ x64_ok ms2` by (qunabbrev_tac `ms2` >> fs [x64_ok_def]) >>
  `ms2.EFLAGS Z_CF = SOME (w2n (s.regs a) < n)`
    by (qunabbrev_tac `ms2` >> simp_tac (srw_ss()) [] >> qpat_x_assum `fl Z_CF = _` SUBST1_TAC >>
        qpat_x_assum `ms1.REG RAX = _` SUBST1_TAC >> qpat_assum `n < _` (fn th => simp_tac (srw_ss()) [imm31, lo_n2w, th])) >>
  `ms2.RIP = at base (h + LENGTH tc)`
    by (qunabbrev_tac `ms2` >> simp_tac (srw_ss()) [] >> qpat_x_assum `ms1.RIP = _` SUBST1_TAC >>
        qpat_x_assum `ms.RIP = _` SUBST1_TAC >> qpat_x_assum `LENGTH tc = _` SUBST1_TAC >>
        rewrite_tac [at_add] >> once_rewrite_tac [wordsTheory.WORD_ADD_COMM] >>
        rewrite_tac [at_add, arithmeticTheory.ADD_ASSOC]) >>
  qpat_x_assum `LENGTH tc = _` kall_tac >>
  `x64_rel vloc cx p s ms2` by (irule rel_same >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac []) >>
  `RTC x64_next ms ms2` by (irule rtc_step >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule rtc1 >> asm_rewrite_tac []) >>
  (* jae c *)
  `bytes_at ms2.MEM ms2.RIP (jcc Z_NB (rel (h + LENGTH tc + 6) c))`
    by (qpat_x_assum `bytes_at _ (ms.RIP + n2w (LENGTH tc)) _` mp_tac >> asm_rewrite_tac [at_add]) >>
  drule_all step_jae >> strip_tac >>
  `h + LENGTH tc + 6 < 2 ** 31` by (qpat_x_assum `h + _ <= c` mp_tac >> qpat_x_assum `c < _` mp_tac >> rpt (pop_assum kall_tac) >> simp []) >>
  `ms2.RIP + 6w = at base (h + LENGTH tc + 6)` by asm_rewrite_tac [at_add] >>
  `at base (h + LENGTH tc + 6) + sw2sw (rel (h + LENGTH tc + 6) c) = at base c` by (irule at_rel >> (qpat_x_assum `h + _ <= c` mp_tac >> qpat_x_assum `c < _` mp_tac >> rpt (pop_assum kall_tac) >> simp [])) >>
  Cases_on `w2n (s.regs a) < n` >>
  qpat_x_assum `NextStateX64 ms2 = _` mp_tac >> asm_rewrite_tac [] >> strip_tac
  >- ((* to the table *)
      qabbrev_tac `ms3 = ms2 with RIP := at base (h + LENGTH tc + 6)` >>
      `NextStateX64 ms2 = SOME ms3` by (qunabbrev_tac `ms3` >> asm_rewrite_tac []) >>
      `x64_same ms2 ms3 /\ ms3.MEM = ms.MEM /\ ms3.RIP = at base (h + LENGTH tc + 6) /\ x64_ok ms3 /\ ms3.REG = ms1.REG`
        by (qunabbrev_tac `ms3` >> asm_simp_tac (srw_ss()) [same_upd] >> qpat_x_assum `x64_ok ms2` mp_tac >>
            simp_tac (srw_ss()) [x64_ok_def]) >>
      `bytes_at ms3.MEM ms3.RIP (goto_at (h + LENGTH tc + 6) p_jump)`
        by (qpat_x_assum `bytes_at _ (ms.RIP + n2w (LENGTH tc + 6)) _` mp_tac >> asm_rewrite_tac [at_add, arithmeticTheory.ADD_ASSOC]) >>
      assume_tac shared_lt >> `h + LENGTH tc + 6 + 5 < 2 ** 31` by (qpat_x_assum `h + _ <= c` mp_tac >> qpat_x_assum `c < _` mp_tac >> rpt (pop_assum kall_tac) >> simp []) >>
      mp_tac (Q.INST [`ms` |-> `ms3`, `h` |-> `h + LENGTH (tc : word8 list) + 6`, `t` |-> `p_jump`] goto_run) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rewrite_tac [shared_lt]) >>
      strip_tac >> qexists_tac `ms'` >> rpt conj_tac
      >- (irule rtc_trans >> qexists_tac `ms2` >> asm_rewrite_tac [] >> irule rtc_step >> qexists_tac `ms3` >> asm_rewrite_tac [])
      >- (irule rel_same >> qexists_tac `ms3` >> asm_rewrite_tac [] >> irule rel_same >> qexists_tac `ms2` >> asm_rewrite_tac [])
      >> asm_rewrite_tac [])
  >> qexists_tac `ms2 with RIP := at base c` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms2` >> asm_rewrite_tac [] >> irule rtc1 >> asm_rewrite_tac [])
  >- (irule rel_same >> qexists_tac `ms2` >> asm_rewrite_tac [] >> asm_simp_tac (srw_ss()) [same_upd])
  >> asm_simp_tac (srw_ss()) []
QED

(* The exit of the last instruction of a path: s1 is the state its operations leave. A jr has none, so its hand-over finds the state
   the jr itself started from. *)
Theorem exit_correct:
  ok_ins p.code_len i ins /\ x64_rel vloc cx p s1 ms /\ s1.stat = Running /\ ms.RIP = at base h /\
  h + LENGTH (exit_code vloc loc p.code_len h c (SND (tr_instr i ins))) <= c /\ c < 2 ** 31 /\
  p.code_len < 2 ** 31 /\ (!i. i < p.code_len ==> loc i < 2 ** 31) /\
  bytes_at ms.MEM ms.RIP (exit_code vloc loc p.code_len h c (SND (tr_instr i ins))) ==>
  ?ms'. RTC x64_next ms ms' /\ ms'.MEM = ms.MEM /\
        (arrive vloc cx p base loc (nexit_eval p s1 (SND (tr_instr i ins))) ms' \/
         (?a. ins = Jr a) /\ x64_rel vloc cx p s1 ms' /\ ms'.RIP = at base c)
Proof
  strip_tac >>
  `(?t pc. SND (tr_instr i ins) = XGoto t pc /\ t < p.code_len) \/
   (?a t1 t2 pc. SND (tr_instr i ins) = XBranch a t1 t2 pc /\ a < 16 /\ t1 < p.code_len /\ t2 < p.code_len) \/
   (?a pc. SND (tr_instr i ins) = XJump a pc /\ a < 16 /\ ins = Jr a)`
    by (Cases_on `ins` >> fs [ok_ins_def, tr_instr_def])
  >- (fs [exit_code_def, goto_len] >> `x64_ok ms` by fs [x64_rel_def, x64_st_def] >>
      `loc t < 2 ** 31 /\ h + 5 < 2 ** 31` by (res_tac >> dtac) >>
      mp_tac (Q.INST [`t` |-> `loc (t : num)`] goto_run) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
      qexists_tac `ms'` >> asm_rewrite_tac [] >> disj1_tac >> `x64_rel vloc cx p s1 ms'` by (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac []) >>
      fs [arrive_def, nexit_eval_def, jump_def] >>
      mp_tac (Q.INST [`s'` |-> `s1 with <| pc := t; stat := Running |>`, `s` |-> `s1`, `ms` |-> `ms'`] rel_vm) >> simp [])
  >- (fs [exit_code_def] >>
      `!d1 d2. LENGTH (branch_code vloc a d1 d2) = LENGTH (test_code vloc a) + 11` by simp [branch_code_def, jcc_len] >>
      `loc t1 < 2 ** 31 /\ loc t2 < 2 ** 31` by (res_tac >> dtac) >>
      `h + (LENGTH (test_code vloc a) + 11) < 2 ** 31`
        by (qpat_x_assum `h + _ <= c` mp_tac >> asm_rewrite_tac [] >> qpat_x_assum `c < _` mp_tac >>
            rpt (pop_assum kall_tac) >> simp []) >>
      drule_all branch_correct >> strip_tac >>
      qexists_tac `ms'` >> asm_rewrite_tac [] >> disj1_tac >>
      `ms'.RIP = at base (loc (if s1.regs a = 0w then t2 else t1))`
        by (qpat_x_assum `ms'.RIP = _` SUBST1_TAC >> qpat_x_assum `ms.RIP = _` SUBST1_TAC >>
            Cases_on `s1.regs a = 0w` >> asm_rewrite_tac [] >> rewrite_tac [at_add] >> irule at_rel >> dtac) >>
      qabbrev_tac `t = if s1.regs a = 0w then t2 else t1` >>
      `t < p.code_len` by (qunabbrev_tac `t` >> rw []) >>
      simp_tac (srw_ss()) [nexit_eval_def, jump_def] >> asm_rewrite_tac [arrive_def] >> simp_tac (srw_ss()) [] >>
      qpat_x_assum `Abbrev (t = _)` (fn th => assume_tac th >> rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
      TRY (qpat_assum `t < p.code_len` (fn th => rewrite_tac [th])) >> simp_tac (srw_ss()) [] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      mp_tac (Q.INST [`s'` |-> `s1 with <|pc := t; stat := Running|>`, `s` |-> `s1`, `ms` |-> `ms'`] rel_vm) >>
      simp_tac (srw_ss()) [] >> disch_then (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC)
  >> fs [exit_code_def] >>
  mp_tac (Q.INST [`s` |-> `s1`, `n` |-> `p.code_len`] jr_correct) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> dtac) >> strip_tac >>
  qexists_tac `ms'` >> asm_rewrite_tac [] >> Cases_on `w2n (s1.regs a) < p.code_len` >>
  qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac >> asm_rewrite_tac [] >>
  disj1_tac >> simp_tac (srw_ss()) [nexit_eval_def, jump_def] >> asm_rewrite_tac [arrive_def] >>
  simp_tac (srw_ss()) [wordsTheory.n2w_w2n] >>
  conj_tac >- (mp_tac (Q.INST [`s'` |-> `s1 with <|pc := w2n (s1.regs a); stat := Running|>`, `s` |-> `s1`, `ms` |-> `ms'`] rel_vm) >>
               simp_tac (srw_ss()) [] >> disch_then (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
  first_assum ACCEPT_TAC
QED

(* ---- A path ---- *)

(* The state half way along a path: the machine's, but for the fuel of the k instructions still to come, taken off already. *)
Definition mid_def:
  mid vloc cx p k s ms <=> x64_rel vloc cx p (s with fuel := s.fuel - k) ms /\ k <= s.fuel /\ s.fuel < dimword (:64)
End

Definition path_post_def:
  path_post fo host vloc cx p base loc s (w : 'w) ms <=>
    ?j s' ms'. RTC x64_next ms ms' /\ out cx p ms ms' /\ run fo host j p s w = (s', w) /\
               (0 < j /\ arrive vloc cx p base loc s' ms' \/ hand vloc cx p base s' ms')
End

Theorem run_1[local]:
  run fo host 1 p s w = step fo host p s w
Proof
  rewrite_tac [arithmeticTheory.ONE, run_def] >> Cases_on `step fo host p s w` >> simp [run_def]
QED

Theorem post_hand_here[local]:
  RTC x64_next ms ms1 /\ out cx p ms ms1 /\ RTC x64_next ms1 ms2 /\ ms2.MEM = ms1.MEM /\ hand vloc cx p base s ms2 ==>
  path_post fo host vloc cx p base loc s w ms
Proof
  rw [path_post_def] >> qexistsl_tac [`0`, `s`, `ms2`] >> simp [run_def] >> conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >> metis_tac [out_same, out_trans]
QED

Theorem stubs_cons[local]:
  stubs c (i :: ps) = stub c (SUC (LENGTH ps)) i ++ stubs (c + LENGTH (stub c (SUC (LENGTH ps)) i)) ps
Proof
  rewrite_tac [stubs_def]
QED

Theorem body_correct[local]:
  !ps h c s ms.
    ps <> [] /\ chain p ps /\ s.stat = Running /\ s.pc = HD ps /\ LENGTH ps < 4096 /\ mid vloc cx p (LENGTH ps) s ms /\
    ms.RIP = at base h /\ bytes_at ms.MEM base bs /\ code_safe cx p base bs /\
    sub_at bs h (body vloc loc p h c ps) /\ sub_at bs c (stubs c ps) /\
    h + LENGTH (body vloc loc p h c ps) <= c /\ c + LENGTH (stubs c ps) < 2 ** 31 /\
    p.code_len < 2 ** 31 /\ (!i. i < p.code_len ==> loc i < 2 ** 31) ==>
    path_post fo host vloc cx p base loc s w ms
Proof
  Induct >- simp [] >> rpt strip_tac >> rename1 `i :: ps` >> rename1 `ms.RIP = at base h` >>
  fs [chain_def] >>
  qpat_x_assum `sub_at bs h _` mp_tac >> qpat_x_assum `sub_at bs c _` mp_tac >> qpat_x_assum `h + _ <= c` mp_tac >>
  qpat_x_assum `c + _ < _` mp_tac >>
  simp_tac std_ss [body_def, stubs_cons, LET_THM] >> asm_simp_tac std_ss [listTheory.LENGTH_APPEND] >> rpt strip_tac >>
  imp_res_tac sub_split >> qabbrev_tac `ic = ins_code vloc h c i ins` >>
  qabbrev_tac `sc = stub c (SUC (LENGTH ps)) i` >>
  `bytes_at ms.MEM (at base h) ic` by metis_tac [code_of_sub] >>
  qpat_x_assum `mid _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [mid_def]) >>
  inst_mp ins_correct [`n` |-> `p.code_len`, `s` |-> `s with fuel := s.fuel - SUC (LENGTH (ps : num list))`] >>
  impl_tac >- (asm_rewrite_tac [] >> fs []) >>
  rewrite_tac [ins_post_def] >> asm_rewrite_tac [] >>
  (* The hand-over of instruction i, from any state that still holds s. *)
  `!ms1. RTC x64_next ms ms1 /\ out cx p ms ms1 /\ x64_rel vloc cx p (s with fuel := s.fuel - SUC (LENGTH ps)) ms1 /\
         ms1.RIP = at base c ==> path_post fo host vloc cx p base loc s w ms`
    by (rpt strip_tac >>
        `bytes_at ms1.MEM base bs` by (mp_tac (Q.INST [`ms'` |-> `ms1`] bytes_out) >> asm_rewrite_tac []) >>
        `bytes_at ms1.MEM (at base c) sc` by (irule code_of_sub >> qexists_tac `bs` >> asm_rewrite_tac []) >>
        `x64_st vloc cx p s ms1 /\ ms1.REG zR10 = n2w s.fuel - n2w (SUC (LENGTH ps))`
          by (qpat_x_assum `x64_rel _ _ _ _ ms1` (strip_assume_tac o REWRITE_RULE [x64_rel_def]) >>
              inst_mp st_vm [`s'` |-> `s with fuel := s.fuel - SUC (LENGTH (ps : num list))`, `ms` |-> `ms1`] >>
              impl_tac >- simp_tac (srw_ss()) [] >> strip_tac >>
              conj_tac >- (qpat_x_assum `_ <=> _` (fn th => rewrite_tac [GSYM th]) >> first_assum ACCEPT_TAC) >>
              qpat_x_assum `ms1.REG zR10 = _` SUBST1_TAC >>
              `(s with fuel := s.fuel - SUC (LENGTH ps)).fuel = s.fuel - SUC (LENGTH ps)` by simp_tac (srw_ss()) [] >>
              pop_assum SUBST1_TAC >> irule wordsTheory.n2w_sub >> first_assum ACCEPT_TAC) >>
        inst_mp stub_correct [`ms` |-> `ms1`, `n` |-> `SUC (LENGTH (ps : num list))`] >>
        impl_tac >- (fs [Abbr `sc`] >> dtac) >> strip_tac >>
        ex_tac post_hand_here [`ms1`, `ms'`] >> asm_rewrite_tac []) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac)
  >- ((* The operations are done. *)
      inst_mp step_ins [`f` |-> `s.fuel - SUC (LENGTH (ps : num list))`] >>
      impl_tac >- (asm_rewrite_tac [] >> fs []) >> strip_tac >>
      `bytes_at ms1.MEM base bs` by (mp_tac (Q.INST [`ms'` |-> `ms1`] bytes_out) >> asm_rewrite_tac []) >>
      Cases_on `ps = []`
      >- (fs [] >>
          `ms1.RIP = at base (h + LENGTH ic)` by (qunabbrev_tac `ic` >> first_assum ACCEPT_TAC) >>
          `bytes_at ms1.MEM (at base (h + LENGTH ic)) (exit_code vloc loc p.code_len (h + LENGTH ic) c (SND (tr_instr i ins)))`
            by (irule code_of_sub >> qexists_tac `bs` >> asm_rewrite_tac []) >>
          inst_mp exit_correct [`ms` |-> `ms1`, `h` |-> `h + LENGTH (ic : word8 list)`] >>
          impl_tac
          >- (rpt conj_tac >>
              FIRST [first_assum ACCEPT_TAC,
                     qpat_assum `ms1.RIP = at base (h + LENGTH ic)` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC,
                     CONV_TAC (DEPTH_CONV reduceLib.EXP_CONV) >> first_assum ACCEPT_TAC,
                     dtac]) >>
          `s1 with fuel := s.fuel - 1 = s1`
            by (qpat_assum `s1.fuel = _` (fn th => simp_tac (srw_ss()) [state_component_equality, th])) >>
          disch_then (qx_choose_then `ms2` strip_assume_tac)
          >- (rewrite_tac [path_post_def] >>
              qexistsl_tac [`1`, `nexit_eval p s1 (SND (tr_instr i ins))`, `ms2`] >> asm_rewrite_tac [run_1] >>
              rpt conj_tac
              >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
              >- (irule out_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule out_same >> asm_rewrite_tac []) >>
              disj1_tac >> simp_tac arith_ss []) >>
          `s1 = s with fuel := s.fuel - 1`
            by (qpat_x_assum `nops_eval _ _ _ _ _ _ = _` mp_tac >> qpat_assum `ins = _` SUBST1_TAC >>
                simp_tac (srw_ss()) [tr_instr_def, nops_eval_def]) >>
          qpat_x_assum `!ms1'. _` match_mp_tac >> qexists_tac `ms2` >> rpt conj_tac
          >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
          >- (irule out_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule out_same >> asm_rewrite_tac [])
          >- (qpat_x_assum `s1 = _` (fn th => rewrite_tac [GSYM th]) >> first_assum ACCEPT_TAC) >>
          first_assum ACCEPT_TAC) >>
      qpat_x_assum `ps <> [] ==> _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
      qpat_x_assum `sub_at bs (h + LENGTH ic) _` mp_tac >> qpat_x_assum `h + _ <= c` mp_tac >> asm_rewrite_tac [] >>
      rpt strip_tac >>
      `HD ps < p.code_len`
        by (qpat_assum `ps <> []` mp_tac >> qpat_assum `chain p ps` mp_tac >> rpt (pop_assum kall_tac) >>
            Cases_on `ps` >> simp [chain_def]) >>
      `nexit_eval p (s1 with fuel := s.fuel - 1) (XGoto (HD ps) pc) = s1 with <| fuel := s.fuel - 1; pc := HD ps |>`
        by (qpat_assum `HD ps < _` mp_tac >> qpat_assum `s1.stat = _` mp_tac >> rpt (pop_assum kall_tac) >>
            simp [nexit_eval_def, jump_def, state_component_equality]) >>
      `mid vloc cx p (LENGTH ps) (s1 with <|fuel := s.fuel - 1; pc := HD ps|>) ms1`
        by (rewrite_tac [mid_def] >> simp_tac (srw_ss()) [] >> rpt conj_tac
            >- (mp_tac (Q.INST [`s'` |-> `s1 with <|pc := HD ps; fuel := s.fuel - 1 - LENGTH ps|>`, `s` |-> `s1`, `ms` |-> `ms1`]
                          rel_vm) >>
                impl_tac >- (simp_tac (srw_ss()) [] >> qpat_assum `s1.fuel = _` SUBST1_TAC >> decide_tac) >>
                disch_then (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC)
            >- decide_tac >>
            qpat_x_assum `s.fuel < dimword _` mp_tac >> simp_tac (srw_ss()) [] >> rpt (pop_assum kall_tac) >> decide_tac) >>
      `ms1.RIP = at base (h + LENGTH ic)` by (qunabbrev_tac `ic` >> first_assum ACCEPT_TAC) >>
      qpat_x_assum `!h' c' s' ms'. _`
        (qspecl_then [`h + LENGTH ic`, `c + LENGTH sc`, `s1 with <|fuel := s.fuel - 1; pc := HD ps|>`, `ms1`] mp_tac) >>
      impl_tac
      >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp_tac (srw_ss()) [] >> TRY (first_assum ACCEPT_TAC) >> NO_TAC) >>
          TRY (qpat_x_assum `mid _ _ _ _ _ _` mp_tac >> simp_tac (srw_ss()) [] >> NO_TAC) >> dtac) >>
      rewrite_tac [path_post_def] >> strip_tac >> (qexistsl_tac [`SUC j`, `s'`, `ms'`] >> rpt conj_tac
      >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- (irule out_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- (rewrite_tac [run_def] >> qpat_assum `step _ _ _ _ _ = _` SUBST1_TAC >> qpat_assum `s.pc = _` SUBST1_TAC >>
          qpat_assum `SND (tr_instr i ins) = _` SUBST1_TAC >> qpat_assum `nexit_eval _ _ _ = _` SUBST1_TAC >>
          simp_tac std_ss [LET_THM, pairTheory.UNCURRY_DEF] >> first_assum ACCEPT_TAC) >>
      FIRST [disj1_tac >> conj_tac >- decide_tac >> first_assum ACCEPT_TAC, disj2_tac >> first_assum ACCEPT_TAC]))
  >> qpat_x_assum `!ms1. _` match_mp_tac >> qexists_tac `ms1` >> asm_rewrite_tac []
QED

(* ---- A block ---- *)

(* From the start of a block of the state's pc, at h: on to the code for another pc after at least one step, or to the hand-over, after
   any number of steps, none included. *)
Theorem block_at_correct:
  s.stat = Running /\ s.pc < p.code_len /\ x64_rel vloc cx p s ms /\ ms.RIP = at base h /\
  bytes_at ms.MEM base bs /\ code_safe cx p base bs /\
  sub_at bs h (block vloc loc cov p h s.pc) /\
  h + LENGTH (block vloc (K 0) cov p 0 s.pc) < 2 ** 31 /\
  p.code_len < 2 ** 31 /\ (!i. i < p.code_len ==> loc i < 2 ** 31) ==>
  path_post fo host vloc cx p base loc s w ms
Proof
  strip_tac >> qabbrev_tac `ps = path p (MIN (cov s.pc) 4095) s.pc` >>
  `LENGTH (block vloc loc cov p h s.pc) = LENGTH (block vloc (K 0) cov p 0 s.pc)` by MATCH_ACCEPT_TAC block_len >>
  `bytes_at ms.MEM (at base h) (block vloc loc cov p h s.pc)` by (irule code_of_sub >> qexists_tac `bs` >> asm_rewrite_tac []) >>
  Cases_on `ps = []`
  >- (`block vloc loc cov p h s.pc = encode (movi s.pc) ++ goto_at (h + LENGTH (encode (movi s.pc))) p_step`
        by simp [block_def] >>
      `LENGTH (block vloc loc cov p h s.pc) = 15`
        by (qpat_assum `block _ _ _ _ _ _ = _` (fn th => rewrite_tac [th, listTheory.LENGTH_APPEND, movi_n_len, goto_len]) >>
            simp_tac arith_ss []) >>
      `h + 15 < 2 ** 31`
        by (qpat_x_assum `h + _ < _` mp_tac >>
            qpat_x_assum `LENGTH (block vloc loc _ _ _ _) = LENGTH _` (fn th => rewrite_tac [GSYM th]) >> asm_rewrite_tac []) >>
      `s.pc < 2 ** 31` by dtac >>
      `bytes_at ms.MEM ms.RIP (encode (movi s.pc) ++ goto_at (h + 10) p_step)`
        by (qpat_x_assum `bytes_at ms.MEM (at base h) _` mp_tac >> asm_rewrite_tac [movi_n_len]) >>
      mp_tac to_step >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >> ex_tac post_hand_here [`ms`, `ms'`] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >- simp_tac (srw_ss()) [relationTheory.RTC_REFL] >>
      irule out_same >> rewrite_tac []) >>
  qabbrev_tac `lc = LENGTH (charge_code (LENGTH ps) 0w)` >>
  qabbrev_tac `c = h + lc + LENGTH (body vloc loc p 0 0 ps)` >>
  `block vloc loc cov p h s.pc = charge_code (LENGTH ps) (rel (h + lc) c) ++ body vloc loc p (h + lc) c ps ++ stubs c ps`
    by simp [block_def, Abbr `lc`, Abbr `c`] >>
  `LENGTH (body vloc loc p (h + lc) c ps) = LENGTH (body vloc loc p 0 0 ps)` by MATCH_ACCEPT_TAC body_len >>
  `LENGTH (charge_code (LENGTH ps) (rel (h + lc) c)) = lc` by (qunabbrev_tac `lc` >> MATCH_ACCEPT_TAC charge_len) >>
  `LENGTH (block vloc (K 0) cov p 0 s.pc) = lc + LENGTH (body vloc loc p 0 0 ps) + LENGTH (stubs c ps)`
    by (qpat_x_assum `LENGTH (block vloc loc _ _ _ _) = _` (assume_tac o SYM) >> asm_rewrite_tac [listTheory.LENGTH_APPEND]) >>
  qpat_x_assum `sub_at _ _ _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
  drule sub_split >> strip_tac >> drule sub_split >> strip_tac >>
  `LENGTH ps < 4096`
    by (`LENGTH ps <= MIN (cov s.pc) 4095` by (qunabbrev_tac `ps` >> MATCH_ACCEPT_TAC path_len) >>
        pop_assum mp_tac >> rpt (pop_assum kall_tac) >> rw [arithmeticTheory.MIN_DEF]) >>
  `chain p ps` by (qunabbrev_tac `ps` >> MATCH_ACCEPT_TAC path_chain) >>
  `HD ps = s.pc` by (qunabbrev_tac `ps` >> irule path_hd >> first_assum ACCEPT_TAC) >>
  `bytes_at ms.MEM ms.RIP (charge_code (LENGTH ps) (rel (h + lc) c))`
    by (asm_rewrite_tac [] >> irule code_of_sub >> qexists_tac `bs` >> asm_rewrite_tac []) >>
  `LENGTH ps < 2 ** 31` by dtac >>
  drule_all charge_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `s.fuel < dimword (:64)` by (qpat_assum `x64_rel _ _ _ s ms` (strip_assume_tac o REWRITE_RULE [x64_rel_def]) >> first_assum ACCEPT_TAC) >>
  `h + lc < 2 ** 31 /\ c < 2 ** 31`
    by (qpat_x_assum `h + LENGTH (block _ (K 0) _ _ _ _) < _` mp_tac >>
        qpat_assum `LENGTH (block vloc (K 0) _ _ _ _) = _` (fn th => rewrite_tac [th]) >> qunabbrev_tac `c` >>
        rpt (pop_assum kall_tac) >> dtac) >>
  `ms1.RIP = if s.fuel < LENGTH ps then at base c else at base (h + lc)`
    by (qpat_x_assum `ms1.RIP = _` SUBST1_TAC >> qpat_assum `ms.RIP = _` SUBST1_TAC >>
        qpat_assum `LENGTH (charge_code _ _) = lc` SUBST1_TAC >> rewrite_tac [at_add] >> COND_CASES_TAC >> rewrite_tac [] >>
        irule at_rel >> asm_rewrite_tac []) >>
  `sub_at bs c (stubs c ps)`
    by (`h + (lc + LENGTH (body vloc loc p 0 0 ps)) = c` by (qunabbrev_tac `c` >> rewrite_tac [arithmeticTheory.ADD_ASSOC]) >>
        qpat_x_assum `sub_at bs (h + LENGTH (_ ++ _)) (stubs _ _)` mp_tac >> rewrite_tac [listTheory.LENGTH_APPEND] >>
        qpat_assum `LENGTH (charge_code _ _) = lc` SUBST1_TAC >> qpat_assum `LENGTH (body _ _ _ (h + lc) c ps) = _` SUBST1_TAC >>
        qpat_assum `h + (lc + _) = c` SUBST1_TAC >> disch_then ACCEPT_TAC) >>
  `sub_at bs (h + lc) (body vloc loc p (h + lc) c ps)`
    by (qpat_x_assum `sub_at bs (h + LENGTH (charge_code _ _)) _` mp_tac >> qpat_assum `LENGTH (charge_code _ _) = lc` SUBST1_TAC >>
        disch_then ACCEPT_TAC) >>
  Cases_on `s.fuel < LENGTH ps`
  >- (`?r. stubs c ps = stub c (LENGTH ps) s.pc ++ r`
        by (qpat_assum `HD ps = s.pc` mp_tac >> qpat_assum `ps <> []` mp_tac >> rpt (pop_assum kall_tac) >>
            Cases_on `ps` >> simp [stubs_def]) >>
      `sub_at bs c (stub c (LENGTH ps) s.pc)`
        by (qpat_assum `sub_at bs c (stubs _ _)` mp_tac >> qpat_assum `stubs c ps = _` SUBST1_TAC >> strip_tac >>
            drule sub_split >> rpt strip_tac >> first_assum ACCEPT_TAC) >>
      `bytes_at ms.MEM (at base c) (stub c (LENGTH ps) s.pc)` by (irule code_of_sub >> qexists_tac `bs` >> asm_rewrite_tac []) >>
      `ms1.RIP = at base c` by (qpat_x_assum `ms1.RIP = if _ then at base c else _` mp_tac >> asm_rewrite_tac []) >>
      `LENGTH (stubs c ps) = LENGTH (stub c (LENGTH ps) s.pc) + LENGTH r`
        by (qpat_assum `stubs c ps = _` SUBST1_TAC >> rewrite_tac [listTheory.LENGTH_APPEND]) >>
      inst_mp stub_correct [`ms` |-> `ms1`, `n` |-> `LENGTH (ps : num list)`] >>
      impl_tac
      >- (rpt conj_tac >>
          FIRST [first_assum ACCEPT_TAC,
                 qpat_assum `ms1.RIP = at base c` SUBST1_TAC >> qpat_assum `ms1.MEM = _` SUBST1_TAC >> first_assum ACCEPT_TAC,
                 qpat_x_assum `h + LENGTH (block _ (K 0) _ _ _ _) < _` mp_tac >>
                 qpat_assum `LENGTH (block vloc (K 0) _ _ _ _) = _` SUBST1_TAC >> qpat_assum `LENGTH (stubs c ps) = _` SUBST1_TAC >>
                 qunabbrev_tac `c` >> rpt (pop_assum kall_tac) >> dtac,
                 dtac]) >>
      strip_tac >> ex_tac post_hand_here [`ms1`, `ms'`] >> asm_rewrite_tac [] >> irule out_same >> first_assum ACCEPT_TAC) >>
  `ms1.RIP = at base (h + lc)` by (qpat_x_assum `ms1.RIP = if _ then _ else _` mp_tac >> asm_rewrite_tac []) >>
  `mid vloc cx p (LENGTH ps) s ms1`
    by (rewrite_tac [mid_def] >> rpt conj_tac >- (irule charge_done >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
        TRY (first_assum ACCEPT_TAC) >> dtac) >>
  mp_tac (Q.SPECL [`ps`, `h + lc`, `c`, `s`, `ms1`] body_correct) >>
  impl_tac
  >- (rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC, qpat_assum `HD ps = _` (ACCEPT_TAC o SYM),
             qpat_assum `ms1.MEM = _` SUBST1_TAC >> first_assum ACCEPT_TAC,
             qpat_x_assum `h + LENGTH (block _ (K 0) _ _ _ _) < _` mp_tac >>
             qpat_assum `LENGTH (block vloc (K 0) _ _ _ _) = _` SUBST1_TAC >>
             TRY (qpat_assum `LENGTH (body _ _ _ (h + lc) c ps) = _` SUBST1_TAC) >> qunabbrev_tac `c` >>
             rpt (pop_assum kall_tac) >> dtac]) >>
  rewrite_tac [path_post_def] >> strip_tac >> qexistsl_tac [`j`, `s'`, `ms'`] >> asm_rewrite_tac [] >>
  (conj_tac >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac []) >>
   irule out_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule out_same >> first_assum ACCEPT_TAC)
QED

Theorem block_correct:
  s.stat = Running /\ s.pc < p.code_len /\ x64_rel vloc cx p s ms /\ ms.RIP = at base (loc s.pc) /\
  bytes_at ms.MEM base bs /\ code_safe cx p base bs /\
  sub_at bs (loc s.pc) (block vloc loc cov p (loc s.pc) s.pc) /\
  loc s.pc + LENGTH (block vloc (K 0) cov p 0 s.pc) < 2 ** 31 /\
  p.code_len < 2 ** 31 /\ (!i. i < p.code_len ==> loc i < 2 ** 31) ==>
  path_post fo host vloc cx p base loc s w ms
Proof
  strip_tac >> irule block_at_correct >> metis_tac []
QED
