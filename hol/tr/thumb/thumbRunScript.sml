(* Backend T, NTL to Thumb (docs/design/translator-thumb.md): runs of blocks, on tsem's abstract state.

   tlay says where the blocks and the table are: the block of each pc at base + 2 * loc pc, the table at base + 2 * tb, all apart
   from the register file and the instance's memory. blocks_run: from the start of any pc's block, the blocks run, each one VM
   step, until one hands over; every block on the way costs one unit of fuel, so the run ends. *)
Theory thumbRun
Ancestors
  machine theorems ntl thumbStep thumbLower thumbData thumbJump thumbExit thumbBlock
Libs
  wordsLib

(* ---- Lengths ---- *)

(* A block's length depends on its pc and the program only, not on where it or anything else is placed. *)
Definition blen_def:
  blen p i = LENGTH (tblock (K 0) 0 0 p i)
End

val lrw = [tblk_def, hand_to_def, hand_ops_def, far_to_def, li7_len, charge_to_def, charge_ops_def, simple_def,
           guarded_def, bnz_blk_def, jr_blk_def, jr_q_def, jr_disp7_def, listTheory.LENGTH_APPEND];

Theorem tblock_len:
  LENGTH (tblock loc x tb p i) = blen p i
Proof
  simp [blen_def, tblock_def] >> Cases_on `fetch p i` >> simp lrw >> rename1 `SOME ins` >>
  Cases_on `ok_t p.code_len i ins` >> simp lrw >> Cases_on `ins` >> simp lrw
QED

(* ---- The layout ---- *)

Definition tlay_def:
  tlay p base loc x tb ts <=>
    aligned 1 base /\ jr_tab p base loc tb ts /\
    !i. i < p.code_len ==>
        code_at ts.mem (base + n2w (2 * loc i)) (tblock loc x tb p i) /\
        tsafe p ts (base + n2w (2 * loc i)) (2 * LENGTH (tblock loc x tb p i) + 512)
End

Theorem tlay_keep:
  tlay p base loc x tb ts /\ twrites p ts ts' ==> tlay p base loc x tb ts'
Proof
  rw [tlay_def] >- metis_tac [tab_keep] >>
  res_tac >- metis_tac [tsafe_keep, arithmeticTheory.LESS_EQ_ADD] >>
  fs [tsafe_def, twrites_def]
QED

(* ---- Fuel ---- *)

Theorem run_add:
  !m n s w. run fo host (m + n) p s w = let (s', w') = run fo host m p s w in run fo host n p s' w'
Proof
  Induct >> simp [run_def, arithmeticTheory.ADD_CLAUSES] >> rpt gen_tac >> pairarg_tac >> simp []
QED

Theorem run_fuel:
  !j s w s' w'. run fo host j p s w = (s', w') /\ s'.stat = Running ==> s'.fuel + j <= s.fuel
Proof
  Induct >> rw [run_def] >> pairarg_tac >> fs [] >>
  `s.stat = Running` by (CCONTR_TAC >> fs [step_stopped] >> gvs [run_stopped]) >>
  `s''.stat = Running` by (CCONTR_TAC >> fs [run_stopped] >> gvs []) >>
  res_tac >>
  `step_cost p s.pc = 1` by (rw [step_cost_def] >> CASE_TAC >> simp [cost_def, opcode_cost_def]) >>
  `1 <= s.fuel` by (CCONTR_TAC >> fs [step_def] >> gvs []) >>
  `s''.fuel = s.fuel - 1` by metis_tac [fuel_decreases, pairTheory.FST] >> decide_tac
QED

(* ---- Runs of blocks ---- *)

Theorem blocks_run:
  !f s ts (w : 'w).
    s.fuel = f /\ tarrive p base loc s ts /\ tlay p base loc x tb ts ==>
    ?j s' ts'. treach ts ts' /\ twrites p ts ts' /\ run fo host j p s w = (s', w) /\ thand p base x s' ts'
Proof
  completeInduct_on `f` >> rpt strip_tac >>
  `blk_pre p base loc s ts (tblock loc x tb p s.pc) /\ jr_tab p base loc tb ts`
    by (fs [tarrive_def, tlay_def, blk_pre_def] >> metis_tac []) >>
  `tpost fo host p base loc x s w ts` by metis_tac [block_correct] >>
  pop_assum (strip_assume_tac o REWRITE_RULE [thumbBlockTheory.tpost_def])
  >- (`s'.stat = Running` by fs [tarrive_def] >> imp_res_tac run_fuel >> `s'.fuel < f` by decide_tac >>
      `tlay p base loc x tb ts'` by metis_tac [tlay_keep] >>
      first_x_assum (qspec_then `s'.fuel` mp_tac) >> asm_rewrite_tac [] >>
      disch_then (qspecl_then [`s'`, `ts'`, `w`] mp_tac) >> asm_rewrite_tac [] >>
      disch_then (qx_choosel_then [`j2`, `s2`, `ts2`] strip_assume_tac) >>
      qexistsl_tac [`j + j2`, `s2`, `ts2`] >> asm_simp_tac std_ss [run_add, LET_THM] >>
      metis_tac [treach_trans, twrites_trans]) >>
  metis_tac []
QED
