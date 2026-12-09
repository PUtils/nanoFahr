(* Backend T: every integer NAlu operation, on tsem's abstract state and on the model. *)
Theory thumbAlu
Ancestors
  machine ntl thumbStep thumbLower thumbArith thumbCmp thumbShift thumbMul thumbChecked thumbCmul
Libs
  wordsLib blastLib thumbLowerLib

Theorem alu_tcode_correct:
  alu_tcode f a b c = SOME is /\ a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts is ==>
  op_post s a (alu_eval f (s.regs b) (s.regs c)) ts is
Proof
  Cases_on `f` >> simp_tac (std_ss ++ simpLib.type_ssfrag ``:alu``) [alu_tcode_def] >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  FIRST (map (fn th => irule th >> asm_rewrite_tac [] >> NO_TAC)
    [add_correct, sub_correct, mul_correct, mulhu_correct, and_correct, or_correct, xor_correct, ltu_correct, slt_correct, eq_correct, shl_correct,
     shr_correct, sra_correct, cadd_correct, csub_correct, cmul_correct])
QED


(* ---- On the model ---- *)

(* NAlu f a b c, from a machine state that holds the VM's registers in the register file at r7. *)
Theorem alu_thumb_correct:
  alu_tcode f a b c = SOME is /\ a < 16 /\ b < 16 /\ c < 16 /\ thumb_ok ms /\ tabs ms ts /\ op_pre s ts is ==>
  ?ms'. NRC m0_next (LENGTH is) ms ms' /\ thumb_ok ms' /\ tkeep ms ms' /\
        thumb_regs (set_r s a (alu_eval f (s.regs b) (s.regs c))) (trun is ts) /\ tabs ms' (trun is ts) /\
        ms'.REG RName_PC = ms.REG RName_PC + n2w (2 * LENGTH is) /\ ms'.REG RName_6 = ms.REG RName_6 /\
        ms'.REG RName_7 = ms.REG RName_7 /\
        !x. ms'.MEM x <> ms.MEM x ==> ?k. k < 128 /\ x = ms.REG RName_7 + n2w k
Proof
  strip_tac >> drule_all alu_tcode_correct >> rw [op_post_def] >>
  drule_all truns_correct >> strip_tac >> qexists_tac `ms'` >> fs [tabs_def] >>
  `RName_6 = lr 6w /\ RName_7 = lr 7w` by simp [lr_eqs] >> fs [] >> metis_tac []
QED
