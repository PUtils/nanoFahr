(* Backend MIPS64 (docs/design/translator-mips64.md): runs of code that branch, and the pieces a block is made of.

   reach s s': the model's own steps, NextStateMIPS, take s to s'. The code is a list of instructions at base, word h at at base h.
   b_to h t is a branch from word h to word t, always taken, with a nop in its delay slot; it reaches 16384 words either way. *)
Theory m64Block
Ancestors
  machine ntl m64Step m64Ops m64Data m64Ins integer_word
Libs
  wordsLib blastLib intLib

(* ---- Runs ---- *)

Definition reach_def:
  reach s s' <=> ?k. nexts k s = SOME s'
End

Theorem reach_refl:
  reach s s
Proof
  simp [reach_def] >> qexists_tac `0` >> simp [nexts_def]
QED

Theorem reach_trans:
  reach s1 s2 /\ reach s2 s3 ==> reach s1 s3
Proof
  rw [reach_def] >> qexists_tac `k + k'` >> simp [nexts_add]
QED

Theorem reach_xs:
  m64_ok s /\ code_at s.MEM s.PC is /\ EVERY nz is /\ xs is s = SOME s' ==>
  reach s s' /\ m64_ok s' /\ s'.MEM = s.MEM /\ s'.PC = s.PC + n2w (4 * LENGTH is)
Proof
  strip_tac >> drule_all run_seq >> rw [reach_def] >> metis_tac []
QED

Theorem reach_sxs:
  m64_ok s /\ code_at s.MEM s.PC is /\ code_in R s.PC (LENGTH is) /\ EVERY snz is /\ sxs R is s = SOME s' ==>
  reach s s' /\ m64_ok s' /\ (!x. R x ==> s'.MEM x = s.MEM x) /\ s'.PC = s.PC + n2w (4 * LENGTH is)
Proof
  strip_tac >> drule_all sxs_run >> rw [reach_def] >> metis_tac []
QED

(* ---- Where code is ---- *)

Definition at_def:
  at (base : word64) (h : num) = base + n2w (4 * h)
End

Theorem at_add:
  at base (h + k) = at base h + n2w (4 * k)
Proof
  simp [at_def, arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem al_bits[local]:
  !b x : word64. (1 >< 0) b = 0w : word2 ==> (1 >< 0) (b + 4w * x) = 0w : word2
Proof
  BBLAST_TAC
QED

Theorem at_aligned:
  aligned 2 base ==> aligned 2 (at base h)
Proof
  strip_tac >> rewrite_tac [at_def] >> irule (cj 1 alignmentTheory.aligned_add_sub_cor) >> simp [] >>
  irule alignmentTheory.MOD_0_aligned >> once_rewrite_tac [arithmeticTheory.MULT_COMM] >> simp [arithmeticTheory.MOD_EQ_0]
QED

(* ---- A branch that is always taken ---- *)

Definition boff_def:
  boff (h : num) (t : num) = i2w (&t - &(h + 1)) : word16
End

Definition b_to_def:
  b_to h t = Branch (BEQ (24w, 24w, boff h t))
End

Theorem boff_sx:
  h < 16384 /\ t < 16384 ==> sw2sw (boff h t) : word64 = n2w t - n2w (h + 1)
Proof
  strip_tac >> rewrite_tac [boff_def] >>
  `sw2sw (i2w (&t - &(h + 1)) : word16) : word64 = i2w (&t - &(h + 1))`
    by (irule integer_wordTheory.sw2sw_i2w >> rpt (pop_assum mp_tac) >>
        simp_tac (srw_ss() ++ wordsLib.SIZES_ss) [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
          wordsTheory.INT_MIN_def, wordsTheory.INT_MAX_def, wordsTheory.UINT_MAX_def] >> intLib.ARITH_TAC) >>
  pop_assum SUBST1_TAC >>
  `w2n (n2w t : word64) = t /\ w2n (n2w (h + 1) : word64) = h + 1`
    by (rpt (pop_assum mp_tac) >> simp_tac (srw_ss() ++ wordsLib.SIZES_ss) [] >> decide_tac) >>
  qspecl_then [`n2w t : word64`, `n2w (h + 1) : word64`] mp_tac integer_wordTheory.word_sub_i2w_w2n >>
  asm_rewrite_tac []
QED

Theorem boff_target:
  h < 16384 /\ t < 16384 ==> at base h + 4w + (sw2sw (boff h t) << 2) = at base t
Proof
  strip_tac >> `sw2sw (boff h t) : word64 = n2w t - n2w (h + 1)` by simp [boff_sx] >> pop_assum SUBST1_TAC >>
  rewrite_tac [at_def, wordsTheory.WORD_MUL_LSL] >>
  `n2w (4 * h) = 4w * (n2w h : word64) /\ n2w (4 * t) = 4w * (n2w t : word64) /\ n2w (h + 1) = (n2w h + 1w : word64)`
    by simp [wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w] >>
  ntac 3 (pop_assum SUBST1_TAC) >> CONV_TAC wordsLib.WORD_ARITH_CONV
QED

Theorem tock_ok:
  m64_ok s /\ aligned 2 pc ==> m64_ok (tock s pc) /\ (tock s pc).MEM = s.MEM /\ (tock s pc).gpr = s.gpr /\
                                (tock s pc).PC = pc
Proof
  simp [m64_ok_def, tock_def]
QED

Theorem b_to_reach:
  m64_ok s /\ aligned 2 base /\ s.PC = at base h /\ code_at s.MEM s.PC [b_to h t; nop] /\ h < 16384 /\ t < 16384 ==>
  reach s (tock s (at base t)) /\ m64_ok (tock s (at base t))
Proof
  strip_tac >>
  `nexts 2 s = SOME (tock s (at base t))`
    by (mp_tac (Q.INST [`rs` |-> `24w`, `rt` |-> `24w`, `imm` |-> `boff h t`] (SPEC_ALL beq_step)) >>
        qpat_x_assum `code_at _ _ _` mp_tac >> qpat_x_assum `s.PC = _` (fn th => rewrite_tac [th]) >>
        fs [code_at_def, b_to_def, boff_target]) >>
  conj_tac >- (simp [reach_def] >> qexists_tac `2` >> first_assum ACCEPT_TAC) >>
  irule (cj 1 tock_ok) >> fs [at_aligned]
QED
