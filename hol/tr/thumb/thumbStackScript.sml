(* Backend T, NTL to Thumb (docs/design/translator-thumb.md): the steps of the shared code that are not tins (push and pop), the
   stack, and the pieces of the shared code that run on tsem alone: the loads from the control block and the exit's stores. *)
Theory thumbStack
Ancestors
  m0_step thumbStep thumbLower
Libs
  wordsLib blastLib m0_stepLib thumbLowerLib

(* ---- The four m0 steps that are not tins ---- *)

val rnames = map (fn n => EVAL ``R_name F ^(wordsSyntax.mk_wordii (n, 4))``) [4, 5, 6, 7, 13, 14];

fun m0_th h extra =
  let val th = REWRITE_RULE (AND_IMP_INTRO :: rnames) (DISCH_ALL (Q.INST [`s` |-> `ms`] (hd (m0_stepLib.thumb_step_hex (false, false) h))))
      val post = rand (rhs (snd (dest_imp (concl th))))
      val w = wordsSyntax.mk_wordii (Arbnum.toInt (Arbnum.fromHexString h), 16)
      val g = ``thumb_ok ms /\ half_at ms.MEM (ms.REG RName_PC) ^w /\ aligned 2 (ms.REG RName_SP_main) /\ ^extra ==>
                m0_next ms ^post``
  in prove (g, EVERY
       [rpt strip_tac, rewrite_tac [m0_next_def], match_mp_tac th,
        rpt conj_tac, TRY (first_assum ACCEPT_TAC), full_simp_tac std_ss [thumb_ok_def, half_at_def], EVAL_TAC])
  end;

val push5_m0 = save_thm ("push5_m0", m0_th "B5F0" T);
val push4_m0 = save_thm ("push4_m0", m0_th "B4F0" T);
val pop4_m0 = save_thm ("pop4_m0", m0_th "BCF0" T);
val pop5_m0 = save_thm ("pop5_m0", m0_th "BDF0" ``word_bit 0 (ms.MEM (ms.REG RName_SP_main + 16w))``);
val _ = List.app (fn th => (print_thm th; print "\n")) [push5_m0, pop5_m0];

(* ---- The stack ---- *)

Definition in_r_def:
  in_r (a : word32) (n : num) z <=> w2n (z - a) < n
End

(* Words v at a, a + 4, ... *)
Definition stk_def:
  stk m (a : word32) [] = T /\ stk m a (v :: vs) = (mword m a = v /\ stk m (a + 4w) vs)
End

Theorem sp_al[local]:
  aligned 2 (x : word32) ==> x - 20w && 0xFFFFFFFCw = x - 20w /\ x - 16w && 0xFFFFFFFCw = x - 16w /\
                            aligned 2 (x - 20w) /\ aligned 2 (x - 16w) /\ aligned 2 (x + 16w) /\ aligned 2 (x + 20w)
Proof
  rewrite_tac [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

Theorem pc_al[local]:
  aligned 1 (x : word32) ==> aligned 1 (x + 2w)
Proof
  rewrite_tac [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

Theorem in_r_n:
  (in_r (a : word32) 20 z <=> z - a <+ 20w) /\ (in_r a 16 z <=> z - a <+ 16w)
Proof
  rw [in_r_def, wordsTheory.WORD_LO]
QED

val upd_ss = srw_ss() ++ wordsLib.WORD_ss;

fun push_lemma name m0th n regs =
  let val k = numSyntax.term_of_int (4 * n)
      val kw = wordsSyntax.mk_wordii (4 * n, 32)
      val w = hd (strip_conj (fst (dest_imp (concl m0th))) |> tl)
      val g = ``thumb_ok ms /\ ^w /\ aligned 2 (ms.REG RName_SP_main) ==>
               ?ms'. m0_next ms ms' /\ thumb_ok ms' /\ ms'.REG RName_PC = ms.REG RName_PC + 2w /\
                     ms'.REG RName_SP_main = ms.REG RName_SP_main - ^kw /\
                     (!r. r <> RName_PC /\ r <> RName_SP_main ==> ms'.REG r = ms.REG r) /\
                     stk ms'.MEM (ms.REG RName_SP_main - ^kw) (MAP ms.REG ^regs) /\
                     (!z. ~in_r (ms.REG RName_SP_main - ^kw) ^k z ==> ms'.MEM z = ms.MEM z) /\ ms'.PSR = ms.PSR``
  in prove (g, EVERY
       [strip_tac, mp_tac m0th, impl_tac >- asm_rewrite_tac [], strip_tac, qpat_x_assum `m0_next _ _` (fn th => qexists_tac `^(rand (concl th))` >> assume_tac th),
        asm_rewrite_tac [], imp_res_tac sp_al, rpt conj_tac,
        TRY (full_simp_tac (srw_ss()) [thumb_ok_def, pc_al] >> NO_TAC),
        TRY (simp_tac (srw_ss()) [combinTheory.APPLY_UPDATE_THM] >> asm_simp_tac (srw_ss()) [] >> NO_TAC),
        TRY (rw [combinTheory.APPLY_UPDATE_THM] >> NO_TAC),
        TRY (rw [in_r_n, combinTheory.APPLY_UPDATE_THM] >> qpat_x_assum `~(_ <+ _)` mp_tac >> BBLAST_TAC >> NO_TAC),
        TRY (SPEC_TAC (``ms.REG RName_SP_main``, ``x : word32``) >> gen_tac >>
             simp_tac upd_ss [stk_def, mword_def, combinTheory.APPLY_UPDATE_THM, wordsTheory.WORD_EQ_ADD_LCANCEL] >>
             BBLAST_TAC >> NO_TAC)])
  end;

val push5_step = save_thm ("push5_step",
  push_lemma "push5_step" push5_m0 5 ``[RName_4; RName_5; RName_6; RName_7; RName_LR]``);
val push4_step = save_thm ("push4_step",
  push_lemma "push4_step" push4_m0 4 ``[RName_4; RName_5; RName_6; RName_7]``);

fun pop_lemma name m0th n regs pc =
  let val kw = wordsSyntax.mk_wordii (4 * n, 32)
      val hs = strip_conj (fst (dest_imp (concl m0th)))
      val pre = list_mk_conj (tl hs)
      val pcv = if pc then ``(((31 >< 1) (mword ms.MEM (ms.REG RName_SP_main + 16w)) : 31 word) @@ (0w : word1)) : word32``
                else ``ms.REG RName_PC + 2w``
      val g = ``thumb_ok ms /\ ^pre ==>
               ?ms'. m0_next ms ms' /\ thumb_ok ms' /\ ms'.REG RName_PC = ^pcv /\
                     ms'.REG RName_SP_main = ms.REG RName_SP_main + ^kw /\
                     (!r. ~MEM r (RName_PC :: RName_SP_main :: ^regs) ==> ms'.REG r = ms.REG r) /\
                     stk ms.MEM (ms.REG RName_SP_main) (MAP ms'.REG ^regs) /\ ms'.MEM = ms.MEM /\ ms'.PSR = ms.PSR``
  in prove (g, EVERY
       [strip_tac, mp_tac m0th, impl_tac >- asm_rewrite_tac [], strip_tac,
        qpat_x_assum `m0_next _ _` (fn th => qexists_tac `^(rand (concl th))` >> assume_tac th),
        asm_rewrite_tac [], imp_res_tac sp_al, rpt conj_tac,
        TRY (full_simp_tac (srw_ss()) [thumb_ok_def, pc_al] >> NO_TAC),
        TRY (full_simp_tac (srw_ss()) [thumb_ok_def, pc_al, combinTheory.APPLY_UPDATE_THM] >> NO_TAC),
        TRY (full_simp_tac (srw_ss()) [thumb_ok_def, alignmentTheory.aligned_extract, combinTheory.APPLY_UPDATE_THM] >>
             BBLAST_TAC >> NO_TAC),
        TRY (simp_tac (srw_ss()) [combinTheory.APPLY_UPDATE_THM, mword_def] >> NO_TAC),
        TRY (simp_tac (srw_ss()) [combinTheory.APPLY_UPDATE_THM, mword_def] >> BBLAST_TAC >> NO_TAC),
        TRY (rw [combinTheory.APPLY_UPDATE_THM] >> NO_TAC),
        TRY (simp_tac (srw_ss()) [stk_def, mword_def, combinTheory.APPLY_UPDATE_THM, wordsTheory.WORD_ADD_ASSOC] >>
             BBLAST_TAC >> NO_TAC)])
  end;

val pop4_step = save_thm ("pop4_step",
  pop_lemma "pop4_step" pop4_m0 4 ``[RName_4; RName_5; RName_6; RName_7]`` false);
val pop5_step = save_thm ("pop5_step",
  pop_lemma "pop5_step" pop5_m0 5 ``[RName_4; RName_5; RName_6; RName_7]`` true);

(* ---- The shared code's pieces on tsem ---- *)

(* 1 and 48: r8 to r11 to and from r4 to r7. *)
Definition his_def:
  his = [TMovFromHi 4w 0w; TMovFromHi 5w 1w; TMovFromHi 6w 2w; TMovFromHi 7w 3w]
End

Definition los_def:
  los = [TMovToHi 0w 4w; TMovToHi 1w 5w; TMovToHi 2w 6w; TMovToHi 3w 7w]
End

(* 39, the exit x: the pc from r0 and the fuel back into k. *)
Definition exit_code_def:
  exit_code =
    [TLslI 1w 7w 0w; TSubsI 1w 40w; TStr 0w 1w 0w; TMovI 2w 0w; TStr 2w 1w 1w; TStr 6w 1w 2w; TMovFromHi 2w 1w;
     TStr 2w 1w 3w]
End

Definition ld_ops_def:
  ld_ops =
    [TLslI 7w 0w 0w; TAddsI 7w 40w; TLdr 6w 0w 2w; TLdr 1w 0w 3w; TMovToHi 1w 1w; TLdr 1w 0w 8w; TMovToHi 0w 1w;
     TLdr 1w 0w 9w; TMovToHi 2w 1w; TLdr 1w 0w 1w; TLdr 0w 0w 0w; TRsbs 3w 1w]
End

Theorem offs[local]:
  (w2w (0w : word5) : word32) << 2 = 0w /\ (w2w (1w : word5) : word32) << 2 = 4w /\
  (w2w (2w : word5) : word32) << 2 = 8w /\ (w2w (3w : word5) : word32) << 2 = 12w /\
  (w2w (8w : word5) : word32) << 2 = 32w /\ (w2w (9w : word5) : word32) << 2 = 36w
Proof
  EVAL_TAC
QED

Theorem k_al[local]:
  aligned 2 (k : word32) ==>
  aligned 2 (k + 0w) /\ aligned 2 (k + 4w) /\ aligned 2 (k + 8w) /\ aligned 2 (k + 12w) /\ aligned 2 (k + 32w) /\
  aligned 2 (k + 36w) /\ aligned 2 (k + 40w)
Proof
  rewrite_tac [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

Theorem ld_run:
  code_at ts.mem ts.pc ld_ops /\ ts.r 0w = k /\ aligned 2 k ==>
  truns ld_ops ts /\ (trun ld_ops ts).pc = ts.pc + 24w /\ (trun ld_ops ts).mem = ts.mem /\
  (trun ld_ops ts).r 7w = k + 40w /\ (trun ld_ops ts).r 6w = mword ts.mem (k + 8w) /\
  (trun ld_ops ts).r 0w = mword ts.mem k /\
  (trun ld_ops ts).h 0w = mword ts.mem (k + 32w) /\ (trun ld_ops ts).h 1w = mword ts.mem (k + 12w) /\
  (trun ld_ops ts).h 2w = mword ts.mem (k + 36w) /\
  (trun ld_ops ts).c_ok /\ ((trun ld_ops ts).c <=> mword ts.mem (k + 4w) = 0w)
Proof
  (strip_tac) >>
  (imp_res_tac k_al) >>
  (assume_tac offs) >>
  (qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE run_ss [ld_ops_def, code_at_def, addr_norm, wordsTheory.word_add_n2w])) >>
  (rewrite_tac [ld_ops_def]) >>
  (run_tac) >>
  (full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws)) >>
  (fs [wordsTheory.WORD_ADD_0]) >>
  (simp_tac std_ss awc_rws) >>
  (BBLAST_TAC)
QED

Theorem half_ww:
  a <> b /\ a + 1w <> b /\ a + 2w <> b /\ a + 3w <> b /\ a <> b + 1w /\ a + 1w <> b + 1w /\ a + 2w <> b + 1w /\
  a + 3w <> b + 1w /\ half_at m b h ==> half_at (write_word m a v) b h
Proof
  rw [half_at_def, write_word_def] >> asm_simp_tac (srw_ss()) [combinTheory.APPLY_UPDATE_THM]
QED

val seg_fin = [full_simp_tac (srw_ss() ++ wordsLib.WORD_ss) (awc_fst :: awc_rws), rpt conj_tac,
               TRY (qpat_x_assum `aligned 2 k` mp_tac >> rewrite_tac [alignmentTheory.aligned_extract] >> BBLAST_TAC)];

Theorem exit_run:
  code_at ts.mem ts.pc exit_code /\ ts.r 7w = k + 40w /\ aligned 2 k /\ 16w <=+ ts.pc - k /\ 16w <=+ k - ts.pc ==>
    truns exit_code ts /\ (trun exit_code ts).pc = ts.pc + 16w /\ (trun exit_code ts).h = ts.h /\
    (trun exit_code ts).mem =
      write_word (write_word (write_word (write_word ts.mem k (ts.r 0w)) (k + 4w) 0w) (k + 8w) (ts.r 6w)) (k + 12w) (ts.h 1w)
Proof
  (strip_tac) >>
  (assume_tac offs) >>
  (qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE run_ss [exit_code_def, code_at_def, addr_norm, wordsTheory.word_add_n2w])) >>
  (rewrite_tac [exit_code_def]) >>
  (run_tac) >>
  (full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws)) >>
  (full_simp_tac (srw_ss() ++ wordsLib.WORD_ss) (awc_fst :: awc_rws)) >>
  (rpt conj_tac) >>
  (rpt strip_tac) >>
  (TRY (rpt (irule half_ww >> rpt conj_tac))) >>
  (TRY (first_assum ACCEPT_TAC)) >>
  (TRY (rpt (qpat_x_assum `16w <=+ _` mp_tac) >> BBLAST_TAC >> NO_TAC)) >>
  (TRY (qpat_x_assum `aligned 2 k` mp_tac >> rewrite_tac [alignmentTheory.aligned_extract] >> BBLAST_TAC))
QED

