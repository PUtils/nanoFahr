(* Backend P, NTL to 32-bit PowerPC (docs/design/translator-ppc.md): straight-line code with loads and stores.

   run_sl runs a list of alu instructions, lwz and stw on the general registers and memory, as a function: NONE when an access is
   unaligned, touches a byte the model has no value for, or would store into a protected byte, prot, which holds the code. nexts_sl:
   PPC_NEXT runs the list from its encoding at an aligned pc to the same registers and memory, the pc after it. *)
Theory ppcSl
Ancestors
  ppcStep ppcEnc ppc_ ppc_opsem ppc_seq_monad bit_list
Libs
  wordsLib blastLib

(* Aligned to 4 bytes. Kept as a name so that the simplifier leaves it as stated. *)
Definition al4_def:
  al4 (x : word32) <=> x && 3w = 0w
End

Theorem al4_add4:
  al4 x ==> al4 (x + 4w)
Proof
  rw [al4_def] >> pop_assum mp_tac >> BBLAST_TAC
QED

(* The word at a, big-endian, when its four bytes are known. *)
Definition get_word_def:
  get_word (m : word32 -> word8 option) a : word32 =
    ((THE (m a) @@ THE (m (a + 1w))) : word16) @@ ((THE (m (a + 2w)) @@ THE (m (a + 3w))) : word16)
End

Definition sl_def:
  sl prot i ((g : ppc_reg -> word32), (m : word32 -> word8 option)) =
    case i of
    | Plwz d k a =>
        let x = ea g a k in
        if al4 x /\ mapped m x then SOME ((PPC_IR d =+ get_word m x) g, m) else NONE
    | Pstw s k a =>
        let x = ea g a k in
        if al4 x /\ mapped m x /\ ~prot x /\ ~prot (x + 1w) /\ ~prot (x + 2w) /\ ~prot (x + 3w)
        then SOME (g, put_word m x (g (PPC_IR s))) else NONE
    | _ => case alu i of SOME (d, f) => SOME ((PPC_IR d =+ f g) g, m) | NONE => NONE
End

Definition run_sl_def:
  run_sl prot [] s = SOME s /\
  run_sl prot (i :: is) s = case sl prot i s of NONE => NONE | SOME s' => run_sl prot is s'
End

Definition sl_ok_def:
  sl_ok i <=> dec_ok i /\ ((?d k a. i = Plwz d k a) \/ (?s k a. i = Pstw s k a) \/ IS_SOME (alu i))
End

(* The bytes from a on, n of them, are all protected. *)
Definition prot_rng_def:
  prot_rng prot (a : word32) n <=> !j. j < n ==> prot (a + n2w j)
End

Theorem word_at_get:
  word_at m a v ==> mapped m a /\ get_word m a = v
Proof
  rw [word_at_def, mapped_def, get_word_def] >> BBLAST_TAC
QED

Theorem ea_pc:
  ea ((PPC_PC =+ x) g) a k = ea g a k
Proof
  rw [ea_def, rz_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem sl_pc:
  sl prot i ((PPC_PC =+ x) g, m) = OPTION_MAP (\(g, m). ((PPC_PC =+ x) g, m)) (sl prot i (g, m))
Proof
  Cases_on `i` >> simp [sl_def, ea_pc, LET_THM, alu_def, rz_def, combinTheory.APPLY_UPDATE_THM] >> rw [] >>
  simp [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw [] >> fs []
QED

Theorem run_sl_pc:
  !is g m. run_sl prot is ((PPC_PC =+ x) g, m) = OPTION_MAP (\(g, m). ((PPC_PC =+ x) g, m)) (run_sl prot is (g, m))
Proof
  Induct >> rw [run_sl_def, sl_pc] >> Cases_on `sl prot h (g, m)` >> simp [] >> PairCases_on `x'` >> simp []
QED

Theorem mapped_word_at:
  mapped m a ==> word_at m a (get_word m a)
Proof
  rw [mapped_def, word_at_def, get_word_def, optionTheory.IS_SOME_EXISTS] >> simp [] >> BBLAST_TAC
QED

Theorem put_word_out:
  b <> a /\ b <> a + 1w /\ b <> a + 2w /\ b <> a + 3w ==> put_word m a v b = m b
Proof
  rw [put_word_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem code_at_put:
  !is c. code_at m c is /\ prot_rng prot c (4 * LENGTH is) /\ ~prot a /\ ~prot (a + 1w) /\ ~prot (a + 2w) /\ ~prot (a + 3w) ==>
    code_at (put_word m a v) c is
Proof
  Induct >> rw [code_at_def, prot_rng_def] >| [
    fs [word_at_def] >>
    `!j. j < 4 ==> put_word m a v (c + n2w j) = m (c + n2w j)` by
      (rpt strip_tac >> irule put_word_out >> rpt conj_tac >> CCONTR_TAC >> fs [] >>
       first_x_assum (qspec_then `j` mp_tac) >> simp [] >> metis_tac []) >>
    pop_assum (fn th => map_every (fn j => assume_tac (SIMP_RULE (srw_ss ()) [] (Q.SPEC j th))) [`0`, `1`, `2`, `3`]) >>
    fs [wordsTheory.WORD_ADD_0],
    first_x_assum irule >> simp [prot_rng_def] >> rpt strip_tac >>
    first_x_assum (qspec_then `j + 4` mp_tac) >> simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]]
QED

Theorem step_exec4:
  dec_ok i /\ al4 (r PPC_PC) /\ word_at m (r PPC_PC) (enc i) /\ ppc_exec_instr iiid_dummy i (r, st, m) = SOME ((), s') ==>
  PPC_NEXT (r, st, m) = SOME s'
Proof
  rw [al4_def] >> irule step_exec >> simp [] >> qexists_tac `i` >> simp []
QED

Theorem sl_alu:
  alu i = SOME (d, f) ==> sl prot i (g, m) = SOME ((PPC_IR d =+ f g) g, m)
Proof
  Cases_on `i` >> simp [alu_def, sl_def] >> rw [] >> simp []
QED

Theorem sl_step:
  sl_ok i /\ al4 (g PPC_PC) /\ word_at m (g PPC_PC) (enc i) /\ sl prot i (g, m) = SOME (g1, m1) ==>
  ?st1. PPC_NEXT (g, st, m) = SOME ((PPC_PC =+ g PPC_PC + 4w) g1, st1, m1)
Proof
  rw [sl_ok_def] >| [
    fs [sl_def, LET_THM] >> rpt BasicProvers.VAR_EQ_TAC >> qexists_tac `st` >>
    irule step_exec4 >> simp [] >> qexists_tac `Plwz d k a` >> fs [al4_def] >> irule exec_lwz >> fs [al4_def, mapped_word_at],
    fs [sl_def, LET_THM] >> rpt BasicProvers.VAR_EQ_TAC >> qexists_tac `st` >>
    irule step_exec4 >> simp [] >> qexists_tac `Pstw s k a` >> fs [al4_def] >> irule exec_stw >> fs [al4_def],
    fs [optionTheory.IS_SOME_EXISTS] >> PairCases_on `x` >> drule sl_alu >> strip_tac >> fs [] >>
    rpt BasicProvers.VAR_EQ_TAC >> irule step_alu >> fs [al4_def] >> qexists_tac `i` >> simp []]
QED

Theorem sl_keeps_pc:
  sl_ok i /\ sl prot i (g, m) = SOME (g1, m1) ==> g1 PPC_PC = g PPC_PC
Proof
  rw [sl_ok_def] >| [
    fs [sl_def, LET_THM] >> rpt BasicProvers.VAR_EQ_TAC >> simp [combinTheory.APPLY_UPDATE_THM],
    fs [sl_def, LET_THM] >> rpt BasicProvers.VAR_EQ_TAC >> simp [],
    fs [optionTheory.IS_SOME_EXISTS] >> PairCases_on `x` >> drule sl_alu >> strip_tac >> fs [] >> rpt BasicProvers.VAR_EQ_TAC >> simp [combinTheory.APPLY_UPDATE_THM]]
QED

Theorem sl_mem:
  sl_ok i /\ sl prot i (g, m) = SOME (g1, m1) ==>
  m1 = m \/ ?x v. m1 = put_word m x v /\ ~prot x /\ ~prot (x + 1w) /\ ~prot (x + 2w) /\ ~prot (x + 3w)
Proof
  rw [sl_ok_def] >| [
    fs [sl_def, LET_THM],
    fs [sl_def, LET_THM] >> rpt BasicProvers.VAR_EQ_TAC >> metis_tac [],
    fs [optionTheory.IS_SOME_EXISTS] >> PairCases_on `x` >> drule sl_alu >> strip_tac >> fs [] >> rpt BasicProvers.VAR_EQ_TAC]
QED

Theorem prot_rng_4:
  prot_rng prot a (4 * SUC n) ==> prot_rng prot (a + 4w) (4 * n)
Proof
  rw [prot_rng_def] >> first_x_assum (qspec_then `j + 4` mp_tac) >>
  simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem nexts_sl:
  !is g m g' m' st.
    EVERY sl_ok is /\ al4 (g PPC_PC) /\ code_at m (g PPC_PC) is /\ prot_rng prot (g PPC_PC) (4 * LENGTH is) /\
    run_sl prot is (g, m) = SOME (g', m') ==>
    ?st'. nexts (LENGTH is) (g, st, m) = SOME ((PPC_PC =+ g PPC_PC + n2w (4 * LENGTH is)) g', st', m')
Proof
  Induct >- (rw [nexts_def, run_sl_def] >> simp [combinTheory.UPDATE_APPLY_IMP_ID, wordsTheory.WORD_ADD_0]) >>
  rpt gen_tac >> rename1 `i :: is` >> rewrite_tac [run_sl_def, code_at_def, listTheory.EVERY_DEF, listTheory.LENGTH] >>
  strip_tac >> Cases_on `sl prot i (g, m)` >> fs [] >> PairCases_on `x` >>
  drule_all sl_step >> disch_then (qspec_then `st` strip_assume_tac) >>
  drule_all sl_keeps_pc >> strip_tac >>
  rewrite_tac [nexts_def] >> asm_rewrite_tac [] >> simp_tac std_ss [optionTheory.option_case_def] >>
  first_x_assum (qspecl_then [`(PPC_PC =+ g PPC_PC + 4w) x0`, `x1`, `(PPC_PC =+ g PPC_PC + 4w) g'`, `m'`, `st1`] mp_tac) >>
  impl_tac >- (
    simp [combinTheory.APPLY_UPDATE_THM, run_sl_pc, al4_add4] >> conj_tac
    >- (drule_all sl_mem >> strip_tac >> fs [] >> irule code_at_put >> simp [] >> qexists_tac `prot` >>
        simp [] >> irule prot_rng_4 >> simp [])
    >> irule prot_rng_4 >> simp []) >>
  strip_tac >> qexists_tac `st'` >> asm_rewrite_tac [] >>
  simp [combinTheory.UPDATE_EQ, arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem run_sl_append:
  !xs s. run_sl prot (xs ++ ys) s = case run_sl prot xs s of NONE => NONE | SOME s' => run_sl prot ys s'
Proof
  Induct >> rw [run_sl_def] >> Cases_on `sl prot h s` >> simp []
QED

Theorem run_sl_alus:
  !is g. EVERY alu_ok is ==> run_sl prot is (g, m) = SOME (run_alu is g, m)
Proof
  Induct >> rw [run_sl_def, run_alu_def, alu_ok_def] >> fs [alu_ok_def, optionTheory.IS_SOME_EXISTS] >>
  PairCases_on `x` >> drule sl_alu >> strip_tac >> fs [alu_upd_def]
QED

(* No cheat and no oracle, for every theorem of this theory. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          (DB.thms "-");
