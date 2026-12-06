(* NTL to IA-32 (docs/design/translator-ia32.md): runs of code. run_correct: n instructions of code laid out at base, run by arun
   from abs ebp s, are n steps of the model from s, to a state whose abs is arun's, with no byte outside the register block changed
   and the code still in place. *)
Theory ia32Run
Ancestors
  words ia32Ins ia32Step x86_ x86_icache x86_seq_monad x86_opsem x86_ast x86_coretypes
Libs
  wordsLib

Definition ia32_next_def:
  ia32_next s t <=> X86_NEXT s = SOME t
End

Theorem add_one_suc:
  !a : word32 k. a + 1w + n2w k = a + n2w (SUC k)
Proof
  rpt gen_tac >> rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  AP_TERM_TAC >> AP_TERM_TAC >> decide_tac
QED

Theorem bytes_at_EL:
  !bs a s. bytes_at s a bs <=> !k. k < LENGTH bs ==> XREAD_INSTR (a + n2w k) s = SOME (EL k bs)
Proof
  Induct >> asm_rewrite_tac [bytes_at_def, listTheory.LENGTH, prim_recTheory.NOT_LESS_0] >>
  rpt gen_tac >> eq_tac >> rpt strip_tac
  >- (Cases_on `k` >> fs [WORD_ADD_0, add_one_suc])
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp [WORD_ADD_0])
  >> first_x_assum (qspec_then `SUC k` mp_tac) >> fs [add_one_suc]
QED

(* The code's bytes at base, none of them in the register block. *)
Definition code_ok_def:
  code_ok ebp base bs s <=>
    bytes_at s base bs /\ !k j. k < LENGTH bs /\ j < 128 ==> base + n2w k <> ebp + n2w j
End

Theorem code_frame:
  code_ok ebp base bs s /\ frame ebp s t ==> code_ok ebp base bs t
Proof
  rw [code_ok_def, bytes_at_EL] >> metis_tac [frame_instr]
QED

Theorem code_fetch:
  code_ok ebp base (bytes is) s /\ fetch is (w2n (XREAD_EIP s - base)) = SOME i ==> bytes_at s (XREAD_EIP s) (enc i)
Proof
  rw [code_ok_def, bytes_at_EL] >> drule fetch_bytes >> strip_tac >>
  qabbrev_tac `off = w2n (XREAD_EIP s - base)` >>
  `XREAD_EIP s = base + n2w off` by simp [Abbr `off`] >>
  qpat_x_assum `!k. k < LENGTH (bytes is) ==> _` (qspec_then `off + k` mp_tac) >>
  qpat_x_assum `!k. k < LENGTH (enc i) ==> _` (qspec_then `k` mp_tac) >>
  asm_rewrite_tac [GSYM word_add_n2w, WORD_ADD_ASSOC] >> rw [] >> fs [] >> metis_tac [arithmeticTheory.ADD_COMM]
QED

Theorem aexec_keeps:
  aexec i A = SOME A' ==> A'.R EBP = A.R EBP /\ A'.R ESI = A.R ESI /\ A'.R EDI = A.R EDI /\ A'.R ESP = A.R ESP
Proof
  Cases_on `i` >> rw [aexec_def, scratch_def, put_def, bop_do_def, combinTheory.APPLY_UPDATE_THM, AllCaseEqs ()] >>
  rw [combinTheory.APPLY_UPDATE_THM] >> BasicProvers.EVERY_CASE_TAC >> fs [combinTheory.APPLY_UPDATE_THM]
QED

(* n instructions of the code at base, run from a state whose block and code are in place, are n steps of the model to a state
   whose abs is arun's, with no byte outside the block changed. *)
Theorem run_correct:
  !n s A'. arun n base is (abs ebp s) = SOME A' /\ XREAD_REG EBP s = ebp /\ blk_ok ebp s /\ code_ok ebp base (bytes is) s ==>
           ?t. NRC ia32_next n s t /\ abs ebp t = A' /\ blk_ok ebp t /\ code_ok ebp base (bytes is) t /\ frame ebp s t
Proof
  Induct
  >- rw [arun_def, frame_refl] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `arun _ _ _ _ = _` mp_tac >> rewrite_tac [arun_def] >>
  `(abs ebp s).E = XREAD_EIP s` by simp [abs_def] >> pop_assum SUBST1_TAC >>
  Cases_on `fetch is (w2n (XREAD_EIP s - base))` >>
  asm_rewrite_tac [optionTheory.option_case_def, optionTheory.NOT_NONE_SOME] >>
  BETA_TAC >> rename1 `fetch _ _ = SOME i` >>
  Cases_on `aexec i (abs ebp s)` >> asm_rewrite_tac [optionTheory.option_case_def, optionTheory.NOT_NONE_SOME] >>
  BETA_TAC >> rename1 `aexec i _ = SOME A1` >> strip_tac >>
  drule_all code_fetch >> strip_tac >>
  `?t. X86_NEXT s = SOME t /\ abs ebp t = A1 /\ blk_ok ebp t /\ frame ebp s t` by metis_tac [ins_step] >>
  `XREAD_REG EBP t = ebp` by
    (drule aexec_keeps >> qpat_x_assum `abs ebp t = A1` (SUBST_ALL_TAC o GSYM) >> simp [abs_def]) >>
  `code_ok ebp base (bytes is) t` by metis_tac [code_frame] >>
  first_x_assum (qspecl_then [`t`, `A'`] mp_tac) >> impl_tac >- fs [] >> strip_tac >>
  qexists_tac `t'` >> rw [arithmeticTheory.NRC]
  >- (qexists_tac `t` >> simp [ia32_next_def])
  >> metis_tac [frame_trans]
QED
