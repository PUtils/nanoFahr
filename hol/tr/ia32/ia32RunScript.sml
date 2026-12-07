(* NTL to IA-32 (docs/design/translator-ia32.md): runs of code. run_correct: n instructions of code laid out at base, run by arun
   from abs ebp cr s, are n steps of the model from s, to a state whose abs is arun's, with the code still in place. The code sits
   in memory that can be read and executed, inside the code region cr and outside the register block; the instruction cache holds
   nothing for it or the same bytes. None of its instructions may write EBP (keeps_ebp), so the block stays where it is. *)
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

(* A byte of code: in memory with its permissions, and the cache empty there or holding the same. *)
Definition code_byte_def:
  code_byte s a b <=>
    ?p. xm s a = SOME (b, p) /\ {Xread; Xexecute} SUBSET p /\ (xi s a = NONE \/ xi s a = xm s a)
End

Definition code_ok_def:
  code_ok ebp cr base bs s <=>
    !k. k < LENGTH bs ==> cr (base + n2w k) /\ ~inblk ebp (base + n2w k) /\ code_byte s (base + n2w k) (EL k bs)
End

Theorem code_byte_instr:
  code_byte s a b ==> XREAD_INSTR a s = SOME b
Proof
  PairCases_on `s` >> rw [code_byte_def, xm_def, xi_def, XREAD_INSTR_def] >> simp []
QED

Theorem code_frame:
  code_ok ebp cr base bs s /\ frame ebp cr s t ==> code_ok ebp cr base bs t
Proof
  rw [code_ok_def, frame_def, code_byte_def] >> res_tac >> fs [] >> metis_tac []
QED

Theorem code_fetch:
  code_ok ebp cr base (bytes is) s /\ fetch is (w2n (XREAD_EIP s - base)) = SOME i ==> bytes_at s (XREAD_EIP s) (enc i)
Proof
  strip_tac >> drule fetch_bytes >> strip_tac >> qpat_x_assum `fetch _ _ = _` kall_tac >>
  qabbrev_tac `off = w2n (XREAD_EIP s - base)` >>
  `XREAD_EIP s = base + n2w off` by simp [Abbr `off`] >>
  pop_assum SUBST1_TAC >> qpat_x_assum `Abbrev _` kall_tac >>
  rewrite_tac [bytes_at_EL] >> rpt strip_tac >>
  qpat_x_assum `code_ok _ _ _ _ _` (mp_tac o REWRITE_RULE [code_ok_def]) >> disch_then (qspec_then `off + k` mp_tac) >>
  qpat_x_assum `!k. k < LENGTH (enc i) ==> _` (qspec_then `k` mp_tac) >>
  rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >> `off + k < LENGTH (bytes is)` by decide_tac >>
  asm_rewrite_tac [] >> rpt strip_tac >> irule code_byte_instr >> metis_tac []
QED

(* The instructions that may write EBP: a load into it and a pop into it. *)
Definition keeps_ebp_def:
  keeps_ebp i <=> case i of LdD r _ _ => r <> EBP | Pop r => r <> EBP | _ => T
End

Theorem aexec_ebp:
  aexec i A = SOME A' /\ keeps_ebp i ==> A'.R EBP = A.R EBP
Proof
  Cases_on `i` >>
  rw [aexec_def, keeps_ebp_def, scratch_def, put_def, bop_do_def, opd_do_def, wr4_def, wr1_def,
      combinTheory.APPLY_UPDATE_THM, AllCaseEqs ()] >>
  rw [combinTheory.APPLY_UPDATE_THM] >> BasicProvers.EVERY_CASE_TAC >> fs [combinTheory.APPLY_UPDATE_THM, wr4_def]
QED

Theorem fetch_mem:
  !is off i. fetch is off = SOME i ==> MEM i is
Proof
  Induct >> rw [fetch_def] >> metis_tac []
QED

Theorem run_correct:
  !n s A'. arun n base is (abs ebp cr s) = SOME A' /\ EVERY keeps_ebp is /\ XREAD_REG EBP s = ebp /\ blk_ok ebp s /\
           code_ok ebp cr base (bytes is) s ==>
           ?t. NRC ia32_next n s t /\ abs ebp cr t = A' /\ blk_ok ebp t /\ code_ok ebp cr base (bytes is) t /\
               frame ebp cr s t
Proof
  Induct
  >- rw [arun_def, frame_refl] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `arun _ _ _ _ = _` mp_tac >> rewrite_tac [arun_def] >>
  `(abs ebp cr s).E = XREAD_EIP s` by simp [abs_proj] >> pop_assum SUBST1_TAC >>
  Cases_on `fetch is (w2n (XREAD_EIP s - base))` >>
  asm_rewrite_tac [optionTheory.option_case_def, optionTheory.NOT_NONE_SOME] >>
  BETA_TAC >> rename1 `fetch _ _ = SOME i` >>
  Cases_on `aexec i (abs ebp cr s)` >> asm_rewrite_tac [optionTheory.option_case_def, optionTheory.NOT_NONE_SOME] >>
  BETA_TAC >> rename1 `aexec i _ = SOME A1` >> strip_tac >>
  drule_all code_fetch >> strip_tac >>
  `?t. X86_NEXT s = SOME t /\ abs ebp cr t = A1 /\ blk_ok ebp t /\ frame ebp cr s t` by metis_tac [ins_step] >>
  `keeps_ebp i` by metis_tac [fetch_mem, listTheory.EVERY_MEM] >>
  `XREAD_REG EBP t = ebp` by
    (drule_all aexec_ebp >> qpat_x_assum `abs ebp cr t = A1` (SUBST_ALL_TAC o GSYM) >> simp [abs_proj]) >>
  `code_ok ebp cr base (bytes is) t` by metis_tac [code_frame] >>
  first_x_assum (qspecl_then [`t`, `A'`] mp_tac) >> impl_tac >- fs [] >> strip_tac >>
  qexists_tac `t'` >> rw [arithmeticTheory.NRC]
  >- (qexists_tac `t` >> simp [ia32_next_def])
  >> metis_tac [frame_trans]
QED
