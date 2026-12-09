(* What from_word_0 gives for a Pancake program, at any target, is what compile_prog_max, the function pan_to_target_compile_semantics
   is stated for, gives. backend_asm's from_word_0 is the form CakeML evaluates (cv_compute); each target's backend theory (x64Backend,
   riscvBackend) links its specialised from_word_0_<t> to it, and this to compile_prog_max. arm8Backend proves the same for Arm64 alone. *)
Theory panBackend
Ancestors
  backend backend_asm pan_to_targetProof
Libs
  preamble

(* ---- From backend_asm's from_word_0 to backend's: backend_asm's own lemmas, which it keeps local, restated ---- *)

Theorem from_lab_thm[local]:
  backend_asm$from_lab asm_conf c names p bm =
  SOME (bytes,bytes_len,bm1,bm1_len,ffi_names,shmem_len,syms,conf_str) ⇒
  ∃c1.
    backend$from_lab asm_conf c names p bm = SOME (bytes,bm1,c1) ∧
    ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧
    syms = c1.symbols ∧ LENGTH bytes = bytes_len ∧ LENGTH bm1 = bm1_len ∧
    LENGTH c1.lab_conf.shmem_extra = shmem_len ∧ conf_str = encode_backend_config c1
Proof
  gvs [backend_asmTheory.from_lab_def,backendTheory.from_lab_def]
  \\ gvs [backend_asmTheory.attach_bitmaps_def |> DefnBase.one_line_ify NONE, AllCaseEqs()] \\ rw []
  \\ gvs [backend_asmTheory.compile_lab_def,backend_asmTheory.lab_to_target_def,
          lab_to_targetTheory.compile_def, lab_to_targetTheory.compile_lab_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ pop_assum kall_tac
  \\ gvs [AllCaseEqs()]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [backendTheory.attach_bitmaps_def]
QED

Theorem from_stack_thm[local]:
  backend_asm$from_stack asm_conf c names p bm =
  SOME (bytes,bytes_len,bm1,bm1_len,ffi_names,shmem_len,syms,conf_str) ⇒
  ∃c1.
    backend$from_stack asm_conf c names p bm = SOME (bytes,bm1,c1) ∧
    ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧
    syms = c1.symbols ∧ LENGTH bytes = bytes_len ∧ LENGTH bm1 = bm1_len ∧
    LENGTH c1.lab_conf.shmem_extra = shmem_len ∧ conf_str = encode_backend_config c1
Proof
  gvs [backend_asmTheory.from_stack_def,backendTheory.from_stack_def] \\ rw []
  \\ drule from_lab_thm \\ strip_tac \\ gvs []
QED

Theorem word_to_word_inlogic_thm[local]:
  word_to_word_inlogic asm_conf c.word_to_word_conf p = SOME (col,prog) ⇒
  word_to_word$compile c.word_to_word_conf asm_conf p = (col,prog)
Proof
  gvs [word_to_word_inlogic_def,word_to_wordTheory.compile_def]
  \\ pairarg_tac \\ gvs [AllCaseEqs()] \\ rw []
  \\ last_x_assum kall_tac
  \\ pop_assum mp_tac
  \\ qspec_tac (‘ZIP (p,n_oracles)’,‘xs’)
  \\ qid_spec_tac ‘prog’
  \\ Induct_on ‘xs’
  \\ gvs [each_inlogic_def]
  \\ PairCases
  \\ gvs [each_inlogic_def,AllCaseEqs(),word_alloc_inlogic_def]
  \\ rpt strip_tac \\ gvs []
  \\ gvs [word_to_wordTheory.full_compile_single_def]
  \\ gvs [word_to_wordTheory.compile_single_def]
  \\ rw [] \\ gvs [word_allocTheory.word_alloc_def]
QED

(* ---- What compile_prog_max gives ---- *)

(* from_stack reads the stack, data and label configurations, not the word ones. *)
Theorem from_stack_confs[local]:
  backend$from_stack asm_conf c' names p bm = SOME (bytes, bm1, c1) /\
  c'.stack_conf = c.stack_conf /\ c'.data_conf = c.data_conf /\ c'.lab_conf = c.lab_conf ==>
  ?c2. backend$from_stack asm_conf c names p bm = SOME (bytes, bm1, c2) /\ c2.lab_conf = c1.lab_conf
Proof
  simp[backendTheory.from_stack_def, backendTheory.from_lab_def, DefnBase.one_line_ify NONE backendTheory.attach_bitmaps_def] >>
  strip_tac >> fs[] >> every_case_tac >> gvs[]
QED

Theorem compile_prog_max_from_word_0:
  backend_asm$from_word_0 mc.target.config (c, pan_to_word$compile_prog mc.target.config.ISA prog, LN) =
    SOME (bytes,bytes_len,bm,bm_len,ffi_names,shmem_len,syms,conf_str) /\ ~c.stack_conf.perf_calls ==>
  ?c1. FST (compile_prog_max c mc prog) = SOME (bytes, bm, c1) /\
       ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) /\
       LENGTH c1.lab_conf.shmem_extra = shmem_len
Proof
  strip_tac >> qpat_x_assum `backend_asm$from_word_0 _ _ = _` mp_tac >>
  simp[backend_asmTheory.from_word_0_def, backend_asmTheory.from_word_def, AllCaseEqs()] >> strip_tac >>
  rpt (pairarg_tac >> gvs[]) >>
  imp_res_tac word_to_word_inlogic_thm >> gvs[] >> drule from_stack_thm >> strip_tac >>
  simp[compile_prog_max_def] >>
  qpat_x_assum `from_stack _ _ _ _ _ = SOME (_,_,_)` assume_tac >>
  drule from_stack_confs >> disch_then (qspec_then `c` mp_tac) >> simp[] >> strip_tac >> simp[]
QED
