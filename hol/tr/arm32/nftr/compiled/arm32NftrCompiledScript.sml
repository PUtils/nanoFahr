(* nftr_semantics and nftr_thm carried to the machine code. nftr-arm32, compiled to Arm64 in the logic (arm32NftrCompile) and started in
   a machine state that CakeML's start-up code has set up, writes what the HOL function nftr says, or stops early for lack of stack or
   heap. For a file the machine's parse accepts, that is the code arm32_run_correct is about. *)
Theory arm32NftrCompiled
Ancestors
  semanticsProps backendProof arm8_configProof file arm32Run arm32Nftr arm32NftrProg arm32NftrCompile
Libs
  preamble

(* ---- What the function says of a file ---- *)

(* nftr-arm32 translates every file the machine's parse accepts, when the name is a C identifier. *)
Theorem nftr_accepts:
  name_ok nm /\ parse no_limits (sbytes s) = Accepted im ==> ?ls. nftr nm s = INR ls
Proof
  strip_tac >> simp [nftr_def] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> simp [] >> PairCases_on `y` >> simp []
QED

(* What a run leaves, for one argument and a file it accepts: on standard output, the bytecode and the words of arm32_run_correct. *)
Theorem nftr_fs_code:
  name_ok nm /\ parse no_limits (MAP (n2w o ORD) text) = Accepted im ==>
  ?cov cs ws.
    nftr_fs [c; nm] fs text =
      add_stdout (fastForwardFD fs 0)
        (concat (head nm ++ MAP line cs ++ marks nm im.i_code_len (w2n im.i_modules) ++ MAP line ws)) /\
    LENGTH cs = 2 * im.i_code_len /\
    (!i. i < LENGTH cs ==> EL i cs = le32 (MAP (n2w o ORD) text) (code_off im + 4 * i)) /\
    MAP n2w ws = arm32_words cov (loaded_prog (MAP (n2w o ORD) text) im)
Proof
  strip_tac >> `sbytes (implode text) = MAP (n2w o ORD) text` by simp [sbytes_def] >>
  `?ls. nftr nm (implode text) = INR ls` by (irule nftr_accepts >> simp []) >>
  drule nftr_thm >> strip_tac >> gvs [] >> simp [nftr_fs_def] >> metis_tac []
QED

(* ---- The machine code ---- *)

val nftr_io_events_def = new_specification ("nftr_io_events_def", ["nftr_io_events"],
  nftr_semantics |> Q.GENL [`ext`, `cl`, `fs`, `text`]
  |> SIMP_RULE bool_ss [SKOLEM_THM, Once (GSYM RIGHT_EXISTS_IMP_THM)]);

val (nftr_sem, nftr_output) = nftr_io_events_def |> SPEC_ALL |> UNDISCH_ALL |> CONJ_PAIR;
val (nftr_not_fail, nftr_sem_sing) = nftr_sem
  |> SRULE [nftr_compiled, ml_progTheory.prog_syntax_ok_semantics]
  |> MATCH_MP semantics_prog_Terminate_not_Fail |> CONJ_PAIR;

val compile_correct_applied =
  MATCH_MP compile_correct (cj 1 nftr_compiled)
  |> SIMP_RULE (srw_ss()) [LET_THM, ml_progTheory.init_state_env_thm, GSYM AND_IMP_INTRO]
  |> C MATCH_MP nftr_not_fail
  |> C MATCH_MP arm8_backend_config_ok
  |> REWRITE_RULE [nftr_sem_sing, AND_IMP_INTRO]
  |> REWRITE_RULE [Once (GSYM AND_IMP_INTRO)]
  |> C MATCH_MP (CONJ (UNDISCH arm8_machine_config_ok) (UNDISCH arm8_init_ok))
  |> DISCH (#1 (dest_imp (concl arm8_init_ok)))
  |> REWRITE_RULE [AND_IMP_INTRO];

Theorem nftr_compiled_thm =
  CONJ compile_correct_applied nftr_output
  |> DISCH_ALL
  |> check_thm;

(* The two together. nftr-arm32, the bytes of nftr-arm32.S, run with a C identifier as its argument and a file the machine's parse accepts on standard
   input, either stops early for lack of stack or heap, or ends with success, having written on standard output the file's bytecode, its
   length and its modules, and then the words of arm32_run_correct for the file's program. What is assumed is how the loader and CakeML's
   start-up code set up the machine (installed), the machine's configuration, and that the file system is well formed. *)
Theorem nftr_compiled_correct:
  is_arm8_machine_config mc /\
  installed code cbspace data data_sp info.lab_conf.ffi_names (heap_regs arm8_backend_config.stack_conf.reg_names) mc
    info.lab_conf.shmem_extra ms /\
  wfcl [c; nm] /\ wfFS fs /\ STD_streams fs /\ stdin_content fs = SOME text /\
  name_ok nm /\ parse no_limits (MAP (n2w o ORD) text) = Accepted im ==>
  ?io_events cov cs ws.
    machine_sem mc (basis_ffi ext [c; nm] fs) ms SUBSET extend_with_resource_limit {Terminate Success io_events} /\
    extract_fs ext ([c; nm], fs) io_events =
      SOME (add_stdout (fastForwardFD fs 0)
        (concat (head nm ++ MAP line cs ++ marks nm im.i_code_len (w2n im.i_modules) ++ MAP line ws))) /\
    LENGTH cs = 2 * im.i_code_len /\
    (!i. i < LENGTH cs ==> EL i cs = le32 (MAP (n2w o ORD) text) (code_off im + 4 * i)) /\
    MAP n2w ws = arm32_words cov (loaded_prog (MAP (n2w o ORD) text) im)
Proof
  strip_tac >> mp_tac (Q.INST [`cl` |-> `[c; nm]`] nftr_compiled_thm) >> asm_rewrite_tac [] >> strip_tac >>
  mp_tac nftr_fs_code >> asm_rewrite_tac [] >> strip_tac >>
  qexistsl [`nftr_io_events ext [c; nm] fs text`, `cov`, `cs`, `ws`] >> asm_rewrite_tac []
QED

val _ = check_thm nftr_compiled_correct;
