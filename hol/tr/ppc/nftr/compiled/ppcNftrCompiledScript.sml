(* nftr_semantics and nftr_thm carried to the machine code. nftr-ppc, compiled to Arm64 in the logic (ppcNftrCompile) and started in
   a machine state that CakeML's start-up code has set up, writes what the HOL function nftr says, or stops early for lack of stack or
   heap. For a file the machine's parse accepts, that is the bytes of ppc_bytes for the file's program: the prologue, the body
   ppc_run_correct is about, and the epilogue. *)
Theory ppcNftrCompiled
Ancestors
  semanticsProps backendProof arm8_configProof file ppcRun ppcEmit ppcFbytes ppcNftr ppcNftrProg ppcNftrCompile
Libs
  preamble

(* What a run leaves, with no argument and a file the machine's parse accepts: on standard output, the bytes of
   ppc_bytes. *)
Theorem nftr_fs_code:
  parse no_limits (MAP (n2w o ORD) text) = Accepted im ==>
  ?res. nftr_fs [c:mlstring] fs text = add_stdout (fastForwardFD fs 0) res /\
        MAP (n2w o ORD) (explode res) = ppc_bytes (loaded_prog (MAP (n2w o ORD) text) im)
Proof
  strip_tac >> `sbytes (implode text) = MAP (n2w o ORD) text` by simp [sbytes_def] >>
  `?res. nftr (implode text) = INR res` by (irule nftr_accepts >> simp []) >>
  drule nftr_thm >> strip_tac >> gvs [sbytes_def] >> simp [nftr_fs_def] >> metis_tac []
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

(* The two together. nftr-ppc, the bytes of nftr-ppc.S, run with no argument and a file the machine's parse accepts on standard
   input, either stops early for lack of stack or heap, or ends with success, having written on standard output the bytes of
   ppc_bytes for the file's program. What is assumed is how the loader and CakeML's start-up code set up the machine (installed), the machine's
   configuration, and that the file system is well formed. *)
Theorem nftr_compiled_correct:
  is_arm8_machine_config mc /\
  installed code cbspace data data_sp info.lab_conf.ffi_names (heap_regs arm8_backend_config.stack_conf.reg_names) mc
    info.lab_conf.shmem_extra ms /\
  wfcl [c:mlstring] /\ wfFS fs /\ STD_streams fs /\ stdin_content fs = SOME text /\
  parse no_limits (MAP (n2w o ORD) text) = Accepted im ==>
  ?io_events res.
    machine_sem mc (basis_ffi ext [c] fs) ms SUBSET extend_with_resource_limit {Terminate Success io_events} /\
    extract_fs ext ([c], fs) io_events = SOME (add_stdout (fastForwardFD fs 0) res) /\
    MAP (n2w o ORD) (explode res) = ppc_bytes (loaded_prog (MAP (n2w o ORD) text) im)
Proof
  strip_tac >> mp_tac (Q.INST [`cl` |-> `[c]`] nftr_compiled_thm) >> asm_rewrite_tac [] >> strip_tac >>
  mp_tac nftr_fs_code >> asm_rewrite_tac [] >> strip_tac >>
  qexistsl [`nftr_io_events ext [c] fs text`, `res`] >> asm_rewrite_tac [] >> fs []
QED

val _ = check_thm nftr_compiled_correct;

(* No cheat and no oracle, for every theorem of this theory. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          (DB.thms "-");
