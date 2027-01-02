(* main_correct carried to the machine code. The runner, compiled to Arm64 in the logic (nfrunCompile), started in a machine state that
   CakeML's start-up code has set up, behaves as main_correct says nfrun.pnk does, or stops early for lack of stack or heap. This is
   CakeML's pan_to_target_compile_semantics at the bytes nfrunCompile computed, with its conditions on the program discharged and its
   Pancake start state shown to meet main_correct's hypotheses. What is left as hypotheses is how the loader and start-up code lay out
   the machine, as in every CakeML end-to-end theorem, and the C side's contract: its hosts, and what @args, @allow and @file give. *)
Theory nfrunCompiled
Ancestors
  nfrunCompile arm8Backend nfrunCode nfrunMain nfrunSafe pan_to_targetProof arm8_configProof stack_removeProof
  backendProof
Libs
  preamble

(* The configuration the bytes were computed with: CakeML's for Arm64, with the register allocation found outside the logic. *)
Definition nfrun_config_def:
  nfrun_config = set_oracle arm8_backend_config nfrun_oracle
End

(* What main does, as the machine sees it: the run nfrun_out describes, then @done, from ffi0, the FFI after the three input calls. *)
Definition nfrun_behaviour_def:
  nfrun_behaviour ab allow fb (ffi0 : 'ffi ffi_state) =
    case nfrun_out ieee_ops ab allow fb ffi0 of
      (out, ffi') =>
        case done_call ffi' out of
          FFI_return st' bs => Terminate Success st'.io_events
        | FFI_final e => Terminate (FFI_outcome e) ffi'.io_events
End

(* ---- Compilation succeeds, with the bytes computed in the logic ---- *)

Theorem nfrun_compile:
  is_arm8_machine_config mc ==>
  ?c'. FST (compile_prog_max nfrun_config mc nfrun_decls) = SOME (nfrun_bytes, nfrun_bitmaps, c')
Proof
  strip_tac >>
  `mc.target.config = arm8_config` by fs[is_arm8_machine_config_def, arm8_targetTheory.arm8_target_def] >>
  `~nfrun_config.stack_conf.perf_calls` by (simp[nfrun_config_def] >> EVAL_TAC) >>
  mp_tac (nfrun_from_word_0 |> REWRITE_RULE [GSYM nfrun_pan_to_word, GSYM nfrun_config_def]) >> strip_tac >>
  drule_then (drule_then strip_assume_tac) compile_prog_max_arm8 >> gvs[] >> metis_tac[]
QED

(* ---- The configuration ---- *)

Theorem nfrun_config_ok:
  is_arm8_machine_config mc ==>
  backend_config_ok mc.target.config nfrun_config /\ mc_conf_ok mc /\ mc_init_ok mc.target.config nfrun_config mc /\
  mc.target.config.ISA <> Ag32 /\ ~mc.target.config.big_endian /\
  OPTION_ALL (EVERY (\x. ?s. x = ExtCall s)) nfrun_config.lab_conf.ffi_names /\
  w2n (bytes_in_word : word64) * (2 * max_heap_limit (:64) nfrun_config.data_conf - 1) < dimword (:64)
Proof
  strip_tac >>
  `mc.target.config = arm8_config` by fs[is_arm8_machine_config_def, arm8_targetTheory.arm8_target_def] >>
  simp[arm8_machine_config_ok, nfrun_config_def, backendTheory.set_oracle_def, arm8_backend_config_ok] >>
  rpt conj_tac
  >- (drule arm8_init_ok >> simp[mc_init_ok_def])
  >> EVAL_TAC
QED

(* ---- The start state ---- *)

Theorem in_addresses:
  !n (a : word64) x. x IN addresses a n <=> ?i. i < n /\ x = a + n2w (8 * i)
Proof
  rw[addresses_thm, bytes_in_word_def, word_mul_n2w] >> eq_tac >> rw[] >> qexists_tac `i` >> simp[]
QED

Theorem words_in_addresses:
  y < 8 * n /\ y MOD 8 = 0 ==> (a : word64) + n2w y IN addresses a n
Proof
  rw[in_addresses] >> gvs[MOD_EQ_0_DIVISOR] >> qexists_tac `d` >> simp[]
QED

Theorem top_not_in_addresses:
  8 * n < dimword (:64) ==> (a : word64) + n2w (8 * n) NOTIN addresses a n
Proof
  rw[in_addresses, WORD_EQ_ADD_LCANCEL] >> strip_tac >>
  `8 * i < 18446744073709551616` by decide_tac >> fs[LESS_MOD]
QED

Theorem heap_fits:
  (b : word64) <+ p /\ nw = w2n (p + -1w * b) DIV 8 ==> w2n b + 8 * nw < 18446744073709551616
Proof
  strip_tac >> qpat_x_assum `nw = _` SUBST1_TAC >>
  `w2n (p + -1w * b) = w2n p - w2n b` by
    (`p + -1w * b = p - b` by simp[] >> pop_assum SUBST1_TAC >> irule word_sub_w2n >> simp[WORD_LOWER_IMP_LOWER_OR_EQ]) >>
  pop_assum SUBST1_TAC >>
  `w2n b < w2n p` by fs[WORD_LO] >>
  `8 * ((w2n p - w2n b) DIV 8) <= w2n p - w2n b` by
    (qspec_then `8` mp_tac DIVISION >> simp[] >> disch_then (qspec_then `w2n p - w2n b` mp_tac) >> decide_tac) >>
  `w2n p < 18446744073709551616` by (assume_tac (INST_TYPE [alpha |-> ``:64``] w2n_lt) >> fs[]) >> decide_tac
QED

(* ---- semantics_decls from main_correct ---- *)

Theorem nfrun_semantics:
  (s : (64, 'ffi) panSem$state).code = FEMPTY /\ aligned 3 s.base_addr /\ s.top_addr = s.base_addr + n2w (8 * nw) /\
  w2n s.base_addr + 8 * nw < 18446744073709551616 /\ (!y. y < 8 * nw /\ y MOD 8 = 0 ==> s.base_addr + n2w y IN s.memaddrs) /\
  (!x. x IN s.memaddrs ==> ?w. s.memory x = Word w) /\ s.be = F /\ host_ok s.ffi.oracle /\
  LENGTH ab = 64 /\ fills s.ffi.oracle «args» ab /\ fills s.ffi.oracle «allow» allow /\ fills s.ffi.oracle «file» fb /\
  le64 ab 48 = LENGTH fb /\ le64 ab 56 = LENGTH allow /\ LENGTH allow < 2 ** 56 /\ LENGTH fb < 2 ** 56 /\
  320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) <= 8 * nw /\
  (!i. parse (args_lims ab) fb = Accepted i ==>
       ~word_bit 2 i.i_modules /\ i.i_io_cap < 2 ** 32 /\ i.i_mem_size < 2 ** 56 /\
       320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) + 8 * i.i_cap_count + 8 * ((i.i_io_cap + 31) DIV 8) +
         8 * ((i.i_io_cap + 23) DIV 8) + 8 * ((i.i_mem_size + 7) DIV 8) + 16 * i.i_code_len <= 8 * nw) ==>
  ?ffi0. ffi0.oracle = s.ffi.oracle /\ semantics_decls s «main» nfrun_decls = nfrun_behaviour ab allow fb ffi0
Proof
  strip_tac >>
  qabbrev_tac `k = 3 * LENGTH fb + 100 +
    (case parse (args_lims ab) fb of
       Accepted i => (312 + i.i_cap_count + 3 * i.i_io_cap) * (le64 ab 0 + 1) + 2 * i.i_cap_count + i.i_mem_size +
                     3 * i.i_code_len + 3 * LENGTH fb + 210
     | Rejected _ => 0)` >>
  qabbrev_tac `t = s with <| structs := []; code := nfrun_table; clock := k; locals := FEMPTY |>` >>
  qspecl_then [`t`, `nw`, `ab`, `allow`, `fb`] mp_tac (Q.GENL [`t`, `nw`, `ab`, `allow`, `fb`] main_correct) >>
  impl_tac
  >- (simp[Abbr `t`, nfrun_table_holds] >> rpt conj_tac
      >- (rpt strip_tac >> once_rewrite_tac[WORD_ADD_COMM] >> fs[])
      >- simp[Abbr `k`]
      >> rpt strip_tac >> fs[Abbr `k`]) >>
  strip_tac >> qexists_tac `ffi0` >> fs[Abbr `t`] >>
  Cases_on `nfrun_out ieee_ops ab allow fb ffi0` >> rename1 `_ = (out, ffi')` >> fs[main_end_def] >>
  Cases_on `done_call ffi' out` >> fs[outcome_def] >> gvs[] >>
  simp[nfrun_behaviour_def] >> irule (SIMP_RULE (srw_ss()) [] nfrun_semantics_decls) >> simp[] >> metis_tac[]
QED

(* ---- The two heap facts ---- *)

(* Pancake's memory holds only words: word_lab has the one constructor, Word. *)
Theorem pan_memory_words:
  !(m : 'a word -> 'a word_lab) x. ?w. m x = Word w
Proof
  rpt gen_tac >> Cases_on `m x` >> simp[]
QED

(* The heap's base is 8-byte aligned: pan_installed has CakeML's start-up leave the heap register, find_name reg_names 2, which
   mc_init_ok makes len_reg, byte aligned, and target_state_rel makes that register the machine's len_reg. *)
Theorem installed_base_aligned:
  is_arm8_machine_config mc /\
  pan_installed bytes cbspace bitmaps data_sp ffi_names (heap_regs nfrun_config.stack_conf.reg_names) mc shmem_extra ms
    p_mem p_dom sdm ==>
  aligned 3 (mc.target.get_reg ms mc.len_reg)
Proof
  strip_tac >> drule nfrun_config_ok >> strip_tac >>
  gs[backendProofTheory.mc_init_ok_def, backendProofTheory.heap_regs_def] >>
  qpat_x_assum `find_name _ 2 = _` (fn th => fs[th]) >>
  gs[pan_installed_def, targetSemTheory.good_init_state_def, asmPropsTheory.target_state_rel_def,
     alignmentTheory.byte_aligned_def] >>
  `mc.target.get_reg ms mc.len_reg = t.regs mc.len_reg` by
    (first_x_assum irule >> fs[is_arm8_machine_config_def, arm8_targetTheory.arm8_target_def, arm8_targetTheory.arm8_config_def]) >>
  fs[]
QED

(* ---- The theorem ---- *)

Theorem nfrun_compiled_correct:
  is_arm8_machine_config mc ==>
  ?c'. FST (compile_prog_max nfrun_config mc nfrun_decls) = SOME (nfrun_bytes, nfrun_bitmaps, c') /\
  !ms (s : (64, 'ffi) panSem$state) nw ab allow fb cbspace data_sp.
    (* How the loader and CakeML's start-up code leave the machine and the heap: pan_to_target_compile_semantics's hypotheses. *)
    s.code = FEMPTY /\ s.locals = FEMPTY /\ s.globals = FEMPTY /\ s.eshapes = FEMPTY /\
    0w <+ mc.target.get_reg ms mc.len_reg /\ mc.target.get_reg ms mc.len_reg <+ mc.target.get_reg ms mc.ptr2_reg /\
    s.base_addr = mc.target.get_reg ms mc.len_reg /\
    nw = w2n (mc.target.get_reg ms mc.ptr2_reg + -1w * s.base_addr) DIV 8 /\
    s.top_addr = s.base_addr + bytes_in_word * n2w nw /\ s.memaddrs = addresses s.base_addr nw /\
    aligned 4 (mc.target.get_reg ms mc.ptr2_reg + -1w * mc.target.get_reg ms mc.len_reg) /\
    mc.target.get_reg ms mc.len_reg + bytes_in_word * n2w max_stack_alloc <=+ mc.target.get_reg ms mc.ptr2_reg /\
    mc.target.get_reg ms mc.ptr2_reg <=+ mc.target.get_reg ms mc.len2_reg - bytes_in_word * n2w max_stack_alloc /\
    w2n (mc.target.get_reg ms mc.ptr2_reg + -1w * mc.target.get_reg ms mc.len_reg) <=
      w2n (bytes_in_word : word64) * (2 * max_heap_limit (:64) nfrun_config.data_conf - 1) /\
    ~s.be /\
    pan_installed nfrun_bytes cbspace nfrun_bitmaps data_sp c'.lab_conf.ffi_names (heap_regs nfrun_config.stack_conf.reg_names)
      mc c'.lab_conf.shmem_extra ms (wlab_wloc o s.memory) s.memaddrs s.sh_memaddrs /\
    (* The C side: its hosts, and what @args, @allow and @file give. *)
    host_ok s.ffi.oracle /\ LENGTH ab = 64 /\
    fills s.ffi.oracle «args» ab /\ fills s.ffi.oracle «allow» allow /\ fills s.ffi.oracle «file» fb /\
    le64 ab 48 = LENGTH fb /\ le64 ab 56 = LENGTH allow /\ LENGTH allow < 2 ** 56 /\ LENGTH fb < 2 ** 56 /\
    (* The file, and what it asks for, fit in the heap. *)
    320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) <= 8 * nw /\
    (!i. parse (args_lims ab) fb = Accepted i ==>
         ~word_bit 2 i.i_modules /\ i.i_io_cap < 2 ** 32 /\ i.i_mem_size < 2 ** 56 /\
         320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) + 8 * i.i_cap_count +
           8 * ((i.i_io_cap + 31) DIV 8) + 8 * ((i.i_io_cap + 23) DIV 8) + 8 * ((i.i_mem_size + 7) DIV 8) + 16 * i.i_code_len <= 8 * nw) ==>
    ?ffi0. ffi0.oracle = s.ffi.oracle /\
      machine_sem mc s.ffi ms SUBSET
        extend_with_resource_limit'
          (option_lt (SND (compile_prog_max nfrun_config mc nfrun_decls))
             (SOME (FST (read_limits mc.target.config nfrun_config mc ms))))
          {nfrun_behaviour ab allow fb ffi0}
Proof
  strip_tac >> drule nfrun_compile >> strip_tac >> qexists_tac `c'` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >> drule nfrun_config_ok >> strip_tac >>
  `aligned 3 s.base_addr` by (qpat_x_assum `s.base_addr = _` SUBST1_TAC >> irule installed_base_aligned >> metis_tac[]) >>
  `!x. x IN s.memaddrs ==> ?w. s.memory x = Word w` by simp[pan_memory_words] >>
  `w2n s.base_addr + 8 * nw < 18446744073709551616` by (irule heap_fits >> metis_tac[]) >>
  `8 * nw < 18446744073709551616` by decide_tac >>
  (* main_correct, through nfrun_semantics *)
  qspecl_then [`s`, `nw`, `ab`, `allow`, `fb`] mp_tac (Q.GENL [`s`, `nw`, `ab`, `allow`, `fb`] nfrun_semantics) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (fs[] >> NO_TAC)
      >- (qpat_x_assum `s.top_addr = _` SUBST1_TAC >> simp[bytes_in_word_def, word_mul_n2w])
      >> rpt strip_tac >> qpat_x_assum `s.memaddrs = _` SUBST1_TAC >> irule words_in_addresses >> simp[]) >>
  strip_tac >> qexists_tac `ffi0` >> simp[] >>
  `semantics_decls s «main» nfrun_decls <> Fail` by
    (asm_rewrite_tac[] >> simp[nfrun_behaviour_def] >> every_case_tac >> simp[]) >>
  qpat_x_assum `semantics_decls _ _ _ = _` (SUBST1_TAC o SYM) >>
  (* CakeML's compiler theorem *)
  Cases_on `compile_prog_max nfrun_config mc nfrun_decls` >> fs[] >>
  irule pan_to_target_compile_semantics >> simp[] >>
  simp[nfrun_good_code, nfrun_distinct_params, nfrun_names_distinct, nfrun_eids, nfrun_stcnames, nfrun_dec_shapes,
       backend_commonTheory.word_shift_def] >>
  rpt conj_tac >> TRY (fs[] >> NO_TAC) >> TRY (qexistsl_tac [`cbspace`, `data_sp`] >> fs[] >> NO_TAC)
  >- (simp[pan_to_wordProofTheory.globals_allocatable_def, nfrun_stcnames, nfrun_dec_shapes, addresses_def] >>
      qpat_x_assum `s.top_addr = _` SUBST1_TAC >> qpat_x_assum `s.memaddrs = _` SUBST1_TAC >>
      simp[bytes_in_word_def, word_mul_n2w] >>
      `!a n. 8 * n < dimword (:64) ==> n2w (8 * n) + (a : word64) NOTIN addresses a n` by
        metis_tac[top_not_in_addresses, WORD_ADD_COMM] >>
      pop_assum irule >> qpat_x_assum `8 * nw < _` mp_tac >> qpat_x_assum `nw = _` SUBST1_TAC >>
      qpat_x_assum `s.base_addr = _` SUBST1_TAC >> simp[])
  >> qexistsl_tac [`cbspace`, `data_sp`] >> qpat_x_assum `pan_installed _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  asm_rewrite_tac[] >> simp[]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("nfrun_compile", nfrun_compile), ("nfrun_semantics", nfrun_semantics), ("installed_base_aligned", installed_base_aligned),
           ("nfrun_compiled_correct", nfrun_compiled_correct)];
