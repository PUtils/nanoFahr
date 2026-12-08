(* The end-to-end theorem for a translated file. nfrun_compiled_correct says the compiled runner behaves as nfrun_behaviour says when the
   host gives it a file. Here the file is translated first, compiled with the runner, and the machine code behaves as nfrun_behaviour
   says on that file: the same run, the same @done, the same refusals. It holds for any file and any block length, whenever CakeML's
   compiler gives code for the translation. The hypotheses are nfrun_compiled_correct's, and that @file gives the file translated.

   The proof is for any target whose configuration meets tr_target_ok; the theorems named without a target are its Arm64 instances, and
   trCompiledX64 and trCompiledRiscv give the others. *)
Theory trCompiled
Ancestors
  arm8Backend nfrunCode nfrunMain nfrunCompiled ntlPanMain trCode pan_to_targetProof arm8_configProof stack_removeProof backendProof
Libs
  preamble

(* CakeML's configuration for Arm64, with any register allocation found outside the logic; the compiler checks it. *)
Definition tr_config_def:
  tr_config orc = set_oracle arm8_backend_config orc
End

(* What the proof needs of a target and its configuration c: CakeML's conditions on both, a little-endian 64-bit target that is not
   Ag32, FFI names that are all external calls, a heap limit that fits in a word, and the heap's base register being one the assembler
   keeps (target_state_rel relates it). *)
Definition tr_target_ok_def:
  tr_target_ok c (mc : (64, 'state, 'b) machine_config) <=>
  backend_config_ok mc.target.config c /\ mc_conf_ok mc /\ mc_init_ok mc.target.config c mc /\
  mc.target.config.ISA <> Ag32 /\ ~mc.target.config.big_endian /\
  OPTION_ALL (EVERY (\x. ?s. x = ExtCall s)) c.lab_conf.ffi_names /\
  w2n (bytes_in_word : word64) * (2 * max_heap_limit (:64) c.data_conf - 1) < dimword (:64) /\
  mc.len_reg < mc.target.config.reg_count /\ ~MEM mc.len_reg mc.target.config.avoid_regs
End

Theorem tr_config_ok:
  is_arm8_machine_config mc ==>
  backend_config_ok mc.target.config (tr_config orc) /\ mc_conf_ok mc /\ mc_init_ok mc.target.config (tr_config orc) mc /\
  mc.target.config.ISA <> Ag32 /\ ~mc.target.config.big_endian /\
  OPTION_ALL (EVERY (\x. ?s. x = ExtCall s)) (tr_config orc).lab_conf.ffi_names /\
  w2n (bytes_in_word : word64) * (2 * max_heap_limit (:64) (tr_config orc).data_conf - 1) < dimword (:64)
Proof
  strip_tac >>
  `mc.target.config = arm8_config` by fs[is_arm8_machine_config_def, arm8_targetTheory.arm8_target_def] >>
  simp[arm8_machine_config_ok, tr_config_def, backendTheory.set_oracle_def, arm8_backend_config_ok] >>
  rpt conj_tac
  >- (drule arm8_init_ok >> simp[mc_init_ok_def])
  >> EVAL_TAC
QED

Theorem tr_target_ok_arm8:
  is_arm8_machine_config mc ==> tr_target_ok (tr_config orc) mc
Proof
  strip_tac >> drule tr_config_ok >> disch_then (qspec_then `orc` strip_assume_tac) >> fs[tr_target_ok_def] >>
  fs[is_arm8_machine_config_def, arm8_targetTheory.arm8_target_def, arm8_targetTheory.arm8_config_def]
QED

(* tr_main_correct at a clock above its bound, which depends only on the file and the fuel. *)
Theorem tr_semantics:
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
  ?ffi0. ffi0.oracle = s.ffi.oracle /\ semantics_decls s «main» (tr_decls L fb) = nfrun_behaviour ab allow fb ffi0
Proof
  strip_tac >>
  qabbrev_tac `k = 3 * LENGTH fb + 100 +
    (case parse (args_lims ab) fb of
       Accepted i => (300 + 4 + i.i_cap_count + 3 * i.i_io_cap) * (le64 ab 0 + 1) + 2 * i.i_cap_count + i.i_mem_size +
                     3 * i.i_code_len + 3 * LENGTH fb + 210
     | Rejected _ => 0)` >>
  qabbrev_tac `t = s with <| structs := []; code := tr_table L fb; clock := k; locals := FEMPTY |>` >>
  qspecl_then [`t`, `L`, `nw`, `ab`, `allow`, `fb`] mp_tac (Q.GENL [`t`, `L`, `nw`, `ab`, `allow`, `fb`] tr_main_correct) >>
  impl_tac
  >- (simp[Abbr `t`, tr_table_holds] >> rpt conj_tac
      >- (rpt strip_tac >> once_rewrite_tac[WORD_ADD_COMM] >> fs[])
      >- simp[Abbr `k`]
      >> rpt strip_tac >> fs[Abbr `k`]) >>
  strip_tac >> qexists_tac `ffi0` >> fs[Abbr `t`] >>
  Cases_on `nfrun_out ieee_ops ab allow fb ffi0` >> rename1 `_ = (out, ffi')` >> fs[main_end_def] >>
  Cases_on `done_call ffi' out` >> fs[outcome_def] >> gvs[] >>
  simp[nfrun_behaviour_def] >> irule (SIMP_RULE (srw_ss()) [] tr_semantics_decls) >> simp[] >> metis_tac[]
QED

(* installed_base_aligned, for this configuration. *)
Theorem tr_base_aligned:
  tr_target_ok c mc /\
  pan_installed bytes cbspace bitmaps data_sp ffi_names (heap_regs c.stack_conf.reg_names) mc shmem_extra ms
    p_mem p_dom sdm ==>
  aligned 3 (mc.target.get_reg ms mc.len_reg)
Proof
  rewrite_tac[tr_target_ok_def] >> strip_tac >>
  gs[backendProofTheory.mc_init_ok_def, backendProofTheory.heap_regs_def] >>
  qpat_x_assum `find_name _ 2 = _` (fn th => fs[th]) >>
  gs[pan_installed_def, targetSemTheory.good_init_state_def, asmPropsTheory.target_state_rel_def,
     alignmentTheory.byte_aligned_def] >>
  `mc.target.get_reg ms mc.len_reg = t.regs mc.len_reg` by
    (first_x_assum irule >> fs[]) >>
  fs[]
QED

(* ---- The theorem ---- *)

Theorem tr_compiled_correct_gen:
  tr_target_ok c mc /\ FST (compile_prog_max c mc (tr_decls L fb)) = SOME (bytes, bitmaps, c') ==>
  !ms (s : (64, 'ffi) panSem$state) nw ab allow cbspace data_sp.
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
      w2n (bytes_in_word : word64) * (2 * max_heap_limit (:64) c.data_conf - 1) /\
    ~s.be /\
    pan_installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (heap_regs c.stack_conf.reg_names)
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
          (option_lt (SND (compile_prog_max c mc (tr_decls L fb)))
             (SOME (FST (read_limits mc.target.config c mc ms))))
          {nfrun_behaviour ab allow fb ffi0}
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `aligned 3 s.base_addr` by (qpat_x_assum `s.base_addr = _` SUBST1_TAC >> irule tr_base_aligned >> metis_tac[]) >>
  qpat_x_assum `tr_target_ok _ _` (strip_assume_tac o REWRITE_RULE [tr_target_ok_def]) >>
  `!x. x IN s.memaddrs ==> ?w. s.memory x = Word w` by simp[pan_memory_words] >>
  `w2n s.base_addr + 8 * nw < 18446744073709551616` by (irule heap_fits >> metis_tac[]) >>
  `8 * nw < 18446744073709551616` by decide_tac >>
  (* tr_main_correct, through tr_semantics *)
  qspecl_then [`s`, `nw`, `ab`, `allow`, `fb`, `L`] mp_tac (Q.GENL [`s`, `nw`, `ab`, `allow`, `fb`, `L`] tr_semantics) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (fs[] >> NO_TAC)
      >- (qpat_x_assum `s.top_addr = _` SUBST1_TAC >> simp[bytes_in_word_def, word_mul_n2w])
      >> rpt strip_tac >> qpat_x_assum `s.memaddrs = _` SUBST1_TAC >> irule words_in_addresses >> simp[]) >>
  strip_tac >> qexists_tac `ffi0` >> simp[] >>
  `semantics_decls s «main» (tr_decls L fb) <> Fail` by
    (asm_rewrite_tac[] >> simp[nfrun_behaviour_def] >> every_case_tac >> simp[]) >>
  qpat_x_assum `semantics_decls _ _ _ = _` (SUBST1_TAC o SYM) >>
  (* CakeML's compiler theorem *)
  Cases_on `compile_prog_max c mc (tr_decls L fb)` >> fs[] >>
  irule pan_to_target_compile_semantics >> simp[] >>
  simp[tr_good_code, tr_distinct_params, tr_names_distinct, tr_eids, tr_stcnames, tr_dec_shapes,
       backend_commonTheory.word_shift_def] >>
  rpt conj_tac >> TRY (fs[] >> NO_TAC) >> TRY (qexistsl_tac [`cbspace`, `data_sp`] >> fs[] >> NO_TAC)
  >- (simp[pan_to_wordProofTheory.globals_allocatable_def, tr_stcnames, tr_dec_shapes, addresses_def] >>
      qpat_x_assum `s.top_addr = _` SUBST1_TAC >> qpat_x_assum `s.memaddrs = _` SUBST1_TAC >>
      simp[bytes_in_word_def, word_mul_n2w] >>
      `!a n. 8 * n < dimword (:64) ==> n2w (8 * n) + (a : word64) NOTIN addresses a n` by
        metis_tac[top_not_in_addresses, WORD_ADD_COMM] >>
      pop_assum irule >> qpat_x_assum `8 * nw < _` mp_tac >> qpat_x_assum `nw = _` SUBST1_TAC >>
      qpat_x_assum `s.base_addr = _` SUBST1_TAC >> simp[])
  >> qexistsl_tac [`cbspace`, `data_sp`] >> qpat_x_assum `pan_installed _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  asm_rewrite_tac[] >> simp[]
QED

Theorem tr_compiled_correct:
  is_arm8_machine_config mc /\ FST (compile_prog_max (tr_config orc) mc (tr_decls L fb)) = SOME (bytes, bitmaps, c') ==>
  !ms (s : (64, 'ffi) panSem$state) nw ab allow cbspace data_sp.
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
      w2n (bytes_in_word : word64) * (2 * max_heap_limit (:64) (tr_config orc).data_conf - 1) /\
    ~s.be /\
    pan_installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (heap_regs (tr_config orc).stack_conf.reg_names)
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
          (option_lt (SND (compile_prog_max (tr_config orc) mc (tr_decls L fb)))
             (SOME (FST (read_limits mc.target.config (tr_config orc) mc ms))))
          {nfrun_behaviour ab allow fb ffi0}
Proof
  strip_tac >> drule tr_target_ok_arm8 >> disch_then (qspec_then `orc` assume_tac) >>
  qpat_x_assum `tr_target_ok _ _` (fn ok => qpat_x_assum `FST _ = _` (fn th =>
    ACCEPT_TAC (MATCH_MP tr_compiled_correct_gen (CONJ ok th))))
QED

(* ---- For one file ---- *)

(* The heap a file asks for: the file itself, and what its header does. The allow list comes on top. *)
Definition file_heap_def:
  file_heap fb =
    320 + 8 * ((LENGTH fb + 7) DIV 8) + 8 * (file_image fb).i_cap_count + 8 * (((file_image fb).i_io_cap + 31) DIV 8) +
    8 * (((file_image fb).i_io_cap + 23) DIV 8) + 8 * (((file_image fb).i_mem_size + 7) DIV 8) + 16 * (file_image fb).i_code_len
End

Definition file_ok_def:
  file_ok fb <=> LENGTH fb < 2 ** 56 /\ (file_image fb).i_io_cap < 2 ** 32 /\ (file_image fb).i_mem_size < 2 ** 56 /\
    ~word_bit 2 (file_image fb).i_modules
End

(* CakeML's compiler, with configuration c, gives these bytes for the file's translation, and they behave as nfrun does on the file. *)
Definition tr_correct_gen_def:
  tr_correct_gen (:'ffi) c mc L fb bytes bitmaps <=>
  ?c'. FST (compile_prog_max c mc (tr_decls L fb)) = SOME (bytes, bitmaps, c') /\
    !ms (s : (64, 'ffi) panSem$state) nw ab allow cbspace data_sp.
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
        w2n (bytes_in_word : word64) * (2 * max_heap_limit (:64) c.data_conf - 1) /\
      ~s.be /\
      pan_installed bytes cbspace bitmaps data_sp c'.lab_conf.ffi_names (heap_regs c.stack_conf.reg_names)
        mc c'.lab_conf.shmem_extra ms (wlab_wloc o s.memory) s.memaddrs s.sh_memaddrs /\
      (* The C side: its hosts, and what @args, @allow and @file give. *)
      host_ok s.ffi.oracle /\ LENGTH ab = 64 /\
      fills s.ffi.oracle «args» ab /\ fills s.ffi.oracle «allow» allow /\ fills s.ffi.oracle «file» fb /\
      le64 ab 48 = LENGTH fb /\ le64 ab 56 = LENGTH allow /\ LENGTH allow < 2 ** 56 /\ LENGTH fb < 2 ** 56 /\
      (* The file, and what it asks for, fit in the heap. *)
      file_heap fb + 8 * ((LENGTH allow + 7) DIV 8) <= 8 * nw ==>
      ?ffi0. ffi0.oracle = s.ffi.oracle /\
        machine_sem mc s.ffi ms SUBSET
          extend_with_resource_limit'
            (option_lt (SND (compile_prog_max c mc (tr_decls L fb)))
               (SOME (FST (read_limits mc.target.config c mc ms))))
            {nfrun_behaviour ab allow fb ffi0}
End

(* The same on Arm64, with tr_config. *)
Definition tr_correct_def:
  tr_correct (:'ffi) mc orc L fb bytes bitmaps <=> tr_correct_gen (:'ffi) (tr_config orc) mc L fb bytes bitmaps
End

(* CakeML's compiler giving code for the file's translation is enough: the rest is tr_compiled_correct_gen. *)
Theorem tr_file_correct_gen:
  FST (compile_prog_max c mc (tr_decls L fb)) = SOME (bytes, bitmaps, c1) /\ file_ok fb /\ tr_target_ok c mc ==>
  tr_correct_gen (:'ffi) c mc L fb bytes bitmaps
Proof
  strip_tac >>
  rewrite_tac[tr_correct_gen_def] >> qexists_tac `c1` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`c'` |-> `c1`] tr_compiled_correct_gen) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`ms`, `s`, `nw`, `ab`, `allow`, `cbspace`, `data_sp`] mp_tac) >>
  `320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) <= 8 * nw` by
    (qpat_x_assum `file_heap _ + _ <= _` mp_tac >> rewrite_tac[file_heap_def] >> decide_tac) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> gen_tac >> strip_tac >> drule parse_image >> disch_then SUBST1_TAC >>
      qpat_x_assum `file_ok _` (strip_assume_tac o REWRITE_RULE [file_ok_def]) >>
      qpat_x_assum `file_heap _ + _ <= _` mp_tac >> rewrite_tac[file_heap_def] >> strip_tac >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac) >>
  rewrite_tac[]
QED

(* The compiler's result, as panCompileLib computes it, is enough on Arm64. *)
Theorem tr_file_correct:
  from_word_0_arm8 (tr_config orc, pan_to_word$compile_prog ARMv8 (tr_decls L fb), LN) =
    SOME (bytes,bytes_len,bitmaps,bm_len,ffi_names,shmem_len,syms,conf_str) /\ file_ok fb /\ is_arm8_machine_config mc ==>
  tr_correct (:'ffi) mc orc L fb bytes bitmaps
Proof
  strip_tac >>
  `mc.target.config = arm8_config` by fs[is_arm8_machine_config_def, arm8_targetTheory.arm8_target_def] >>
  `~(tr_config orc).stack_conf.perf_calls` by (simp[tr_config_def] >> EVAL_TAC) >>
  drule_all compile_prog_max_arm8 >> strip_tac >>
  drule tr_target_ok_arm8 >> disch_then (qspec_then `orc` assume_tac) >>
  rewrite_tac[tr_correct_def] >>
  qpat_x_assum `tr_target_ok _ _` (fn ok => qpat_x_assum `file_ok _` (fn fo => qpat_x_assum `FST _ = _` (fn th =>
    MATCH_ACCEPT_TAC (MATCH_MP tr_file_correct_gen (LIST_CONJ [th, fo, ok])))))
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("tr_body_vm_run", ntlPanRunTheory.tr_body_vm_run), ("tr_main_correct", tr_main_correct), ("tr_semantics", tr_semantics),
           ("tr_compiled_correct_gen", tr_compiled_correct_gen), ("tr_compiled_correct", tr_compiled_correct),
           ("tr_file_correct_gen", tr_file_correct_gen), ("tr_file_correct", tr_file_correct)];
