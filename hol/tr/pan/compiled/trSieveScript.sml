(* tr_compiled_correct at one file. CakeML's compiler gives code for sieve's translation, sieve_bytes, computed in the logic, and that
   machine code behaves as nfrun does on the file. So tr_compiled_correct's hypothesis on the compiler is met, and what the file asks for is
   a number. *)
Theory trSieve
Ancestors
  trSieveCompile arm8Backend trCode trCompiled ntlPanMain nfrunCompiled nfrunMain file pan_to_targetProof arm8_configProof
  stack_removeProof backendProof
Libs
  preamble

Theorem sieve_compile:
  is_arm8_machine_config mc ==>
  ?c'. FST (compile_prog_max (tr_config sieve_oracle) mc (tr_decls 8 sieve_file)) = SOME (sieve_bytes, sieve_bitmaps, c')
Proof
  strip_tac >>
  `mc.target.config = arm8_config` by fs[is_arm8_machine_config_def, arm8_targetTheory.arm8_target_def] >>
  `~(tr_config sieve_oracle).stack_conf.perf_calls` by (simp[tr_config_def] >> EVAL_TAC) >>
  mp_tac (sieve_from_word_0 |> REWRITE_RULE [GSYM sieve_pan_to_word, GSYM tr_config_def]) >> strip_tac >>
  drule_then (drule_then strip_assume_tac) compile_prog_max_arm8 >> gvs[] >> metis_tac[]
QED

Theorem sieve_image:
  LENGTH sieve_file = 288 /\
  file_image sieve_file =
    <| i_code_len := 29 ; i_mem_size := 65536 ; i_io_cap := 0 ; i_cap_count := 0 ; i_data_len := 0 ; i_modules := 0w |>
Proof
  EVAL_TAC
QED

(* What tr_compiled_correct asks of the heap, from the one bound. *)
Theorem sieve_fits[local]:
  66648 + 8 * ((a + 7) DIV 8) <= 8 * nw ==>
  320 + 8 * ((a + 7) DIV 8) + 8 * ((288 + 7) DIV 8) <= 8 * nw /\
  !i. parse l sieve_file = Accepted i ==>
      i.i_io_cap < 2 ** 32 /\ i.i_mem_size < 2 ** 56 /\
      320 + 8 * ((a + 7) DIV 8) + 8 * ((288 + 7) DIV 8) + 8 * i.i_cap_count + 8 * ((i.i_io_cap + 31) DIV 8) +
        8 * ((i.i_io_cap + 23) DIV 8) + 8 * ((i.i_mem_size + 7) DIV 8) + 16 * i.i_code_len <= 8 * nw
Proof
  strip_tac >> conj_tac >- simp[] >> gen_tac >> strip_tac >> drule parse_image >> disch_then SUBST1_TAC >> simp[sieve_image]
QED

Theorem sieve_compiled_correct:
  is_arm8_machine_config mc ==>
  ?c'. FST (compile_prog_max (tr_config sieve_oracle) mc (tr_decls 8 sieve_file)) = SOME (sieve_bytes, sieve_bitmaps, c') /\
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
      w2n (bytes_in_word : word64) * (2 * max_heap_limit (:64) (tr_config sieve_oracle).data_conf - 1) /\
    ~s.be /\
    pan_installed sieve_bytes cbspace sieve_bitmaps data_sp c'.lab_conf.ffi_names (heap_regs (tr_config sieve_oracle).stack_conf.reg_names)
      mc c'.lab_conf.shmem_extra ms (wlab_wloc o s.memory) s.memaddrs s.sh_memaddrs /\
    (* The C side: its hosts, and what @args, @allow and @file give. *)
    host_ok s.ffi.oracle /\ LENGTH ab = 64 /\
    fills s.ffi.oracle «args» ab /\ fills s.ffi.oracle «allow» allow /\ fills s.ffi.oracle «file» sieve_file /\
    le64 ab 48 = 288 /\ le64 ab 56 = LENGTH allow /\ LENGTH allow < 2 ** 56 /\
    (* The file and what it asks for, 64 KiB of memory above all, fit in the heap. *)
    66648 + 8 * ((LENGTH allow + 7) DIV 8) <= 8 * nw ==>
    ?ffi0. ffi0.oracle = s.ffi.oracle /\
      machine_sem mc s.ffi ms SUBSET
        extend_with_resource_limit'
          (option_lt (SND (compile_prog_max (tr_config sieve_oracle) mc (tr_decls 8 sieve_file)))
             (SOME (FST (read_limits mc.target.config (tr_config sieve_oracle) mc ms))))
          {nfrun_behaviour ab allow sieve_file ffi0}
Proof
  strip_tac >> drule sieve_compile >> strip_tac >> qexists_tac `c'` >> conj_tac >- first_assum ACCEPT_TAC >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`orc` |-> `sieve_oracle`, `L` |-> `8`, `fb` |-> `sieve_file`, `bytes` |-> `sieve_bytes`, `bitmaps` |-> `sieve_bitmaps`]
            tr_compiled_correct) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`ms`, `s`, `nw`, `ab`, `allow`, `cbspace`, `data_sp`] mp_tac) >>
  drule (Q.GEN `l` sieve_fits) >> disch_then (qspec_then `args_lims ab` strip_assume_tac) >>
  impl_tac >- (rewrite_tac[sieve_image] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> EVAL_TAC) >>
  rewrite_tac[]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("sieve_compile", sieve_compile), ("sieve_compiled_correct", sieve_compiled_correct)];
