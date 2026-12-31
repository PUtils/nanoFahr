(* Establishment of the corrected arena_chain_ok invariant by the emitted allocator.

   memMarkLift corrected arena_chain_ok to the shipped frc runtime's pprev+head-slot discipline (the forward link at
   +16 is w2_chain; the back-link at +24 is a pprev -- the ADDRESS of the forward slot that points at the node, i.e.
   the head slot hs for the first node and predecessor-base+16 otherwise). This theory shows the emitted alloc prepend
   actually ESTABLISHES that invariant: the straight-line fragment the allocator runs after the collector, prepending
   the freshly-allocated node at the head of the live chain.

   alloc_prepend_reaches is the mechanical core: from the prepend entry (pc 316) with r0 = the new node base and
   r3 = the head-slot address, over a NON-EMPTY prior chain (the loaded first node hd <> 0 so the Bnz at 324 is taken),
   the machine reaches pc 329 having performed exactly the four writes the prepend specifies:
     mem[b+16] := hd      (new.next   = old first)
     mem[b+24] := hs      (new.pprev  = head slot)
     mem[hs]   := b       (head slot  = new)
     mem[hd+24]:= b+16    (old first.pprev = &new.next)
   read off canonical_prog at [316,329); nine real steps, each a reaches-edge chained by reaches_trans.

   Tag-clean: the build fails if any listed theorem rests on cheat, an oracle or an axiom. *)
Theory memMarkEst
Ancestors
  memMarkLift memEmit memExec memRun memLoop memDefrag memNgcBridge memBridge memArena memNode machine
  finite_map pred_set list rich_list arithmetic words
Libs
  wordsLib pred_setLib blastLib

(* Unfold an abbreviated successor state in the GOAL ONLY, by pure rewriting with its Abbrev equation -- never simp/rw,
   which use assumptions and pre-simplify the record's field values (s_i.regs 3 -> n2w hs, s_i.pc+1 -> 321, ...), which
   destroys the syntactic shape `irule step_X` must match. UNF keeps `s_i with <step_X RHS>` intact. *)
fun UNF q = qpat_x_assum q (fn th => PURE_ONCE_REWRITE_TAC[REWRITE_RULE[markerTheory.Abbrev_def] th]);

Theorem alloc_prepend_reaches:
  (p = prog_image canonical_prog mods msz grt iocap) /\ p.mem_size <= dimword (:64) /\
  s.pc = 316 /\ s.stat = Running /\ 9 <= s.fuel /\
  s.regs 3 = n2w hs /\ s.regs 0 = n2w bnew /\
  hs <> 0 /\ hs + 8 <= p.mem_size /\ bnew + 32 <= p.mem_size /\
  load_le s.mem hs 8 = (n2w hd : word64) /\ hd <> 0 /\ hd + 32 <= p.mem_size
  ==>
  ?s'. reaches fo host p (s,w) (s',w) /\ s'.pc = 329 /\ s'.stat = Running /\
       s'.mem = mem_write (mem_write (mem_write (mem_write s.mem (bnew + 16) 8 (n2w hd))
                                                (bnew + 24) 8 (n2w hs))
                                     hs 8 (n2w bnew))
                          (hd + 24) 8 (n2w bnew + 16w)
Proof
  rpt strip_tac >>
  `p.code_len = 1360` by (gvs[] >> EVAL_TAC) >>
  `fetch p 316 = SOME (Bnz 3 320)` by (`316 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 320 = SOME (Load W64 2 3 0w)` by (`320 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 321 = SOME (Store W64 2 0 16w)` by (`321 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 322 = SOME (Store W64 3 0 24w)` by (`322 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 323 = SOME (Store W64 0 3 0w)` by (`323 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 324 = SOME (Bnz 2 326)` by (`324 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 326 = SOME (Li 12 16w)` by (`326 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 327 = SOME (Alu Add 12 0 12)` by (`327 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 328 = SOME (Store W64 12 2 24w)` by (`328 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `sw2sw (0w:word32) = 0w:word64` by blastLib.BBLAST_TAC >>
  `sw2sw (16w:word32) = 16w:word64` by blastLib.BBLAST_TAC >>
  `sw2sw (24w:word32) = 24w:word64` by blastLib.BBLAST_TAC >>
  `hs < dimword(:64) /\ bnew < dimword(:64) /\ hd < dimword(:64) /\
   bnew + 16 < dimword(:64) /\ bnew + 24 < dimword(:64) /\ hd + 24 < dimword(:64)` by fs[] >>
  `w2n (n2w hs + 0w : word64) = hs` by simp[word_add_n2w, w2n_n2w] >>
  `w2n (n2w bnew + 16w : word64) = bnew + 16` by simp[word_add_n2w, w2n_n2w] >>
  `w2n (n2w bnew + 24w : word64) = bnew + 24` by simp[word_add_n2w, w2n_n2w] >>
  `w2n (n2w hd + 24w : word64) = hd + 24` by simp[word_add_n2w, w2n_n2w] >>
  qabbrev_tac `s1 = s with <| pc := 320; fuel := s.fuel - 1 |>` >>
  qabbrev_tac `s2 = s1 with <| regs := set_reg s1.regs 2 (load_le s1.mem (w2n (s1.regs 3 + sw2sw (0w:word32))) (width_bytes W64)); pc := s1.pc + 1; fuel := s1.fuel - 1 |>` >>
  qabbrev_tac `s3 = s2 with <| mem := mem_write s2.mem (w2n (s2.regs 0 + sw2sw (16w:word32))) (width_bytes W64) (s2.regs 2); pc := s2.pc + 1; fuel := s2.fuel - 1 |>` >>
  qabbrev_tac `s4 = s3 with <| mem := mem_write s3.mem (w2n (s3.regs 0 + sw2sw (24w:word32))) (width_bytes W64) (s3.regs 3); pc := s3.pc + 1; fuel := s3.fuel - 1 |>` >>
  qabbrev_tac `s5 = s4 with <| mem := mem_write s4.mem (w2n (s4.regs 3 + sw2sw (0w:word32))) (width_bytes W64) (s4.regs 0); pc := s4.pc + 1; fuel := s4.fuel - 1 |>` >>
  qabbrev_tac `s6 = s5 with <| pc := 326; fuel := s5.fuel - 1 |>` >>
  qabbrev_tac `s7 = s6 with <| regs := set_reg s6.regs 12 (sw2sw (16w:word32)); pc := s6.pc + 1; fuel := s6.fuel - 1 |>` >>
  qabbrev_tac `s8 = s7 with <| regs := set_reg s7.regs 12 (alu_eval Add (s7.regs 0) (s7.regs 12)); pc := s7.pc + 1; fuel := s7.fuel - 1 |>` >>
  qabbrev_tac `s9 = s8 with <| mem := mem_write s8.mem (w2n (s8.regs 2 + sw2sw (24w:word32))) (width_bytes W64) (s8.regs 12); pc := s8.pc + 1; fuel := s8.fuel - 1 |>` >>
  `s1.pc = 320 /\ s1.stat = Running /\ s1.fuel = s.fuel - 1 /\ s1.regs 3 = n2w hs /\ s1.mem = s.mem /\ s1.regs = s.regs` by gvs[Abbr`s1`] >>
  `s2.pc = 321 /\ s2.stat = Running /\ s2.fuel = s.fuel - 2 /\ s2.regs 0 = n2w bnew /\ s2.regs 2 = n2w hd /\ s2.regs 3 = n2w hs /\ s2.mem = s.mem` by gvs[Abbr`s2`, set_reg_def, combinTheory.APPLY_UPDATE_THM, width_bytes_def] >>
  `s3.pc = 322 /\ s3.stat = Running /\ s3.fuel = s.fuel - 3 /\ s3.regs 0 = n2w bnew /\ s3.regs 3 = n2w hs /\ s3.regs 2 = n2w hd /\ s3.mem = mem_write s.mem (bnew + 16) 8 (n2w hd)` by gvs[Abbr`s3`, width_bytes_def] >>
  `s4.pc = 323 /\ s4.stat = Running /\ s4.fuel = s.fuel - 4 /\ s4.regs 0 = n2w bnew /\ s4.regs 3 = n2w hs /\ s4.regs 2 = n2w hd /\ s4.mem = mem_write s3.mem (bnew + 24) 8 (n2w hs)` by gvs[Abbr`s4`, width_bytes_def] >>
  `s5.pc = 324 /\ s5.stat = Running /\ s5.fuel = s.fuel - 5 /\ s5.regs 0 = n2w bnew /\ s5.regs 2 = n2w hd /\ s5.mem = mem_write s4.mem hs 8 (n2w bnew)` by gvs[Abbr`s5`, width_bytes_def] >>
  `s6.pc = 326 /\ s6.stat = Running /\ s6.fuel = s.fuel - 6 /\ s6.regs 0 = n2w bnew /\ s6.regs 2 = n2w hd /\ s6.mem = s5.mem` by gvs[Abbr`s6`] >>
  `s7.pc = 327 /\ s7.stat = Running /\ s7.fuel = s.fuel - 7 /\ s7.regs 0 = n2w bnew /\ s7.regs 2 = n2w hd /\ s7.regs 12 = 16w /\ s7.mem = s5.mem` by gvs[Abbr`s7`, set_reg_def, combinTheory.APPLY_UPDATE_THM] >>
  `s8.pc = 328 /\ s8.stat = Running /\ s8.fuel = s.fuel - 8 /\ s8.regs 2 = n2w hd /\ s8.regs 12 = n2w bnew + 16w /\ s8.mem = s5.mem` by gvs[Abbr`s8`, set_reg_def, combinTheory.APPLY_UPDATE_THM, alu_eval_def] >>
  `s9.pc = 329 /\ s9.stat = Running` by gvs[Abbr`s9`] >>
  `reaches fo host p (s,w) (s1,w)` by (`step fo host p s w = (s1,w)` by (UNF `Abbrev (s1 = _)` >> irule step_Bnz_taken >> gvs[]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s1,w) (s2,w)` by (`step fo host p s1 w = (s2,w)` by (UNF `Abbrev (s2 = _)` >> irule step_Load >> gvs[in_bounds_def, width_bytes_def]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s2,w) (s3,w)` by (`step fo host p s2 w = (s3,w)` by (UNF `Abbrev (s3 = _)` >> irule step_Store >> gvs[in_bounds_def, width_bytes_def]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s3,w) (s4,w)` by (`step fo host p s3 w = (s4,w)` by (UNF `Abbrev (s4 = _)` >> irule step_Store >> gvs[in_bounds_def, width_bytes_def]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s4,w) (s5,w)` by (`step fo host p s4 w = (s5,w)` by (UNF `Abbrev (s5 = _)` >> irule step_Store >> gvs[in_bounds_def, width_bytes_def]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s5,w) (s6,w)` by (`step fo host p s5 w = (s6,w)` by (UNF `Abbrev (s6 = _)` >> irule step_Bnz_taken >> gvs[]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s6,w) (s7,w)` by (`step fo host p s6 w = (s7,w)` by (UNF `Abbrev (s7 = _)` >> irule step_Li >> gvs[]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s7,w) (s8,w)` by (`step fo host p s7 w = (s8,w)` by (UNF `Abbrev (s8 = _)` >> irule step_Alu >> gvs[]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s8,w) (s9,w)` by (`step fo host p s8 w = (s9,w)` by (UNF `Abbrev (s9 = _)` >> irule step_Store >> gvs[in_bounds_def, width_bytes_def]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s,w) (s9,w)` by metis_tac[reaches_trans] >>
  qexists_tac `s9` >> rpt conj_tac >| [
    first_assum ACCEPT_TAC,
    gvs[],
    gvs[],
    gvs[Abbr`s9`, set_reg_def, combinTheory.APPLY_UPDATE_THM, width_bytes_def, alu_eval_def] ]
QED

(* The emitted alloc prepend (pc 316..328, non-empty prior chain) ESTABLISHES the corrected invariant: starting from a
   chain satisfying arena_chain_ok, with the new node base bnew = ngc_addr l anew fresh (anew NOTIN FDOM ct) and
   separated from every live node and from the head slot, the four prepend writes land in a state whose memory again
   satisfies arena_chain_ok -- now for the extended content ct |+ (anew,cv), head bnew, witness chain B::ns.
   This is the real step: alloc ==> arena_chain_ok, not assumed. *)
Theorem alloc_prepend_establishes:
  (p = prog_image canonical_prog mods msz grt iocap) /\ p.mem_size <= dimword (:64) /\
  s.pc = 316 /\ s.stat = Running /\ 9 <= s.fuel /\
  s.regs 3 = n2w hs /\ s.regs 0 = n2w bnew /\
  arena_chain_ok l hs hd ct s.mem /\ hd <> 0 /\ bnew <> 0 /\ hs <> 0 /\
  (ngc_addr l anew = bnew) /\ anew NOTIN FDOM ct /\
  hs + 8 <= p.mem_size /\ bnew + 32 <= p.mem_size /\
  (!k. k IN FDOM ct ==> ngc_addr l k + 32 <= p.mem_size) /\
  (!k. k IN FDOM ct ==> bnew + 32 <= ngc_addr l k \/ ngc_addr l k + 32 <= bnew) /\
  (!k. k IN FDOM ct ==> hs + 8 <= ngc_addr l k \/ ngc_addr l k + 32 <= hs) /\
  (hs + 8 <= bnew \/ bnew + 32 <= hs)
  ==>
  ?s'. reaches fo host p (s,w) (s',w) /\ s'.pc = 329 /\ s'.stat = Running /\
       arena_chain_ok l hs bnew (ct |+ (anew, cv)) s'.mem
Proof
  (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS)) >>
  (qpat_x_assum `ngc_addr l anew = bnew` (SUBST_ALL_TAC o SYM)) >>
  (qpat_x_assum `arena_chain_ok _ _ _ _ _` (strip_assume_tac o REWRITE_RULE[arena_chain_ok_def])) >>
  (`load_le s.mem hs 8 = (n2w hd : word64)` by metis_tac[wordsTheory.n2w_w2n]) >>
  (`hd + 32 <= p.mem_size` by
   (`hd IN LIST_TO_SET ns` by (Cases_on `ns` >> fs[w2_chain_def]) >>
    `hd IN IMAGE (ngc_addr l) (FDOM ct)` by metis_tac[] >> fs[IN_IMAGE] >> metis_tac[])) >>
  (`?s'. reaches fo host p (s,w) (s',w) /\ s'.pc = 329 /\ s'.stat = Running /\
     s'.mem = mem_write (mem_write (mem_write (mem_write s.mem (ngc_addr l anew + 16) 8 (n2w hd))
                                              (ngc_addr l anew + 24) 8 (n2w hs)) hs 8 (n2w (ngc_addr l anew)))
                        (hd + 24) 8 (n2w (ngc_addr l anew) + 16w)` by
   (irule alloc_prepend_reaches >> rw[] >> metis_tac[])) >>
  (pop_assum strip_assume_tac >> qexists_tac `s'` >> asm_rewrite_tac[]) >>
  (`!x ll. MEM x ll <=> x IN LIST_TO_SET ll` by (Induct_on `ll` >> rw[])) >>
  (`!nd. MEM nd ns ==> ?k. k IN FDOM ct /\ nd = ngc_addr l k` by metis_tac[IN_IMAGE]) >>
  (`!nd. MEM nd ns ==> ngc_addr l anew + 32 <= nd \/ nd + 32 <= ngc_addr l anew` by metis_tac[]) >>
  (`!nd. MEM nd ns ==> hs + 8 <= nd \/ nd + 32 <= hs` by metis_tac[]) >>
  (`!nd. MEM nd ns /\ nd <> hd ==> hd + 32 <= nd \/ nd + 32 <= hd` by
   (`?t. ns = hd::t /\ EVERY (\b. hd + 32 <= b \/ b + 32 <= hd) t` by (Cases_on `ns` >> fs[w2_chain_def]) >>
    rw[] >> fs[EVERY_MEM])) >>
  (`?t. ns = hd::t` by (Cases_on `ns` >> fs[w2_chain_def])) >>
  (Q.SUBGOAL_THEN `ngc_addr l anew + 32 <= hd \/ hd + 32 <= ngc_addr l anew` ASSUME_TAC
   >- (`MEM hd ns` by (Cases_on `ns` >> fs[w2_chain_def]) >> metis_tac[])) >>
  (Q.SUBGOAL_THEN `hs + 8 <= hd \/ hd + 32 <= hs` ASSUME_TAC
   >- (`MEM hd ns` by (Cases_on `ns` >> fs[w2_chain_def]) >> metis_tac[])) >>
  (`ngc_addr l anew < dimword(:64) /\ hd < dimword(:64) /\ ngc_addr l anew + 16 < dimword(:64) /\ hs < dimword(:64)` by fs[]) >>
  (qabbrev_tac `B = ngc_addr l anew` >>
   qabbrev_tac `M1 = mem_write s.mem (B + 16) 8 (n2w hd)` >>
   qabbrev_tac `M2 = mem_write M1 (B + 24) 8 (n2w hs)` >>
   qabbrev_tac `M3 = mem_write M2 hs 8 (n2w B)` >>
   qabbrev_tac `M4 = mem_write M3 (hd + 24) 8 (n2w B + 16w)`) >>
  (`load_le M4 (B + 16) 8 = (n2w hd : word64)` by
   (`load_le M4 (B+16) 8 = load_le M3 (B+16) 8` by (simp[Abbr`M4`] >> irule load_le_write8_frame >> qpat_assum `hs + 8 <= B \/ B + 32 <= hs` mp_tac >> qpat_assum `B + 32 <= hd \/ hd + 32 <= B` mp_tac >> qpat_assum `hs + 8 <= hd \/ hd + 32 <= hs` mp_tac >> DECIDE_TAC) >>
    `load_le M3 (B+16) 8 = load_le M2 (B+16) 8` by (simp[Abbr`M3`] >> irule load_le_write8_frame >> qpat_assum `hs + 8 <= B \/ B + 32 <= hs` mp_tac >> qpat_assum `B + 32 <= hd \/ hd + 32 <= B` mp_tac >> qpat_assum `hs + 8 <= hd \/ hd + 32 <= hs` mp_tac >> DECIDE_TAC) >>
    `load_le M2 (B+16) 8 = load_le M1 (B+16) 8` by (simp[Abbr`M2`] >> irule load_le_write8_frame >> DECIDE_TAC) >>
    `load_le M1 (B+16) 8 = (n2w hd:word64)` by (simp[Abbr`M1`] >> irule load_le_mem_write_same) >>
    metis_tac[])) >>
  (`load_le M4 hs 8 = (n2w B : word64)` by
   (`load_le M4 hs 8 = load_le M3 hs 8` by (simp[Abbr`M4`] >> irule load_le_write8_frame >> qpat_assum `hs + 8 <= B \/ B + 32 <= hs` mp_tac >> qpat_assum `B + 32 <= hd \/ hd + 32 <= B` mp_tac >> qpat_assum `hs + 8 <= hd \/ hd + 32 <= hs` mp_tac >> DECIDE_TAC) >>
    `load_le M3 hs 8 = (n2w B:word64)` by (simp[Abbr`M3`] >> irule load_le_mem_write_same) >>
    metis_tac[])) >>
  (`load_le M4 (B + 24) 8 = (n2w hs : word64)` by
   (`load_le M4 (B+24) 8 = load_le M3 (B+24) 8` by (simp[Abbr`M4`] >> irule load_le_write8_frame >> qpat_assum `hs + 8 <= B \/ B + 32 <= hs` mp_tac >> qpat_assum `B + 32 <= hd \/ hd + 32 <= B` mp_tac >> qpat_assum `hs + 8 <= hd \/ hd + 32 <= hs` mp_tac >> DECIDE_TAC) >>
    `load_le M3 (B+24) 8 = load_le M2 (B+24) 8` by (simp[Abbr`M3`] >> irule load_le_write8_frame >> qpat_assum `hs + 8 <= B \/ B + 32 <= hs` mp_tac >> qpat_assum `B + 32 <= hd \/ hd + 32 <= B` mp_tac >> qpat_assum `hs + 8 <= hd \/ hd + 32 <= hs` mp_tac >> DECIDE_TAC) >>
    `load_le M2 (B+24) 8 = (n2w hs:word64)` by (simp[Abbr`M2`] >> irule load_le_mem_write_same) >>
    metis_tac[])) >>
  (`load_le M4 (hd + 24) 8 = (n2w B + 16w : word64)` by
   (simp[Abbr`M4`] >> irule load_le_mem_write_same)) >>
  (`!nd. MEM nd ns /\ nd <> hd ==> load_le M4 (nd + 24) 8 = load_le s.mem (nd + 24) 8` by
   (rpt strip_tac >>
    `load_le M4 (nd+24) 8 = load_le M3 (nd+24) 8` by (simp[Abbr`M4`] >> irule load_le_write8_frame >> qpat_x_assum `!nd. MEM nd ns /\ nd <> hd ==> _` (mp_tac o Q.SPEC `nd`) >> impl_tac >- metis_tac[] >> DECIDE_TAC) >>
    `load_le M3 (nd+24) 8 = load_le M2 (nd+24) 8` by (simp[Abbr`M3`] >> irule load_le_write8_frame >> qpat_x_assum `!nd. MEM nd ns ==> hs + 8 <= nd \/ _` (mp_tac o Q.SPEC `nd`) >> impl_tac >- metis_tac[] >> DECIDE_TAC) >>
    `load_le M2 (nd+24) 8 = load_le M1 (nd+24) 8` by (simp[Abbr`M2`] >> irule load_le_write8_frame >> qpat_x_assum `!nd. MEM nd ns ==> B + 32 <= nd \/ _` (mp_tac o Q.SPEC `nd`) >> impl_tac >- metis_tac[] >> DECIDE_TAC) >>
    `load_le M1 (nd+24) 8 = load_le s.mem (nd+24) 8` by (simp[Abbr`M1`] >> irule load_le_write8_frame >> qpat_x_assum `!nd. MEM nd ns ==> B + 32 <= nd \/ _` (mp_tac o Q.SPEC `nd`) >> impl_tac >- metis_tac[] >> DECIDE_TAC) >>
    metis_tac[])) >>
  (`w2_next M4 B = hd` by (simp[w2_next_def] >> qpat_x_assum `load_le M4 (B + 16) 8 = n2w hd` (fn th => simp[th, w2n_n2w]) >> fs[])) >>
  (`w3_prev M4 B = hs` by (simp[w3_prev_def] >> qpat_x_assum `load_le M4 (B + 24) 8 = n2w hs` (fn th => simp[th, w2n_n2w]) >> fs[])) >>
  (`w3_prev M4 hd = B + 16` by (simp[w3_prev_def] >> qpat_x_assum `load_le M4 (hd + 24) 8 = n2w B + 16w` (fn th => simp[th]) >> simp[word_add_n2w, w2n_n2w] >> fs[])) >>
  (`w2_chain M1 hd ns` by (qunabbrev_tac `M1` >> irule w2_chain_write_frame >> conj_tac
   >- (simp[EVERY_MEM] >> rpt strip_tac >> `B + 32 <= b \/ b + 32 <= B` by metis_tac[] >> gvs[])
   >> asm_rewrite_tac[])) >>
  (`w2_chain M2 hd ns` by (qunabbrev_tac `M2` >> irule w2_chain_write_frame >> conj_tac
   >- (simp[EVERY_MEM] >> rpt strip_tac >> `B + 32 <= b \/ b + 32 <= B` by metis_tac[] >> gvs[])
   >> asm_rewrite_tac[])) >>
  (`w2_chain M3 hd ns` by (qunabbrev_tac `M3` >> irule w2_chain_write_frame >> conj_tac
   >- (simp[EVERY_MEM] >> rpt strip_tac >> `hs + 8 <= b \/ b + 32 <= hs` by metis_tac[] >> gvs[])
   >> asm_rewrite_tac[])) >>
  (`w2_chain M4 hd ns` by (qunabbrev_tac `M4` >> irule w2_chain_write_frame >> conj_tac
   >- (simp[EVERY_MEM] >> rpt strip_tac >> Cases_on `b = hd`
       >- gvs[]
       >> (`hd + 32 <= b \/ b + 32 <= hd` by (qpat_x_assum `!nd. MEM nd ns /\ nd <> hd ==> hd + 32 <= nd \/ nd + 32 <= hd` (qspec_then `b` mp_tac) >> fs[]) >> gvs[]))
   >> asm_rewrite_tac[])) >>
  (simp[arena_chain_ok_def] >> qexists_tac `B::ns` >>
   `B NOTIN LIST_TO_SET ns` by (
       qpat_x_assum `LIST_TO_SET ns = IMAGE (ngc_addr l) (FDOM ct)` (fn th => simp[th]) >>
       simp[Abbr`B`, IN_IMAGE] >> metis_tac[ngc_addr_11]) >>
   conj_tac >- (PURE_ONCE_REWRITE_TAC[w2_chain_def] >> rpt conj_tac
      >- REFL_TAC
      >- fs[]
      >- (simp[EVERY_MEM] >> rpt strip_tac >> qpat_x_assum `!nd. MEM nd ns ==> B + 32 <= nd \/ nd + 32 <= B` (qspec_then `b` mp_tac) >> simp[])
      >> (qpat_x_assum `w2_next M4 B = hd` (fn th => PURE_ONCE_REWRITE_TAC[th]) >> first_assum ACCEPT_TAC)) >>
   conj_tac >- (PURE_ONCE_REWRITE_TAC[listTheory.ALL_DISTINCT] >> conj_tac
      >- fs[]
      >> first_assum ACCEPT_TAC) >>
   conj_tac >- (qpat_x_assum `LIST_TO_SET ns = IMAGE (ngc_addr l) (FDOM ct)` (fn th => PURE_REWRITE_TAC[listTheory.LIST_TO_SET_THM, th]) >> REWRITE_TAC[]) >>
   (rpt strip_tac >> Cases_on `i`
     >- (SIMP_TAC (srw_ss()) [] >> ASM_REWRITE_TAC[])
     >> (SIMP_TAC (srw_ss()) [] >> Cases_on `n`
         >- (`HD ns = hd` by (qpat_x_assum `ns = hd::t` (fn th => SIMP_TAC (srw_ss()) [th])) >>
             SIMP_TAC (srw_ss()) [] >> qpat_x_assum `HD ns = hd` (fn th => REWRITE_TAC[th]) >> ASM_REWRITE_TAC[])
         >> (`SUC n' < LENGTH ns` by fs[] >>
             `0 < LENGTH ns` by fs[] >>
             `EL 0 ns = hd` by (qpat_x_assum `ns = hd::t` (fn th => SIMP_TAC (srw_ss()) [th])) >>
             `MEM (EL (SUC n') ns) ns` by (irule rich_listTheory.EL_MEM >> fs[]) >>
             `EL (SUC n') ns <> hd` by (
                strip_tac >>
                `EL (SUC n') ns = EL 0 ns` by fs[] >>
                `(EL (SUC n') ns = EL 0 ns) <=> (SUC n' = 0)` by (irule listTheory.ALL_DISTINCT_EL_IMP >> fs[]) >>
                fs[]) >>
             `w3_prev M4 (EL (SUC n') ns) = w3_prev s.mem (EL (SUC n') ns)` by (
                SIMP_TAC (srw_ss()) [w3_prev_def] >>
                `load_le M4 (EL (SUC n') ns + 24) 8 = load_le s.mem (EL (SUC n') ns + 24) 8` by
                   (qpat_x_assum `!nd. MEM nd ns /\ nd <> hd ==> load_le M4 (nd + 24) 8 = load_le s.mem (nd + 24) 8` (qspec_then `EL (SUC n') ns` mp_tac) >> fs[]) >>
                fs[]) >>
             `w3_prev s.mem (EL (SUC n') ns) = EL n' ns + 16` by
                (qpat_x_assum `!i. i < LENGTH ns ==> w3_prev s.mem (EL i ns) = if i = 0 then hs else EL (i - 1) ns + 16` (qspec_then `SUC n'` mp_tac) >> fs[]) >>
             fs[]))))
QED

(* ---- No cheat and no oracle ---- *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("alloc_prepend_reaches", alloc_prepend_reaches),
           ("alloc_prepend_establishes", alloc_prepend_establishes)];
