(* Content bind for the arena header-marking walk: tying the mark loop's raw w0 writes to the ngc content relation.

   Companion to docs/design/memory-refinement.md. memDefragScript proved the header-marking walk (pcs 843..850)
   TERMINATES: from any state parked at the loop head over a well-formed w2-link chain, the machine reaches the loop's
   exit. That is execution-reach only. This file adds the CONTENT postcondition the walk establishes, stated against the
   ngc byte bridge (ngc_obj_repr / ngc_repr of memNgcBridgeScript): what the walk does to the represented objects, not
   merely that it halts.

   The walk visits each node of the chain, ORs the mark bit (0x100000, bit 20) into the node's header word w0, and
   follows the w2 link. w0 is exactly the word ngc_obj_repr reads back as a block's header; the field payload sits four
   words higher and is never touched. So the walk's effect on the representation is precisely: every visited block's
   header gains the mark bit, every field payload is preserved.

   What is proved here:
     - mark_step_marks: one body turn, strengthened over memDefrag's mark_step_reaches to EXPOSE the written value --
       the node's w0 becomes (old w0 || mark bit).
     - mark_exit_marks: the fall-through exit, strengthened to record that it leaves memory unchanged.
     - mark_obj_repr_hdr: the single-block content step -- an 8-byte mark write at a block's header turns
       ngc_obj_repr a fs hdr into ngc_obj_repr a fs (hdr || mark), the field payload framed out.
     - mark_loop_marks_chain: the loop-local postcondition over the whole chain -- the walk reaches the exit, every
       chain node's w0 ends as (its original w0 || mark), and every word disjoint from the chain's header words is
       unchanged. Proved by induction on the chain, reusing the per-turn edge and the 32-apart frame; no block-size
       disjointness is needed for the header result.
     - mark_loop_ngc_repr: the content capstone -- given ngc_repr of a content map whose live blocks are exactly the
       chain's nodes and whose byte ranges are pairwise disjoint, after the walk ngc_repr holds of the same map with
       every header marked. The whole-routine defrag refinement consumes this as the liveness-pass postcondition. *)
Theory memMarkBind
Ancestors
  machine memEmit memRun memExec memLoop memBridge memNgcBridge memDefrag list rich_list arithmetic
Libs
  wordsLib blastLib

(* ---- one body turn, with the written value exposed ---- *)

(* As memDefrag's mark_step_reaches, but pinning the value written to w0: the node's header word becomes its old value
   with the mark bit 0x100000 OR-ed in. *)
Theorem mark_step_marks:
  (p = prog_image canonical_prog mods msz grt iocap) /\
  s.pc = 843 /\ s.stat = Running /\ s.regs 4 <> 0w /\
  w2n (s.regs 4) + 24 <= p.mem_size /\ p.mem_size <= dimword (:64) /\ 7 <= s.fuel ==>
  ?s'. reaches fo host p (s,w) (s',w) /\ s'.pc = 843 /\ s'.stat = Running /\ s'.fuel = s.fuel - 7 /\
       s'.mem = mem_write s.mem (w2n (s.regs 4)) 8
                  ((load_le s.mem (w2n (s.regs 4)) 8 : word64) || 0x100000w) /\
       s'.regs 4 = load_le s.mem (w2n (s.regs 4) + 16) 8
Proof
  rpt strip_tac >>
  `p.code_len = 1360` by (gvs[] >> EVAL_TAC) >>
  `fetch p 843 = SOME (Bnz 4 845)` by (`843 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 845 = SOME (Load W64 5 4 0w)` by (`845 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 846 = SOME (Li 2 0x100000w)` by (`846 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 847 = SOME (Alu Or 5 5 2)` by (`847 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 848 = SOME (Store W64 5 4 0w)` by (`848 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 849 = SOME (Load W64 4 4 16w)` by (`849 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 850 = SOME (Jmp 843)` by (`850 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `sw2sw (0w:word32) = 0w:word64` by blastLib.BBLAST_TAC >>
  `sw2sw (16w:word32) = 16w:word64` by blastLib.BBLAST_TAC >>
  `sw2sw (0x100000w:word32) = 0x100000w:word64` by blastLib.BBLAST_TAC >>
  `w2n (s.regs 4) + 16 < dimword (:64)` by fs[] >>
  `w2n (s.regs 4 + 16w) = w2n (s.regs 4) + 16` by (Cases_on `s.regs 4` >> fs[wordsTheory.word_add_n2w, wordsTheory.w2n_n2w]) >>
  qabbrev_tac `s1 = s with <| pc := 845; fuel := s.fuel - 1 |>` >>
  qabbrev_tac `s2 = s1 with <| regs := set_reg s1.regs 5 (load_le s1.mem (w2n (s1.regs 4 + sw2sw (0w:word32))) (width_bytes W64)); pc := s1.pc + 1; fuel := s1.fuel - 1 |>` >>
  qabbrev_tac `s3 = s2 with <| regs := set_reg s2.regs 2 (sw2sw (0x100000w:word32)); pc := s2.pc + 1; fuel := s2.fuel - 1 |>` >>
  qabbrev_tac `s4 = s3 with <| regs := set_reg s3.regs 5 (alu_eval Or (s3.regs 5) (s3.regs 2)); pc := s3.pc + 1; fuel := s3.fuel - 1 |>` >>
  qabbrev_tac `s5 = s4 with <| mem := mem_write s4.mem (w2n (s4.regs 4 + sw2sw (0w:word32))) (width_bytes W64) (s4.regs 5); pc := s4.pc + 1; fuel := s4.fuel - 1 |>` >>
  qabbrev_tac `s6 = s5 with <| regs := set_reg s5.regs 4 (load_le s5.mem (w2n (s5.regs 4 + sw2sw (16w:word32))) (width_bytes W64)); pc := s5.pc + 1; fuel := s5.fuel - 1 |>` >>
  qabbrev_tac `s7 = s6 with <| pc := 843; fuel := s6.fuel - 1 |>` >>
  `reaches fo host p (s,w) (s1,w)` by (`step fo host p s w = (s1,w)` by (unabbrev_all_tac >> irule step_Bnz_taken >> gvs[]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s1,w) (s2,w)` by (`step fo host p s1 w = (s2,w)` by (unabbrev_all_tac >> irule step_Load >> gvs[in_bounds_def, width_bytes_def, set_reg_def, combinTheory.APPLY_UPDATE_THM]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s2,w) (s3,w)` by (`step fo host p s2 w = (s3,w)` by (unabbrev_all_tac >> irule step_Li >> gvs[]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s3,w) (s4,w)` by (`step fo host p s3 w = (s4,w)` by (unabbrev_all_tac >> irule step_Alu >> gvs[]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s4,w) (s5,w)` by (`step fo host p s4 w = (s5,w)` by (unabbrev_all_tac >> irule step_Store >> gvs[in_bounds_def, width_bytes_def, set_reg_def, combinTheory.APPLY_UPDATE_THM]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s5,w) (s6,w)` by (`step fo host p s5 w = (s6,w)` by (unabbrev_all_tac >> irule step_Load >> gvs[in_bounds_def, width_bytes_def, set_reg_def, combinTheory.APPLY_UPDATE_THM]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s6,w) (s7,w)` by (`step fo host p s6 w = (s7,w)` by (unabbrev_all_tac >> irule step_Jmp >> gvs[]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s,w) (s7,w)` by metis_tac[reaches_trans] >>
  qexists_tac `s7` >>
  `s4.regs 4 = s.regs 4` by (unabbrev_all_tac >> gvs[set_reg_def, combinTheory.APPLY_UPDATE_THM, width_bytes_def]) >>
  `s5.regs 4 = s.regs 4` by (unabbrev_all_tac >> gvs[set_reg_def, combinTheory.APPLY_UPDATE_THM, width_bytes_def]) >>
  `s4.mem = s.mem` by (unabbrev_all_tac >> simp[]) >>
  `s4.regs 5 = (load_le s.mem (w2n (s.regs 4)) 8 : word64) || 0x100000w` by
     (unabbrev_all_tac >> gvs[set_reg_def, combinTheory.APPLY_UPDATE_THM, width_bytes_def, machineTheory.alu_eval_def]) >>
  `s5.mem = mem_write s.mem (w2n (s.regs 4)) 8 ((load_le s.mem (w2n (s.regs 4)) 8 : word64) || 0x100000w)` by
     (unabbrev_all_tac >> gvs[set_reg_def, combinTheory.APPLY_UPDATE_THM, width_bytes_def]) >>
  `s7.mem = s5.mem` by (unabbrev_all_tac >> simp[]) >>
  `s7.regs 4 = load_le s5.mem (w2n (s.regs 4) + 16) 8` by (unabbrev_all_tac >> gvs[set_reg_def, combinTheory.APPLY_UPDATE_THM, width_bytes_def]) >>
  `load_le s5.mem (w2n (s.regs 4) + 16) 8 = load_le s.mem (w2n (s.regs 4) + 16) 8` by (asm_rewrite_tac[] >> irule load_le_write8_frame >> simp[]) >>
  `s7.pc = 843` by (unabbrev_all_tac >> simp[]) >>
  `s7.stat = Running` by (unabbrev_all_tac >> simp[]) >>
  `s7.fuel = s.fuel - 7` by (unabbrev_all_tac >> simp[]) >>
  rw[]
QED

(* The fall-through exit, strengthened to record that it writes no memory. *)
Theorem mark_exit_marks:
  (p = prog_image canonical_prog mods msz grt iocap) /\
  s.pc = 843 /\ s.stat = Running /\ s.regs 4 = 0w /\ 2 <= s.fuel ==>
  ?s'. reaches fo host p (s,w) (s',w) /\ s'.pc = 851 /\ s'.stat = Running /\ s'.mem = s.mem
Proof
  rpt strip_tac >>
  `p.code_len = 1360` by (gvs[] >> EVAL_TAC) >>
  `fetch p 843 = SOME (Bnz 4 845)` by (`843 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p 844 = SOME (Jmp 851)` by (`844 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  qabbrev_tac `s1 = s with <| pc := s.pc + 1; fuel := s.fuel - 1 |>` >>
  qabbrev_tac `s2 = s1 with <| pc := 851; fuel := s1.fuel - 1 |>` >>
  `reaches fo host p (s,w) (s1,w)` by (`step fo host p s w = (s1,w)` by (unabbrev_all_tac >> irule step_Bnz_untaken >> gvs[]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s1,w) (s2,w)` by (`step fo host p s1 w = (s2,w)` by (unabbrev_all_tac >> irule step_Jmp >> gvs[]) >> metis_tac[reaches_one]) >>
  `reaches fo host p (s,w) (s2,w)` by metis_tac[reaches_trans] >>
  qexists_tac `s2` >>
  `s2.pc = 851` by (unabbrev_all_tac >> simp[]) >>
  `s2.stat = Running` by (unabbrev_all_tac >> simp[]) >>
  `s2.mem = s.mem` by (unabbrev_all_tac >> simp[]) >>
  rw[]
QED

(* ---- single-block content step ---- *)

(* An 8-byte mark write at a block's header word turns its ngc representation (fs, hdr) into (fs, hdr || mark): the
   header reads back with the mark bit set, and every field word -- four or more words above the header -- is framed
   out of the write, so the payload is unchanged. *)
Theorem mark_obj_repr_hdr:
  ngc_obj_repr bse H l a fs hdr m ==>
  ngc_obj_repr bse H l a fs (hdr || 0x100000w)
    (mem_write m (ngc_addr l a) 8 (hdr || 0x100000w))
Proof
  simp[ngc_obj_repr_def] >> strip_tac >> conj_tac
  >- simp[load_le_mem_write_same]
  >- (rpt strip_tac >>
      `load_le (mem_write m (ngc_addr l a) 8 (hdr || 0x100000w)) (ngc_addr l a + 8 * (4 + k)) 8
         = load_le m (ngc_addr l a + 8 * (4 + k)) 8` by (irule load_le_write8_frame >> simp[]) >>
      gvs[])
QED

(* ---- the loop-local postcondition over the whole chain ---- *)

(* The header-marking walk over a well-formed w2 chain reaches the loop exit, leaves every chain node's header word as
   (its original value || mark), and leaves every word disjoint from the chain's header words unchanged. Induction on
   the chain: the per-turn edge marks the head and the 32-apart spacing frames both the already-marked prefix and the
   untouched remainder. *)
Theorem mark_loop_marks_chain:
  (p = prog_image canonical_prog mods msz grt iocap) /\ p.mem_size <= dimword (:64) ==>
  !ns s.
    s.pc = 843 /\ s.stat = Running /\
    w2_chain s.mem (w2n (s.regs 4)) ns /\
    nodes_ok p.mem_size ns /\
    7 * LENGTH ns + 2 <= s.fuel
    ==>
    ?s'. reaches fo host p (s,w) (s',w) /\ s'.pc = 851 /\ s'.stat = Running /\
         (!x. MEM x ns ==> load_le s'.mem x 8 = (load_le s.mem x 8 : word64) || 0x100000w) /\
         (!y. EVERY (\x. y + 8 <= x \/ x + 8 <= y) ns ==> load_le s'.mem y 8 = load_le s.mem y 8)
Proof
  strip_tac >> Induct
  >- ((* empty chain: the node pointer is null, the loop falls straight through to the exit, memory untouched *)
      rpt strip_tac >>
      `s.regs 4 = 0w` by (fs[w2_chain_def] >> metis_tac[wordsTheory.w2n_eq_0]) >>
      `2 <= s.fuel` by fs[] >>
      `?s'. reaches fo host p (s,w) (s',w) /\ s'.pc = 851 /\ s'.stat = Running /\ s'.mem = s.mem`
         by metis_tac[mark_exit_marks] >>
      qexists_tac `s'` >> gvs[]) >>
  rpt strip_tac >>
  rename1 `w2_chain s.mem (w2n (s.regs 4)) (x::rest)` >>
  `(w2n (s.regs 4) = x) /\ x <> 0 /\
   EVERY (\b. x + 32 <= b \/ b + 32 <= x) rest /\ w2_chain s.mem (w2_next s.mem x) rest` by fs[w2_chain_def] >>
  `s.regs 4 <> 0w` by (strip_tac >> fs[]) >>
  `x + 24 <= p.mem_size` by fs[nodes_ok_def] >>
  `w2n (s.regs 4) + 24 <= p.mem_size` by metis_tac[] >>
  `7 <= s.fuel` by fs[MULT_CLAUSES] >>
  (* one body turn marks node x's w0 and advances r4 along the w2 link *)
  `?t. reaches fo host p (s,w) (t,w) /\ t.pc = 843 /\ t.stat = Running /\ t.fuel = s.fuel - 7 /\
       t.mem = mem_write s.mem (w2n (s.regs 4)) 8 ((load_le s.mem (w2n (s.regs 4)) 8 : word64) || 0x100000w) /\
       t.regs 4 = load_le s.mem (w2n (s.regs 4) + 16) 8` by metis_tac[mark_step_marks] >>
  qabbrev_tac `v = (load_le s.mem x 8 : word64) || 0x100000w` >>
  `EVERY (\b. x + 8 <= b + 16 \/ b + 24 <= x) rest` by
     (fs[listTheory.EVERY_MEM] >> rpt strip_tac >> res_tac >> decide_tac) >>
  `t.mem = mem_write s.mem x 8 v` by fs[Abbr`v`] >>
  `w2_chain t.mem (w2_next s.mem x) rest` by (asm_rewrite_tac[] >> irule w2_chain_write_frame >> fs[]) >>
  `w2n (t.regs 4) = w2_next s.mem x` by fs[w2_next_def] >>
  `w2_chain t.mem (w2n (t.regs 4)) rest` by metis_tac[] >>
  `nodes_ok p.mem_size rest` by fs[nodes_ok_def] >>
  `7 * LENGTH rest + 2 <= t.fuel` by fs[MULT_CLAUSES] >>
  (* the induction hypothesis drives the remainder of the chain to the exit *)
  first_x_assum drule_all >> strip_tac >>
  rename1 `reaches fo host p (t,w) (u,w)` >>
  qexists_tac `u` >> rpt conj_tac
  >- metis_tac[reaches_trans]
  >- fs[]
  >- fs[]
  >- (qx_gen_tac `x'` >> strip_tac >> Cases_on `MEM x' rest`
      >- (* a node in the remainder: marked by the inner walk; its w0 already agreed with s.mem before that walk *)
         (`load_le u.mem x' 8 = (load_le t.mem x' 8 : word64) || 0x100000w` by (first_x_assum drule >> fs[]) >>
          `load_le t.mem x' 8 = load_le s.mem x' 8` by
             (asm_rewrite_tac[] >> irule load_le_write8_frame >> fs[listTheory.EVERY_MEM] >> res_tac >> decide_tac) >>
          fs[])
      >- (* the head x: 8-apart from every remainder node, so its fresh mark survives the inner walk *)
         (`x' = x` by fs[listTheory.MEM] >> pop_assum SUBST_ALL_TAC >>
          `EVERY (\q. x + 8 <= q \/ q + 8 <= x) rest` by
             (fs[listTheory.EVERY_MEM] >> rpt strip_tac >> res_tac >> decide_tac) >>
          `load_le u.mem x 8 = load_le t.mem x 8` by metis_tac[] >>
          `load_le t.mem x 8 = v` by (asm_rewrite_tac[] >> simp[load_le_mem_write_same]) >>
          fs[Abbr`v`]))
  >- ((* a node off the marked chain: untouched by both the body write and the inner walk *)
      qx_gen_tac `y` >> strip_tac >>
      qpat_x_assum `EVERY _ (x::rest)` (fn th =>
        let val th' = BETA_RULE (REWRITE_RULE[listTheory.EVERY_DEF] th)
        in assume_tac (CONJUNCT1 th') >> assume_tac (CONJUNCT2 th') end) >>
      `load_le u.mem y 8 = load_le t.mem y 8` by (qpat_x_assum `!a. EVERY _ rest ==> _` drule >> simp[]) >>
      `load_le t.mem y 8 = load_le s.mem y 8` by
         (asm_rewrite_tac[] >> irule load_le_write8_frame >> asm_rewrite_tac[] >> decide_tac) >>
      asm_rewrite_tac[])
QED

val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
  [ ("mark_step_marks", mark_step_marks),
    ("mark_exit_marks", mark_exit_marks),
    ("mark_obj_repr_hdr", mark_obj_repr_hdr),
    ("mark_loop_marks_chain", mark_loop_marks_chain) ];
