(* The arena-link reader, and the mark loop's termination, for Fahr's memory model in HOL4.

   Companion to docs/design/memory-refinement.md. The byte bridge of memBridgeScript / memNgcBridgeScript models a
   block's semantic header word w0 and its field payload, but leaves w1/w2/w3 — the frc-internal bookkeeping words,
   among them the arena-chain links — unconstrained. The reclamation routines walk those w2 links: a node's "next in
   chain" pointer lives at byte offset 16 (word w2). This file adds the missing reader for that link chain and uses it
   to discharge the termination of one representative reclamation loop end to end, exercising the per-instruction
   executor (memExec), the well-founded loop driver (memLoop) and this reader together on a real sub-range of the
   pinned program.

   The loop in question is the header-marking walk: starting from a node pointer, it OR-s a mark bit into each node's
   w0 and follows the w2 link to the next, stopping at the null link. It touches only w0 of the node it is visiting,
   so the remaining link chain is undisturbed — the frame property proved here — and the chain gets one shorter each
   turn, so the walk is well founded.

   What is proved here:
     - load_le_write8_frame: an 8-byte write to a disjoint address leaves an 8-byte read unchanged.
     - w2_chain m a ns: the addresses ns form the w2-link chain from a in memory m (null-terminated, nodes 32-apart).
     - w2_chain_det: the chain from a given start is unique.
     - w2_chain_write_frame: an 8-byte write clear of every node's link word leaves the whole chain intact.
     - w2_clen m a: the chain's length (well defined by determinism); the loop's decreasing measure.
     - mark_step_reaches / mark_exit_reaches: one body turn, and the fall-through exit, as machine reaches-edges.
     - mark_loop_terminates (THE CAPSTONE): from any state parked at the loop head over a well-formed chain, the
       machine reaches the loop's exit. reaches_wf_loop_st, the reader frame and the executor step atoms compose. *)
Theory memDefrag
Ancestors
  machine memEmit memRun memExec memLoop memBridge list rich_list arithmetic
Libs
  wordsLib blastLib

(* ---- the reader: w2-link chains in flat memory ---- *)

(* An 8-byte write at x leaves an 8-byte read at a disjoint y unchanged. *)
Theorem load_le_write8_frame:
  (y + 8 <= x \/ x + 8 <= y) ==>
  load_le (mem_write m x 8 v) y 8 = load_le m y 8
Proof
  strip_tac >> irule load_le_cong >> rw[mem_write_def]
QED

(* The w2 link of the node based at byte address a: the 64-bit word at offset 16. *)
Definition w2_next_def:
  w2_next m a = w2n (load_le m (a + 16) 8 : word64)
End

(* ns is the w2-link chain walked from a: each node equals the running pointer, is non-null, the rest are pairwise
   32-apart from it (nodes do not overlap), and the rest is the chain from this node's w2 link. The empty chain means
   the running pointer is already null. *)
Definition w2_chain_def:
  (w2_chain m a [] <=> (a = 0)) /\
  (w2_chain m a (x::rest) <=>
     (a = x) /\ x <> 0 /\
     EVERY (\b. x + 32 <= b \/ b + 32 <= x) rest /\
     w2_chain m (w2_next m x) rest)
End

(* The chain from a fixed start in a fixed memory is unique. *)
Theorem w2_chain_det:
  !ns1 ns2 a m. w2_chain m a ns1 /\ w2_chain m a ns2 ==> (ns1 = ns2)
Proof
  Induct >> rw[w2_chain_def] >> Cases_on `ns2` >> fs[w2_chain_def] >> metis_tac[]
QED

(* An 8-byte write clear of every node's link word (offset 16) leaves the chain intact. *)
Theorem w2_chain_write_frame:
  !ns a m x v.
    EVERY (\b. x + 8 <= b + 16 \/ b + 24 <= x) ns /\ w2_chain m a ns ==>
    w2_chain (mem_write m x 8 v) a ns
Proof
  Induct_on `ns` >> rw[w2_chain_def] >>
  `w2_next (mem_write m x 8 v) a = w2_next m a` by
     (simp[w2_next_def] >> match_mp_tac load_le_write8_frame >> fs[]) >>
  pop_assum (fn th => REWRITE_TAC[th]) >>
  first_x_assum match_mp_tac >> fs[]
QED

(* ---- the measure: chain length ---- *)

(* The length of the (unique) chain from a in m. *)
Definition w2_clen_def:
  w2_clen m a = @n. ?ns. w2_chain m a ns /\ LENGTH ns = n
End

Theorem w2_clen_chain:
  w2_chain m a ns ==> w2_clen m a = LENGTH ns
Proof
  rw[w2_clen_def] >> SELECT_ELIM_TAC >> rw[] >- metis_tac[] >>
  metis_tac[w2_chain_det]
QED

(* nodes of a chain all fit: each node's 32-byte header (w0..w3) lies within the arena. *)
Definition nodes_ok_def:
  nodes_ok (msz:num) (ns:num list) <=> EVERY (\b. b + 24n <= msz) ns
End

(* ---- the mark loop, read off the pinned program, as machine reaches-edges ---- *)

(* One body turn (pcs 843..850): test the node pointer non-null, read w0, OR in the mark bit (0x100000),
   write w0 back, follow the w2 link into r4, and jump back to the head. Seven machine steps, landing at the
   head (843) over the shrunk chain -- the node's w0 is rewritten, its link read, nothing else touched. *)
Theorem mark_step_reaches:
  (p = prog_image canonical_prog mods msz grt iocap) /\
  s.pc = 843 /\ s.stat = Running /\ s.regs 4 <> 0w /\
  w2n (s.regs 4) + 24 <= p.mem_size /\ p.mem_size <= dimword (:64) /\ 7 <= s.fuel ==>
  ?s' v. reaches fo host p (s,w) (s',w) /\ s'.pc = 843 /\ s'.stat = Running /\ s'.fuel = s.fuel - 7 /\
         s'.mem = mem_write s.mem (w2n (s.regs 4)) 8 v /\ s'.regs 4 = load_le s.mem (w2n (s.regs 4) + 16) 8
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
  qexists_tac `s7` >> qexists_tac `s4.regs 5` >>
  `s4.regs 4 = s.regs 4` by (unabbrev_all_tac >> gvs[set_reg_def, combinTheory.APPLY_UPDATE_THM, width_bytes_def]) >>
  `s5.regs 4 = s.regs 4` by (unabbrev_all_tac >> gvs[set_reg_def, combinTheory.APPLY_UPDATE_THM, width_bytes_def]) >>
  `s4.mem = s.mem` by (unabbrev_all_tac >> simp[]) >>
  `s5.mem = mem_write s.mem (w2n (s.regs 4)) 8 (s4.regs 5)` by (unabbrev_all_tac >> gvs[set_reg_def, combinTheory.APPLY_UPDATE_THM, width_bytes_def]) >>
  `s7.mem = s5.mem` by (unabbrev_all_tac >> simp[]) >>
  `s7.regs 4 = load_le s5.mem (w2n (s.regs 4) + 16) 8` by (unabbrev_all_tac >> gvs[set_reg_def, combinTheory.APPLY_UPDATE_THM, width_bytes_def]) >>
  `load_le s5.mem (w2n (s.regs 4) + 16) 8 = load_le s.mem (w2n (s.regs 4) + 16) 8` by (asm_rewrite_tac[] >> irule load_le_write8_frame >> simp[]) >>
  `s7.pc = 843` by (unabbrev_all_tac >> simp[]) >>
  `s7.stat = Running` by (unabbrev_all_tac >> simp[]) >>
  `s7.fuel = s.fuel - 7` by (unabbrev_all_tac >> simp[]) >>
  rw[]
QED

(* The fall-through exit (pcs 843->844->851): a null node pointer makes the Bnz fall through to the Jmp that
   leaves the loop, reaching the post-loop pc 851 in two steps. *)
Theorem mark_exit_reaches:
  (p = prog_image canonical_prog mods msz grt iocap) /\
  s.pc = 843 /\ s.stat = Running /\ s.regs 4 = 0w /\ 2 <= s.fuel ==>
  ?s'. reaches fo host p (s,w) (s',w) /\ s'.pc = 851 /\ s'.stat = Running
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
  rw[]
QED

(* ---- the capstone: the measure machinery drives the mark loop to its exit ---- *)

(* Given a loop invariant and a measure at the loop head such that measure 0 reaches the exit and a positive
   measure drives one iteration to a smaller-measure invariant state, the loop reaches its exit. A fixed-world
   specialisation of reaches_wf_loop_st with the per-iteration edge folded into the measure-decrease hypothesis. *)
Theorem mark_loop_via_measure:
  (!s. Inv s /\ (m:state->num) s = 0 ==> ?s'. reaches fo host p (s,w) (s',w) /\ fin s') /\
  (!s. Inv s /\ m s <> 0 ==> ?s'. reaches fo host p (s,w) (s',w) /\ Inv s' /\ m s' < m s)
  ==> !s. Inv s ==> ?s'. reaches fo host p (s,w) (s',w) /\ fin s'
Proof
  strip_tac >>
  `!s. Inv s ==> (?s'. reaches fo host p (s,w) (s',w) /\ fin s') \/
                 (?s'. reaches fo host p (s,w) (s',w) /\ Inv s' /\ m s' < m s)` by
     (gen_tac >> strip_tac >> Cases_on `m s = 0` >- (disj1_tac >> metis_tac[]) >- (disj2_tac >> metis_tac[])) >>
  metis_tac[reaches_wf_loop_st]
QED

(* THE CAPSTONE. From any state parked at the loop head (843) over a well-formed, in-bounds w2 chain with enough
   fuel, the machine reaches the loop's exit (851). The measure is the chain length w2_clen; a non-empty chain
   runs one body turn (mark_step_reaches), the w0 write leaves the chain's links intact (w2_chain_write_frame) so
   the tail chain survives and the measure drops, and the empty chain takes the fall-through exit
   (mark_exit_reaches). reaches_wf_loop_st closes the induction. The reader, the executor step atoms and the loop
   driver compose end to end on one real reclamation loop. *)
Theorem mark_loop_terminates:
  (p = prog_image canonical_prog mods msz grt iocap) /\ p.mem_size <= dimword (:64) ==>
  !s. s.pc = 843 /\ s.stat = Running /\
      (?ns. w2_chain s.mem (w2n (s.regs 4)) ns /\ nodes_ok p.mem_size ns) /\
      7 * w2_clen s.mem (w2n (s.regs 4)) + 2 <= s.fuel
      ==> ?s'. reaches fo host p (s,w) (s',w) /\ s'.pc = 851 /\ s'.stat = Running
Proof
  strip_tac >>
  ho_match_mp_tac (Q.INST [`m` |-> `\s. w2_clen s.mem (w2n (s.regs 4))`] mark_loop_via_measure) >> conj_tac
  >- ( rpt strip_tac >> fs[] >>
       `ns = []` by (`LENGTH ns = 0` by metis_tac[w2_clen_chain] >> fs[listTheory.LENGTH_NIL]) >>
       `s.regs 4 = 0w` by fs[w2_chain_def, wordsTheory.w2n_eq_0] >>
       `2 <= s.fuel` by fs[] >> metis_tac[mark_exit_reaches])
  >- ( rpt strip_tac >>
       Cases_on `ns`
       >- (`w2_clen s.mem (w2n (s.regs 4)) = 0` by metis_tac[w2_clen_chain, listTheory.LENGTH] >> fs[])
       >- ( rename1 `w2_chain s.mem _ (x::rest)` >>
            `w2n (s.regs 4) = x /\ x <> 0 /\ EVERY (\b. x + 32 <= b \/ b + 32 <= x) rest /\ w2_chain s.mem (w2_next s.mem x) rest` by fs[w2_chain_def] >>
            `s.regs 4 <> 0w` by (strip_tac >> fs[]) >>
            `x + 24 <= p.mem_size /\ nodes_ok p.mem_size rest` by fs[nodes_ok_def] >>
            `w2_clen s.mem (w2n (s.regs 4)) = SUC (LENGTH rest)` by metis_tac[w2_clen_chain, listTheory.LENGTH] >>
            `7 <= s.fuel` by fs[] >>
            `?s2 v. reaches fo host p (s,w) (s2,w) /\ s2.pc = 843 /\ s2.stat = Running /\ s2.fuel = s.fuel - 7 /\ s2.mem = mem_write s.mem (w2n (s.regs 4)) 8 v /\ s2.regs 4 = load_le s.mem (w2n (s.regs 4) + 16) 8` by metis_tac[mark_step_reaches] >>
            `w2n (s2.regs 4) = w2_next s.mem x` by (asm_rewrite_tac[] >> simp[w2_next_def]) >>
            `EVERY (\b. x + 8 <= b + 16 \/ b + 24 <= x) rest` by (fs[listTheory.EVERY_MEM] >> rpt strip_tac >> res_tac >> decide_tac) >>
            `w2_chain s2.mem (w2_next s.mem x) rest` by (`s2.mem = mem_write s.mem x 8 v` by fs[] >> asm_rewrite_tac[] >> irule w2_chain_write_frame >> fs[]) >>
            `w2_chain s2.mem (w2n (s2.regs 4)) rest` by metis_tac[] >>
            `w2_clen s2.mem (w2n (s2.regs 4)) = LENGTH rest` by metis_tac[w2_clen_chain] >>
            qexists_tac `s2` >> rpt conj_tac >| [ metis_tac[], fs[], fs[], (qexists_tac `rest` >> fs[]), (fs[] >> decide_tac), (fs[] >> decide_tac) ] ) )
QED

(* ---- No cheat and no oracle ---- *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("load_le_write8_frame", load_le_write8_frame), ("w2_chain_det", w2_chain_det),
           ("w2_chain_write_frame", w2_chain_write_frame), ("w2_clen_chain", w2_clen_chain),
           ("mark_step_reaches", mark_step_reaches), ("mark_exit_reaches", mark_exit_reaches),
           ("mark_loop_via_measure", mark_loop_via_measure), ("mark_loop_terminates", mark_loop_terminates)];
