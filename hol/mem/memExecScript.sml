(* The straight-line block executor over nanoFahr bytecode, for HOL4.

   Companion to docs/design/memory-refinement.md ("the bytecode implements the GC machine"). Built on the block-run
   Hoare schema (memRunScript.sml). Where memRun gives the block-level glue (reaches / htriple / run_frame), this layer
   gives the per-instruction ATOMS the routine proofs decompile with: one `step_*` lemma per emitted instruction form,
   each reducing a single `step` at a Running, fuelled, in-code pc with a known fetched instruction to an explicit next
   state. Every core opcode costs 1 (cost = opcode_cost = 1), so `s.fuel <> 0` is the whole fuel precondition.

   `reaches_one` turns one step into a reaches-edge, so a run through a loop-free routine is these atoms chained by
   reaches_trans: fetch_canonical_prog (memEmit) names the instruction at each pc, a step_* lemma advances the state,
   reaches_trans glues the edges.

   The sub-range layer pins a routine's extent and its RETURN positions by READING THE PINNED PROGRAM, never by
   hardcoding an offset: `routine_rets lo hi` is the list of pcs in [lo,hi) whose instruction is the return `Jr 15`
   (frc's return convention: an indirect jump through the link register, r15), and `routine_loopfree lo hi` certifies
   the range has no back-edge (every Bnz/Jmp target is forward). Both are computed from canonical_prog by EVAL, so a
   re-emit that moves the code cannot desync them. For the is-alive routine (dead_entry) these evaluate to the four
   return pcs [106;113;152;154] and T.

   The capstone here, `is_alive_null_returns`, validates the whole toolchain on the loop-free routine end to end: a run
   of canonical_prog from dead_entry on a null argument walks the real emitted instructions Li;Bnz;Jr and returns
   through r15 with the alive answer (1) in r0. The full multi-path is-alive -> abstract-aliveness binding, and the
   looped routines, build on these same atoms.

   Tag-clean: the build fails if any listed theorem rests on cheat, an oracle or an axiom. *)
Theory memExec
Ancestors
  machine memEmit memRun arithmetic list rich_list pair words
Libs
  wordsLib

Overload CPROG[local] = “canonical_prog”

(* ---- the executor's atoms: one step at a known instruction ---- *)

(* Every core opcode costs 1, so a Running, fuelled, in-code step with a decoded instruction reduces to exec of that
   instruction on the fuel-charged state. These are the single-instruction Hoare facts the decompiler chains. *)

Theorem step_Li:
  s.stat = Running /\ s.pc + 1 < p.code_len /\ fetch p s.pc = SOME (Li a imm) /\ s.fuel <> 0 ==>
  step fo host p s w = (s with <| regs := set_reg s.regs a (sw2sw imm); pc := s.pc + 1; fuel := s.fuel - 1 |>, w)
Proof
  rpt strip_tac >> `s.pc < p.code_len` by decide_tac >>
  simp[step_def, step_cost_def, cost_def, opcode_cost_def, exec_def, goto_def, state_component_equality]
QED

Theorem step_Mov:
  s.stat = Running /\ s.pc + 1 < p.code_len /\ fetch p s.pc = SOME (Mov a b) /\ s.fuel <> 0 ==>
  step fo host p s w = (s with <| regs := set_reg s.regs a (s.regs b); pc := s.pc + 1; fuel := s.fuel - 1 |>, w)
Proof
  rpt strip_tac >> `s.pc < p.code_len` by decide_tac >>
  simp[step_def, step_cost_def, cost_def, opcode_cost_def, exec_def, goto_def, state_component_equality]
QED

Theorem step_Alu:
  s.stat = Running /\ s.pc + 1 < p.code_len /\ fetch p s.pc = SOME (Alu f a b c) /\ s.fuel <> 0 ==>
  step fo host p s w =
    (s with <| regs := set_reg s.regs a (alu_eval f (s.regs b) (s.regs c)); pc := s.pc + 1; fuel := s.fuel - 1 |>, w)
Proof
  rpt strip_tac >> `s.pc < p.code_len` by decide_tac >>
  simp[step_def, step_cost_def, cost_def, opcode_cost_def, exec_def, goto_def, state_component_equality]
QED

Theorem step_Load:
  s.stat = Running /\ s.pc + 1 < p.code_len /\ fetch p s.pc = SOME (Load wd a b imm) /\ s.fuel <> 0 /\
  in_bounds p (w2n (s.regs b + sw2sw imm)) (width_bytes wd) ==>
  step fo host p s w =
    (s with <| regs := set_reg s.regs a (load_le s.mem (w2n (s.regs b + sw2sw imm)) (width_bytes wd));
               pc := s.pc + 1; fuel := s.fuel - 1 |>, w)
Proof
  rpt strip_tac >> `s.pc < p.code_len` by decide_tac >>
  `in_bounds p (w2n (sw2sw imm + s.regs b)) (width_bytes wd)` by metis_tac[wordsTheory.WORD_ADD_COMM] >>
  simp[step_def, step_cost_def, cost_def, opcode_cost_def, exec_def, goto_def, state_component_equality]
QED

Theorem step_Store:
  s.stat = Running /\ s.pc + 1 < p.code_len /\ fetch p s.pc = SOME (Store wd a b imm) /\ s.fuel <> 0 /\
  in_bounds p (w2n (s.regs b + sw2sw imm)) (width_bytes wd) ==>
  step fo host p s w =
    (s with <| mem := mem_write s.mem (w2n (s.regs b + sw2sw imm)) (width_bytes wd) (s.regs a);
               pc := s.pc + 1; fuel := s.fuel - 1 |>, w)
Proof
  rpt strip_tac >> `s.pc < p.code_len` by decide_tac >>
  `in_bounds p (w2n (sw2sw imm + s.regs b)) (width_bytes wd)` by metis_tac[wordsTheory.WORD_ADD_COMM] >>
  simp[step_def, step_cost_def, cost_def, opcode_cost_def, exec_def, goto_def, state_component_equality]
QED

Theorem step_Bnz_untaken:
  s.stat = Running /\ s.pc + 1 < p.code_len /\ fetch p s.pc = SOME (Bnz a t) /\ s.regs a = 0w /\ s.fuel <> 0 ==>
  step fo host p s w = (s with <| pc := s.pc + 1; fuel := s.fuel - 1 |>, w)
Proof
  rpt strip_tac >> `s.pc < p.code_len` by decide_tac >>
  simp[step_def, step_cost_def, cost_def, opcode_cost_def, exec_def, goto_def, state_component_equality]
QED

Theorem step_Bnz_taken:
  s.stat = Running /\ s.pc < p.code_len /\ t < p.code_len /\ fetch p s.pc = SOME (Bnz a t) /\
  s.regs a <> 0w /\ s.fuel <> 0 ==>
  step fo host p s w = (s with <| pc := t; fuel := s.fuel - 1 |>, w)
Proof
  rpt strip_tac >>
  simp[step_def, step_cost_def, cost_def, opcode_cost_def, exec_def, goto_def, state_component_equality]
QED

Theorem step_Jmp:
  s.stat = Running /\ s.pc < p.code_len /\ t < p.code_len /\ fetch p s.pc = SOME (Jmp t) /\ s.fuel <> 0 ==>
  step fo host p s w = (s with <| pc := t; fuel := s.fuel - 1 |>, w)
Proof
  rpt strip_tac >>
  simp[step_def, step_cost_def, cost_def, opcode_cost_def, exec_def, goto_def, state_component_equality]
QED

Theorem step_Jal:
  s.stat = Running /\ s.pc < p.code_len /\ t < p.code_len /\ fetch p s.pc = SOME (Jal a t) /\ s.fuel <> 0 ==>
  step fo host p s w = (s with <| regs := set_reg s.regs a (n2w (s.pc + 1)); pc := t; fuel := s.fuel - 1 |>, w)
Proof
  rpt strip_tac >>
  simp[step_def, step_cost_def, cost_def, opcode_cost_def, exec_def, goto_def, state_component_equality]
QED

(* The return: an indirect jump through the link register r15. Left in goto form (the target is the caller's pc). *)
Theorem step_Jr:
  s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME (Jr a) /\ s.fuel <> 0 ==>
  step fo host p s w = (goto p s.regs s.mem (s with fuel := s.fuel - 1) (w2n (s.regs a)), w)
Proof
  rpt strip_tac >> simp[step_def, step_cost_def, cost_def, opcode_cost_def, exec_def]
QED

(* One step is a reaches-edge, so the step_* atoms chain through reaches_trans. *)
Theorem reaches_one:
  reaches fo host p (s, w) (step fo host p s w)
Proof
  rw[reaches_def] >> qexists_tac `SUC 0` >> Cases_on `step fo host p s w` >> rw[run_def]
QED

(* ---- routine sub-ranges and their RETURN pcs, derived from the pinned program ---- *)

Definition sub_range_def:
  sub_range lo hi pc <=> lo <= pc /\ pc < hi
End

(* The return pcs of the routine occupying [lo,hi): the positions whose instruction is the return `Jr 15`. Computed
   from canonical_prog, so a re-emit that relocates the code recomputes them -- no hardcoded offset to desync. *)
Definition routine_rets_def:
  routine_rets lo hi = FILTER (\i. EL i canonical_prog = Jr 15) (GENLIST (\k. lo + k) (hi - lo))
End

(* The loop-free certificate: inside [lo,hi) every branch/jump target is strictly forward, so there is no back-edge and
   the straight-line atoms suffice. (A Jr exits the range, so it is not a within-range edge.) *)
Definition routine_loopfree_def:
  routine_loopfree lo hi <=>
    EVERY (\pc. case EL pc canonical_prog of Bnz a t => pc < t | Jmp t => pc < t | _ => T)
          (GENLIST (\k. lo + k) (hi - lo))
End

(* The is-alive routine [dead_entry, reset_entry) is loop-free and returns at exactly these four pcs. *)
Theorem dead_range_rets:
  routine_rets dead_entry reset_entry = [106; 113; 152; 154]
Proof
  rw[routine_rets_def] >> EVAL_TAC
QED

Theorem dead_range_loopfree:
  routine_loopfree dead_entry reset_entry
Proof
  rw[routine_loopfree_def] >> EVAL_TAC
QED

(* ---- validation: the loop-free routine, end to end on the real emitted instructions ---- *)

(* is-alive of a null reference returns "alive" (1 in r0) through the entry path: dead_entry walks
   Li 0 1w ; Bnz 1 107 (not taken, the argument r1 is 0) ; Jr 15 (return through the link register). This exercises
   fetch_canonical_prog, the step_* atoms, reaches_one and reaches_trans against canonical_prog itself. *)
Theorem is_alive_null_returns:
  (p = prog_image canonical_prog mods msz grt iocap) /\
  s.pc = dead_entry /\ s.stat = Running /\ s.regs 1 = 0w /\ 3 <= s.fuel /\
  w2n (s.regs 15) < LENGTH canonical_prog ==>
  ?s'. reaches fo host p (s, w) (s', w) /\
       s'.stat = Running /\ s'.pc = w2n (s.regs 15) /\ s'.regs 0 = 1w
Proof
  rpt strip_tac >>
  `p.code_len = 1360` by (gvs[] >> EVAL_TAC) >>
  `fetch p s.pc = SOME (Li 0 1w)` by
     (`s.pc < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p (s.pc + 1) = SOME (Bnz 1 107)` by
     (`s.pc + 1 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `fetch p (s.pc + 2) = SOME (Jr 15)` by
     (`s.pc + 2 < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `s.pc + 1 < p.code_len /\ s.pc + 2 < p.code_len` by (gvs[] >> EVAL_TAC) >>
  `s.fuel <> 0 /\ s.fuel - 1 <> 0 /\ s.fuel - 2 <> 0` by decide_tac >>
  `w2n (s.regs 15) < p.code_len` by (`LENGTH canonical_prog = 1360` by EVAL_TAC >> gvs[]) >>
  (* With the fetch facts fixed, drop the equations for pc and the program so the simplifier keeps the state symbolic
     (otherwise it rewrites s.pc / p under the fetch facts and desyncs them). *)
  qpat_x_assum `s.pc = dead_entry` kall_tac >>
  qpat_x_assum `p = prog_image _ _ _ _ _` kall_tac >>
  (* three reaches-edges, each one step; the state after step k is written shallow in s. The step is reduced by
     unfolding step/exec directly -- the fetched instruction fixes the case, so this matches the step_* atoms above.
     D is the register file after the Li, carried through the Bnz (untaken, r1 = 0) and the Jr (return via r15). *)
  qabbrev_tac `D = set_reg s.regs 0 (sw2sw (1w:word32))` >>
  `D 1 = 0w` by simp[Abbr`D`, set_reg_def, combinTheory.APPLY_UPDATE_THM] >>
  `D 15 = s.regs 15` by simp[Abbr`D`, set_reg_def, combinTheory.APPLY_UPDATE_THM] >>
  `reaches fo host p (s, w) (s with <| regs := D; pc := s.pc + 1; fuel := s.fuel - 1 |>, w)` by
     (`step fo host p s w = (s with <| regs := D; pc := s.pc + 1; fuel := s.fuel - 1 |>, w)`
         by simp[step_def, step_cost_def, cost_def, opcode_cost_def, exec_def, goto_def, Abbr`D`,
                 set_reg_def, state_component_equality] >>
      metis_tac[reaches_one]) >>
  `reaches fo host p (s with <| regs := D; pc := s.pc + 1; fuel := s.fuel - 1 |>, w)
                     (s with <| regs := D; pc := s.pc + 2; fuel := s.fuel - 2 |>, w)` by
     (`step fo host p (s with <| regs := D; pc := s.pc + 1; fuel := s.fuel - 1 |>) w =
         (s with <| regs := D; pc := s.pc + 2; fuel := s.fuel - 2 |>, w)`
         by simp[step_def, step_cost_def, cost_def, opcode_cost_def, exec_def, goto_def,
                 set_reg_def, state_component_equality] >>
      metis_tac[reaches_one]) >>
  `reaches fo host p (s with <| regs := D; pc := s.pc + 2; fuel := s.fuel - 2 |>, w)
                     (s with <| regs := D; pc := w2n (s.regs 15); fuel := s.fuel - 3 |>, w)` by
     (`step fo host p (s with <| regs := D; pc := s.pc + 2; fuel := s.fuel - 2 |>) w =
         (s with <| regs := D; pc := w2n (s.regs 15); fuel := s.fuel - 3 |>, w)`
         by simp[step_def, step_cost_def, cost_def, opcode_cost_def, exec_def, goto_def,
                 set_reg_def, state_component_equality] >>
      metis_tac[reaches_one]) >>
  qexists_tac `s with <| regs := D; pc := w2n (s.regs 15); fuel := s.fuel - 3 |>` >>
  rpt conj_tac
  >- metis_tac[reaches_trans]
  >- simp[]
  >- simp[]
  >- (simp[Abbr`D`, set_reg_def, combinTheory.APPLY_UPDATE_THM] >> EVAL_TAC)
QED

(* ---- No cheat and no oracle ---- *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("step_Li", step_Li), ("step_Mov", step_Mov), ("step_Alu", step_Alu), ("step_Load", step_Load),
           ("step_Store", step_Store), ("step_Bnz_untaken", step_Bnz_untaken), ("step_Bnz_taken", step_Bnz_taken),
           ("step_Jmp", step_Jmp), ("step_Jal", step_Jal), ("step_Jr", step_Jr), ("reaches_one", reaches_one),
           ("dead_range_rets", dead_range_rets), ("dead_range_loopfree", dead_range_loopfree),
           ("is_alive_null_returns", is_alive_null_returns)];
