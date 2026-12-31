(* The looped-routine technique over nanoFahr bytecode, for HOL4.

   Companion to docs/design/memory-refinement.md ("the bytecode implements the GC machine"). Built on the block-run
   schema (memRunScript.sml) and the per-instruction atoms (memExecScript.sml). memExec decompiles a LOOP-FREE routine
   by chaining step atoms through reaches_trans; a routine with a back-edge needs a termination argument, and this layer
   supplies it: a well-founded measure lemma over `reaches`, validated on the first routine whose emitted code actually
   loops.

   `reaches_wf_loop` is the measure machinery: if from every state satisfying a loop invariant the machine either
   reaches a final state or reaches a smaller-measure invariant state, then it reaches a final state. It is complete
   (well-founded) induction on the measure, with the invariant steps composed by reaches_trans -- so one back-edge
   traversal shrinks the measure and the induction closes. `reaches_wf_loop_st` is the fixed-world specialisation the
   routine proofs use directly.

   The back-edge is read off the pinned program, not hardcoded, the same discipline memExec uses for return pcs:
   `routine_backedges lo hi` lists the pcs in [lo,hi) carrying a `Jmp` whose target lands earlier inside the routine.
   For the arena-reset routine (reset_entry = 155) this evaluates to [164]; the return list `routine_rets` evaluates
   to [162]; and the back-edge at 164 is `Jmp 158`, so the loop head is pc 158 -- all derived by EVAL, so a re-emit
   that moves the code cannot desync them.

   `reset_backedge_edge` executes that real back-edge: one `step` of `canonical_prog` at pc 164 (`Jmp 158`) is a
   reaches-edge back to the loop head. `reset_loop_reaches_return` is the capstone: it feeds that concrete back-edge
   into the measure lemma, so a loop whose body makes measure progress each iteration reaches the routine's return.
   The per-iteration body (the arena node the loop frees, and the sub-call at 163) is abstracted as the invariant's
   supplied progress -- this validates the LOOP TECHNIQUE, not reset's full arena semantics, which is proved later when
   each routine is bound to its machine label. The looped payoff routines (defrag, collect) reuse this measure
   machinery and the derived back-edge discipline.

   Tag-clean: the build fails if any listed theorem rests on cheat, an oracle or an axiom. *)
Theory memLoop
Ancestors
  machine memEmit memRun memExec arithmetic list rich_list pair words
Libs
  wordsLib

(* ---- the measure machinery: a well-founded loop over reaches ---- *)

(* General form (any state encoding `f` into the machine's (state # world) pairs): if from every invariant state the
   machine reaches a final state or reaches a strictly-smaller-measure invariant state, it reaches a final state.
   Complete induction on the measure; the invariant steps chain by reaches_trans. *)
Theorem reaches_wf_loop:
  (!st:'s. P st ==> (?st'. reaches fo host p (f st) (f st') /\ fin st') \/
                    (?st'. reaches fo host p (f st) (f st') /\ P st' /\ (m:'s->num) st' < m st)) ==>
  !st. P st ==> ?st'. reaches fo host p (f st) (f st') /\ fin st'
Proof
  strip_tac >>
  `!n st. m st = n /\ P st ==> ?st'. reaches fo host p (f st) (f st') /\ fin st'` suffices_by metis_tac[] >>
  completeInduct_on `n` >> rpt strip_tac >>
  first_x_assum (qspec_then `st` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  metis_tac[reaches_trans]
QED

(* The fixed-world specialisation the routine proofs use: the loop runs at one world w, indexed by machine states. *)
Theorem reaches_wf_loop_st:
  (!s. P s ==> (?s'. reaches fo host p (s,w) (s',w) /\ fin s') \/
               (?s'. reaches fo host p (s,w) (s',w) /\ P s' /\ (m:state->num) s' < m s)) ==>
  !s. P s ==> ?s'. reaches fo host p (s,w) (s',w) /\ fin s'
Proof
  strip_tac >>
  `!n s. m s = n /\ P s ==> ?s'. reaches fo host p (s,w) (s',w) /\ fin s'` suffices_by metis_tac[] >>
  completeInduct_on `n` >> rpt strip_tac >>
  first_x_assum (qspec_then `s` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  metis_tac[reaches_trans]
QED

(* ---- the back-edge, read off the pinned program ---- *)

(* The pcs in [lo,hi) carrying a Jmp whose target lands earlier inside the routine -- a back-edge. Computed from
   canonical_prog, the same discipline memExec's routine_rets uses for return pcs. *)
Definition routine_backedges_def:
  routine_backedges lo hi =
    FILTER (\i. case EL i canonical_prog of Jmp t => lo <= t /\ t < i | _ => F)
           (GENLIST (\k. lo + k) (hi - lo))
End

(* The arena-reset routine (reset_entry = 155): its return pc and its single back-edge, both derived. *)
Theorem reset_rets:
  routine_rets reset_entry (reset_entry + 10) = [162]
Proof
  EVAL_TAC
QED

Theorem reset_backedges:
  routine_backedges reset_entry (reset_entry + 10) = [164]
Proof
  EVAL_TAC
QED

(* The back-edge at 164 jumps to 158, so the loop head is pc 158 -- not a hardcoded offset but the Jmp's target. *)
Theorem reset_backedge_target:
  EL 164 canonical_prog = Jmp 158
Proof
  EVAL_TAC
QED

(* One step of the real emitted back-edge (pc 164 = Jmp 158) is a reaches-edge back to the loop head. *)
Theorem reset_backedge_edge:
  (p = prog_image canonical_prog mods msz grt iocap) /\ s.pc = 164 /\ s.stat = Running /\ s.fuel <> 0 ==>
  reaches fo host p (s, w) (s with <| pc := 158; fuel := s.fuel - 1 |>, w)
Proof
  rpt strip_tac >>
  `p.code_len = 1360` by (gvs[] >> EVAL_TAC) >>
  `fetch p s.pc = SOME (Jmp 158)` by
     (`s.pc < LENGTH canonical_prog` by (gvs[] >> EVAL_TAC) >> simp[fetch_canonical_prog] >> gvs[] >> EVAL_TAC) >>
  `s.pc < p.code_len /\ 158 < p.code_len` by (gvs[] >> EVAL_TAC) >>
  `step fo host p s w = (s with <| pc := 158; fuel := s.fuel - 1 |>, w)` by (irule step_Jmp >> simp[]) >>
  metis_tac[reaches_one]
QED

(* ---- the capstone: the measure machinery drives the real back-edge to the routine's return ---- *)

(* Given a loop invariant and measure at the loop head such that measure 0 reaches the return (the exit path) and a
   positive measure drives one iteration to the back-edge pc (164) at a Running, fuelled state whose back-edge step
   lands at a smaller-measure invariant state, the routine reaches its return. The body's progress (the arena node
   freed, the sub-call at 163) is the supplied hypothesis; the back-edge itself is executed concretely via
   reset_backedge_edge, and the termination is reaches_wf_loop_st. *)
Theorem reset_loop_reaches_return:
  (p = prog_image canonical_prog mods msz grt iocap) ==>
  !Inv ret msr.
    (!s. Inv s /\ (msr:state->num) s = 0 ==> ?s'. reaches fo host p (s,w) (s',w) /\ ret s') /\
    (!s. Inv s /\ msr s <> 0 ==>
        ?sb. reaches fo host p (s,w) (sb,w) /\ sb.pc = 164 /\ sb.stat = Running /\ sb.fuel <> 0 /\
             Inv (sb with <| pc := 158; fuel := sb.fuel - 1 |>) /\
             msr (sb with <| pc := 158; fuel := sb.fuel - 1 |>) < msr s)
    ==> !s. Inv s ==> ?s'. reaches fo host p (s,w) (s',w) /\ ret s'
Proof
  strip_tac >> ntac 3 gen_tac >> strip_tac >>
  `!s. Inv s ==> (?s'. reaches fo host p (s,w) (s',w) /\ ret s') \/
                 (?s'. reaches fo host p (s,w) (s',w) /\ Inv s' /\ msr s' < msr s)` by
     (gen_tac >> strip_tac >> Cases_on `msr s = 0`
      >- (disj1_tac >> metis_tac[])
      >- (disj2_tac >>
          `?sb. reaches fo host p (s,w) (sb,w) /\ sb.pc = 164 /\ sb.stat = Running /\ sb.fuel <> 0 /\
                Inv (sb with <| pc := 158; fuel := sb.fuel - 1 |>) /\
                msr (sb with <| pc := 158; fuel := sb.fuel - 1 |>) < msr s` by metis_tac[] >>
          `reaches fo host p (sb,w) (sb with <| pc := 158; fuel := sb.fuel - 1 |>, w)`
             by metis_tac[reset_backedge_edge] >>
          qexists_tac `sb with <| pc := 158; fuel := sb.fuel - 1 |>` >> metis_tac[reaches_trans])) >>
  metis_tac[reaches_wf_loop_st]
QED

(* ---- No cheat and no oracle ---- *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("reaches_wf_loop", reaches_wf_loop), ("reaches_wf_loop_st", reaches_wf_loop_st),
           ("reset_rets", reset_rets), ("reset_backedges", reset_backedges),
           ("reset_backedge_target", reset_backedge_target), ("reset_backedge_edge", reset_backedge_edge),
           ("reset_loop_reaches_return", reset_loop_reaches_return)];
