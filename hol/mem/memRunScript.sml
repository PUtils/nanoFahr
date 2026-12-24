(* The block-run Hoare schema over nanoFahr bytecode, for HOL4.

   Companion to docs/design/memory-refinement.md ("the bytecode implements the GC machine"). This is the reusable
   tooling layer beneath the routine proofs, which reason about "run canonical_prog from a routine's entry PC until it
   returns" and chain those segments together, so they need (a) a way to COMPOSE runs, and (b) a way to FRAME a run's
   memory effect to one region (a routine touches only its own node). nanoFahr's `run` is indexed by a step count and
   halting is sticky, so the only primitive is step-count addition (`run_add`); everything block-level is built here.

   This theory is machine-generic -- it says nothing about the GC, canonical_prog or the abstract machine yet; it is the
   spine every routine proof chains through:

   - reaches: state (s,w) runs to (s',w') in some number of steps. reaches_refl / reaches_trans make it a preorder, so
     segment [entry, mid) followed by [mid, return) composes into [entry, return).
   - htriple: a block Hoare triple P {..} Q -- from any state satisfying P the machine reaches one satisfying Q.
     htriple_seq is sequential composition (the heart of the schema); htriple_conseq is the rule of consequence.
   - step_frame / run_frame: if every step of a run changes memory only inside a region R, the whole run leaves memory
     outside R untouched. This localises a routine's writes to its node, the way write_heap_frame localises the bridge's.

   Everything is tag-clean: the build fails if any listed theorem rests on cheat, an oracle or an axiom. *)
Theory memRun
Ancestors
  machine memEmit arithmetic list rich_list pair
Libs
  pairLib

(* ---- run composition: the one primitive over the step-counted run ---- *)

(* Running n + m steps is running n, then m from where that left off. The only way to glue two runs end to end. *)
Theorem run_add:
  !n m fo host p s w.
    run fo host (n + m) p s w = (let (s', w') = run fo host n p s w in run fo host m p s' w')
Proof
  Induct >> rw[run_def, arithmeticTheory.ADD_CLAUSES] >> pairarg_tac >> gvs[]
QED

(* ---- reaches: block-level reachability, a preorder on (state, world) pairs ---- *)

(* (s,w) reaches (s',w') if some number of steps takes one to the other. The world is threaded so segments compose. *)
Definition reaches_def:
  reaches fo host p sw sw' <=> ?n. run fo host n p (FST sw) (SND sw) = sw'
End

Theorem reaches_refl:
  reaches fo host p sw sw
Proof
  PairCases_on `sw` >> rw[reaches_def] >> qexists_tac `0` >> rw[run_def]
QED

Theorem reaches_trans:
  reaches fo host p a b /\ reaches fo host p b c ==> reaches fo host p a c
Proof
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `c` >> rw[reaches_def] >>
  qexists_tac `n + n'` >> rw[run_add] >> pairarg_tac >> gvs[]
QED

(* ---- the block Hoare triple, and its structural rules ---- *)

(* htriple P Q: from every (s,w) satisfying P, the machine reaches some (s',w') satisfying Q. A routine's correctness is
   an htriple whose P pins pc = entry and the pre-state representation, and whose Q pins pc = return and the post-state. *)
Definition htriple_def:
  htriple fo host p P Q <=> !sw. P sw ==> ?sw'. reaches fo host p sw sw' /\ Q sw'
End

(* SEQUENTIAL COMPOSITION -- the heart of the schema: a routine is its basic blocks chained through their boundary pcs. *)
Theorem htriple_seq:
  htriple fo host p P Q /\ htriple fo host p Q Q2 ==> htriple fo host p P Q2
Proof
  rw[htriple_def] >> res_tac >> metis_tac[reaches_trans]
QED

(* RULE OF CONSEQUENCE -- strengthen the pre, weaken the post. *)
Theorem htriple_conseq:
  (!sw. P sw ==> P' sw) /\ htriple fo host p P' Q' /\ (!sw. Q' sw ==> Q sw) ==>
  htriple fo host p P Q
Proof
  rw[htriple_def] >> metis_tac[]
QED

(* ---- the memory frame: a region-confined run touches memory only inside that region ---- *)

(* One step changes memory only inside R. *)
Definition step_frame_def:
  step_frame R fo host p s w <=> !x. x NOTIN R ==> (FST (step fo host p s w)).mem x = s.mem x
End

(* If every step along an n-step run is confined to R, the whole run leaves memory outside R unchanged. The run-level
   frame the routine proofs use to show a routine writes only its node (R = [node_base, node_base + node_size)). *)
Theorem run_frame:
  !n fo host p s w.
    (!k. k < n ==>
         step_frame R fo host p (FST (run fo host k p s w)) (SND (run fo host k p s w))) ==>
    !x. x NOTIN R ==> (FST (run fo host n p s w)).mem x = s.mem x
Proof
  Induct >- rw[run_def] >>
  rpt strip_tac >> simp[Once run_def] >>
  Cases_on `step fo host p s w` >> gvs[] >>
  rename1 `step fo host p s w = (s1, w1)` >>
  `step_frame R fo host p s w` by
     (`step_frame R fo host p (FST (run fo host 0 p s w)) (SND (run fo host 0 p s w))`
         by (first_x_assum irule >> simp[]) >>
      fs[run_def]) >>
  `s1.mem x = s.mem x` by (fs[step_frame_def] >> metis_tac[pairTheory.FST]) >>
  `!k. k < n ==>
       step_frame R fo host p (FST (run fo host k p s1 w1)) (SND (run fo host k p s1 w1))` by
     (rpt strip_tac >>
      `run fo host (SUC k) p s w = run fo host k p s1 w1` by simp[Once run_def] >>
      first_x_assum (qspec_then `SUC k` mp_tac) >> simp[]) >>
  `(FST (run fo host n p s1 w1)).mem x = s1.mem x` by
     (first_x_assum (qspecl_then [`fo`, `host`, `p`, `s1`, `w1`] mp_tac) >> simp[]) >>
  metis_tac[]
QED

(* ---- anchor to the pinned program: the GC routine entries are real, addressable code positions ---- *)

(* Every routine entry PC lies inside canonical_prog, so a routine proof may start a run there and, by
   fetch_canonical_prog (memEmit), the instruction fetched at the entry is the committed one. This is the seam at which
   the routine proofs attach: run (prog_image canonical_prog ...) from <routine>_entry. *)
Theorem gc_entries_in_code:
  alloc_entry < LENGTH canonical_prog /\ free_entry < LENGTH canonical_prog /\
  dead_entry < LENGTH canonical_prog /\ reset_entry < LENGTH canonical_prog /\
  defrag_entry < LENGTH canonical_prog
Proof
  rw[alloc_entry_def, free_entry_def, dead_entry_def, reset_entry_def, defrag_entry_def, canonical_prog_len]
QED

(* ---- No cheat and no oracle ---- *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("run_add", run_add), ("reaches_refl", reaches_refl), ("reaches_trans", reaches_trans),
           ("htriple_seq", htriple_seq), ("htriple_conseq", htriple_conseq), ("run_frame", run_frame),
           ("gc_entries_in_code", gc_entries_in_code)];
