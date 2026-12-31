(* The Vulkan memory model, the fragment FahrGPU uses, written for HOL4 (docs/design/graphics.md, gap G2).

   The EVAL litmus theorems here fix the behaviour of *this* transcription; its fidelity to the
   Vulkan memory model is cross-checked externally in hol/gpu/vmm-litmus/ against two independent
   references — the Khronos Vulkan-MemoryModel (Alloy) and Dat3M/Dartagnan's vulkan.cat (SMT) — each
   run in CI (the gpu-vmm-litmus workflow), which fails if any litmus verdict changes.

   This theory sits above gpuMachine, parallel to gpuSched. gpuSched gives FahrGPU's threads a
   sequentially-consistent interleaving semantics and proves schedule independence. Here the same
   memory actions (reads, writes, relaxed atomics, workgroup control barriers) are given a second,
   axiomatic *weak-memory* semantics: the Vulkan memory model as an acceptor of candidate
   executions, in the style of the Khronos Alloy model and its cat restatement. G2b then proves a
   rule-keeping dispatch is data-race-free under it, and G2c that its race-free executions have the
   outcome of a gpuSched interleaving, reusing schedule_independence.

   The fragment (gpuSpirv header, lines 5-33): storage-buffer (aloc G) and workgroup (aloc S)
   memory; non-atomic loads and stores; relaxed OpAtomic* (each an AUpdate, no returned old value);
   one barrier, OpControlBarrier with execution and memory scope Workgroup and semantics
   AcquireRelease | WorkgroupMemory, in dynamically-uniform control flow. Scopes used: Workgroup
   (the barrier) and Invocation (program order). The barrier carries WorkgroupMemory only, so it
   gives happens-before and visibility for S locations, never for G: that is why buffer words are
   kept to the stronger ownership rule (gpuSched rules_hold), and it is load-bearing here.

   Specification references are to the Vulkan specification "Memory Model" chapter and, where named,
   the Khronos Vulkan-MemoryModel Alloy predicate. Exact clause numbers are to be pinned in the G2a
   fidelity pass against the referenced spec version (the model is stated against the Vulkan memory
   model as specified, Vulkan 1.2+, for operations all present in our Vulkan 1.1 target). *)
Theory gpuVmm
Ancestors
  gpuMachine list rich_list arithmetic combin
Libs
  wordsLib

(* ---- Events and candidate executions ---- *)

(* The operation kinds of the fragment. An ERmw carries its atomic op (gpuMachine aop); an EBarrier
   is OpControlBarrier(Workgroup, Workgroup, AcquireRelease | WorkgroupMemory). *)
Datatype: ekind = ERead | EWrite | ERmw aop | EBarrier
End

(* The memory semantics we emit: relaxed atomics, and the acquire-release barrier. Non-atomic
   loads and stores carry Relaxed (no ordering of their own). *)
Datatype: sem = Relaxed | AcqRel
End

(* One memory operation of one invocation. thr is the invocation, wg its workgroup. eloc is the
   word it names (NONE for a barrier). erval is the value an ERead/ERmw observes; ewval the value an
   EWrite/ERmw stores. A barrier's values are unused. *)
Datatype:
  event = <| eid : num ; thr : num ; wg : num ;
             ek : ekind ; eloc : aloc option ; esem : sem ;
             erval : word32 ; ewval : word32 |>
End

(* A candidate execution: the events (program order within an invocation is their order in evs),
   the reads-from map (a read's eid to the writing eid, NONE = reads the initial value), the
   per-location modification order as a list of (writer,writer) eid pairs, and the initial memory. *)
Datatype:
  vexec = <| evs : event list ;
             rf : num -> num option ;
             mo : (num # num) list ;
             vinit : aloc -> word32 |>
End

(* ---- Small list and relation utilities (kept EVAL-able for the litmus tests) ---- *)

Definition glob_def:
  glob (G h i) = T /\ glob (S g i) = F
End

Definition is_write_k_def:
  is_write_k EWrite = T /\
  is_write_k (ERmw op) = T /\
  is_write_k _ = F
End

Definition is_read_k_def:
  is_read_k ERead = T /\
  is_read_k (ERmw op) = T /\
  is_read_k _ = F
End

(* Event lookup by id; NONE off-domain. Litmus executions give every event a distinct id. *)
Definition evlook_def:
  evlook [] i = NONE /\
  evlook (e::es) i = if e.eid = i then SOME e else evlook es i
End

(* The eids of all events, of the writes, of the reads. *)
Definition eids_def:
  eids x = MAP (\e. e.eid) x.evs
End
Definition writeids_def:
  writeids x = MAP (\e. e.eid) (FILTER (\e. is_write_k e.ek) x.evs)
End

(* Two events (by id) name the same actual location. The definition is the EVAL-able form; the
   existential wording below (sameloc_spec) is the reference reading, proved equal to it. *)
Definition sameloc_def:
  sameloc x a b <=>
    case (evlook x.evs a, evlook x.evs b) of
      (SOME ea, SOME eb) => (ea.eloc = eb.eloc /\ IS_SOME ea.eloc)
    | _ => F
End

(* Reference form: both events carry a location and it is the same one. *)
Theorem sameloc_spec:
  sameloc x a b <=>
    case (evlook x.evs a, evlook x.evs b) of
      (SOME ea, SOME eb) => (?l. ea.eloc = SOME l /\ eb.eloc = SOME l)
    | _ => F
Proof
  rw[sameloc_def] >>
  Cases_on `evlook x.evs a` >> Cases_on `evlook x.evs b` >> simp[optionTheory.IS_SOME_EXISTS] >>
  metis_tac[]
QED

(* Position of the event with id i in evs (used for program order). *)
Definition pos_def:
  pos [] i = 0 /\
  pos (e::es) i = if e.eid = i then 0 else SUC (pos es i)
End

(* All ordered pairs drawn from a list. *)
Definition allpairs2_def:
  allpairs2 l = FLAT (MAP (\a. MAP (\b. (a,b)) l) l)
End

(* Remove duplicate elements, keeping the closure lists bounded by the number of distinct pairs so
   the transitive closure stays cheap to evaluate. *)
Definition undup_def:
  undup [] = [] /\
  undup (x::xs) = if MEM x xs then undup xs else x :: undup xs
End

(* One round of relational composition on a pair list, added to it and de-duplicated; iterated to a
   transitive closure. Each round at least doubles the reach of a path, so the number of edges (an
   upper bound on the longest acyclic path) is ample rounds for the small litmus executions and for
   any finite execution. De-duplication keeps every round's list within the n^2 distinct pairs. *)
Definition compose1_def:
  compose1 r =
    FLAT (MAP (\p. MAP (\q. (FST p, SND q)) (FILTER (\q. FST q = SND p) r)) r)
End

Definition closeN_def:
  closeN 0 r = r /\
  closeN (SUC k) r = closeN k (undup (r ++ compose1 r))
End

Definition tcl_def:
  tcl r = closeN (LENGTH r) r
End

(* A pair list is acyclic when its transitive closure has no self-loop. *)
Definition acyclic_pairs_def:
  acyclic_pairs r <=> EVERY (\p. FST p <> SND p) (tcl r)
End

Definition rel_mem_def:
  rel_mem r a b <=> MEM (a,b) r
End

(* ---- The base relations of the Vulkan memory model fragment ---- *)

(* Program order: same invocation, strictly earlier in evs (Vulkan MM "program-order"; Alloy po). *)
Definition po_pairs_def:
  po_pairs x =
    FLAT (MAP (\a. MAP (\b. (a.eid, b.eid))
                   (FILTER (\b. b.thr = a.thr /\ pos x.evs a.eid < pos x.evs b.eid) x.evs))
              x.evs)
End

(* The phase of an event: how many barriers of its own invocation are strictly program-order before
   it. Because kernel_ok puts barriers only in dynamically-uniform control flow, every invocation of
   a workgroup executes the same number of barriers in the same order, so phases are comparable
   across the invocations of one workgroup: an event in phase p is separated from an event in a
   higher phase by at least one workgroup-wide barrier. *)
Definition phase_def:
  phase x e =
    LENGTH (FILTER (\b. b.thr = e.thr /\ b.ek = EBarrier /\ pos x.evs b.eid < pos x.evs e.eid) x.evs)
End

(* The order the barrier establishes: the control barrier is, per the Vulkan memory model,
   simultaneously a release and an acquire at Workgroup scope for the WorkgroupMemory storage class.
   Its effect, workgroup-wide, is that every access an invocation of the workgroup makes before the
   k-th barrier happens-before every access any invocation of the workgroup makes after the k-th
   barrier. So an event of one workgroup orders before any event of the same workgroup in a strictly
   later phase. This is a strict order (phases only increase), so it never makes happens-before
   cyclic. (Vulkan MM "synchronizes-with" through a workgroup control barrier.) *)
Definition bar_pairs_def:
  bar_pairs x =
    FLAT (MAP (\a. MAP (\b. (a.eid, b.eid))
                   (FILTER (\b. a.wg = b.wg /\ phase x a < phase x b) x.evs))
              x.evs)
End

(* Happens-before: the transitive closure of program order and the barrier order (Vulkan MM
   "happens-before"; Alloy hb). *)
Definition hb_pairs_def:
  hb_pairs x = tcl (po_pairs x ++ bar_pairs x)
End

Definition hb_def:
  hb x a b <=> rel_mem (hb_pairs x) a b
End

(* Happens-before carries visibility only for the storage class the barrier covers. For workgroup
   memory the barrier's synchronizes-with counts; for a buffer word it does not (the barrier carries
   WorkgroupMemory only), so only same-invocation program order orders two buffer accesses. This is
   the load-bearing restriction. *)
Definition vorder_def:
  vorder x a b <=>
    sameloc x a b /\
    (case evlook x.evs a of
       SOME ea => (case ea.eloc of
                     SOME l => (if glob l then rel_mem (po_pairs x) a b else hb x a b)
                   | NONE => F)
     | NONE => F)
End

(* ---- The consistency axioms (the fragment of the Alloy's `consistent`) ---- *)

(* Reads-from is well-formed: every read (plain or atomic) either reads from a write of the same
   location whose stored value it observes, or reads the initial value (rf = NONE), in which case it
   observes vinit of its location; writes read from nothing. (Alloy rf well-formedness.) *)
Definition wf_rf_def:
  wf_rf x <=>
    EVERY (\e.
      if is_read_k e.ek then
        (case x.rf e.eid of
           SOME w => (case evlook x.evs w of
                        SOME ew => is_write_k ew.ek /\ ew.eloc = e.eloc /\ ew.ewval = e.erval
                      | NONE => F)
         | NONE => (case e.eloc of SOME l => e.erval = x.vinit l | NONE => F))
      else T) x.evs
End

(* Modification order is a strict total order on the writes of each location (Alloy co / "scoped
   modification order"): only between same-location writes, irreflexive, with no 2-cycle,
   transitively closed, and total on each location's writes. *)
Definition mo_wf_def:
  mo_wf x <=>
    EVERY (\p. MEM (FST p) (writeids x) /\ MEM (SND p) (writeids x) /\
               sameloc x (FST p) (SND p) /\ FST p <> SND p) x.mo /\
    ~EXISTS (\p. MEM (SND p, FST p) x.mo) x.mo /\
    EVERY (\p. MEM p x.mo) (compose1 x.mo) /\
    EVERY (\p. FST p = SND p \/ ~sameloc x (FST p) (SND p) \/
               MEM (FST p, SND p) x.mo \/ MEM (SND p, FST p) x.mo)
          (allpairs2 (writeids x))
End

(* The reads-from and from-read edges as pair lists. fr(r,w): r reads a write (or the initial value)
   modification-order before w (Alloy fr). A read of the initial value is modification-order before
   every write to its location. *)
Definition rf_edges_def:
  rf_edges x =
    FLAT (MAP (\e. case x.rf e.eid of SOME w => [(w, e.eid)] | NONE => []) x.evs)
End

Definition fr_edges_def:
  fr_edges x =
    FLAT (MAP (\e.
            if is_read_k e.ek then
              (case x.rf e.eid of
                 SOME w => MAP (\w2. (e.eid, w2)) (FILTER (\w2. MEM (w, w2) x.mo) (writeids x))
               | NONE => MAP (\w2. (e.eid, w2)) (FILTER (\w2. sameloc x e.eid w2) (writeids x)))
            else []) x.evs)
End

(* The happens-before edges restricted to same-location pairs (with the storage-class restriction
   of vorder applied). *)
Definition hb_loc_edges_def:
  hb_loc_edges x = FILTER (\p. vorder x (FST p) (SND p)) (hb_pairs x)
End

(* Coherence: per location, happens-before, modification order, reads-from and from-read agree, i.e.
   their union is acyclic. This is the four coherence conditions co-ww, co-rw, co-wr, co-rr of the
   Alloy, stated as one acyclicity. (Vulkan MM coherence.) *)
Definition coherent_def:
  coherent x <=>
    acyclic_pairs (x.mo ++ rf_edges x ++ fr_edges x ++ hb_loc_edges x)
End

(* Read-modify-write atomicity: an atomic reads from its modification-order-immediate predecessor,
   with no write falling between the pair (Alloy atomicity). An ERmw is both a read and a write at
   one eid; rf gives its read side, and no write w lies mo-between rf(e) and e. *)
Definition rmw_atomic_def:
  rmw_atomic x <=>
    EVERY (\e.
      case e.ek of
        ERmw op =>
          (case x.rf e.eid of
             SOME w => MEM (w, e.eid) x.mo /\
                       ~EXISTS (\w2. MEM (w, w2) x.mo /\ MEM (w2, e.eid) x.mo) (writeids x)
           | NONE => ~EXISTS (\w2. MEM (w2, e.eid) x.mo) (writeids x))
      | _ => T) x.evs
End

(* A candidate execution is consistent when reads-from is well-formed, modification order is a
   per-location total order, happens-before is acyclic, coherence holds, and atomics are atomic.
   Relaxed reorderings are allowed; they are forbidden exactly where happens-before (through a
   barrier, for workgroup memory) orders the accesses. *)
Definition vmm_consistent_def:
  vmm_consistent x <=>
    wf_rf x /\ mo_wf x /\ acyclic_pairs (po_pairs x ++ bar_pairs x) /\
    coherent x /\ rmw_atomic x
End

(* ---- Data-race freedom ---- *)

(* Two events conflict: they name the same word, are not both reads, and are not two atomics of the
   same (associative-commutative) op. Two atomics of different ops conflict (an atomic min and an
   atomic max do); two of the same op do not. This is gpuSched's conflict, with the commuting test
   made the syntactic same-op table. (gpuSched conflict_def.) *)
Definition commuting_rmw_def:
  commuting_rmw k1 k2 <=>
    case (k1, k2) of
      (ERmw op1, ERmw op2) => op1 = op2
    | _ => F
End

(* Reference form: both kinds are read-modify-writes of one and the same op. *)
Theorem commuting_rmw_spec:
  commuting_rmw k1 k2 <=> ?op. k1 = ERmw op /\ k2 = ERmw op
Proof
  rw[commuting_rmw_def] >> Cases_on `k1` >> Cases_on `k2` >> simp[] >> metis_tac[]
QED

Definition conflict_ev_def:
  conflict_ev x a b <=>
    a <> b /\ sameloc x a b /\
    (case (evlook x.evs a, evlook x.evs b) of
       (SOME ea, SOME eb) =>
         (is_write_k ea.ek \/ is_write_k eb.ek) /\ ~commuting_rmw ea.ek eb.ek
     | _ => F)
End

(* A data race: two conflicting accesses, neither visibility-ordered before the other. On a data
   race the Vulkan memory model gives undefined results, so FahrGPU must emit only race-free
   dispatches; that is what gpuSched rules_hold buys (G2b). (Vulkan MM data-race definition.) *)
Definition data_race_def:
  data_race x <=>
    EXISTS (\p. conflict_ev x (FST p) (SND p) /\
                ~vorder x (FST p) (SND p) /\ ~vorder x (SND p) (FST p))
           (allpairs2 (eids x))
End

Definition drf_def:
  drf x <=> ~data_race x
End

(* ---- Litmus tests: the behaviour of this transcription ---- *)

(* These EVAL theorems fix what the model accepts and forbids on the canonical litmus executions of
   the fragment. They are internal facts about this transcription; the external cross-check against
   the Khronos Alloy model and Dat3M's vulkan.cat (same tests, verdict by verdict) lives in
   hol/gpu/vmm-litmus/ and runs in CI. All executions use workgroup memory S 0 0 / S 0 1 unless
   named a buffer, initial memory zero, and two invocations 0 and 1 in workgroup 0. *)

(* Message passing across relaxed accesses, no barrier: invocation 0 writes the data word S 0 0 = 1;
   invocation 1 reads it. Reading the stale initial 0 is allowed (there is no happens-before), and
   the execution is a data race. *)
Definition mp_relaxed_stale_def:
  mp_relaxed_stale =
    <| evs := [ <| eid:=0; thr:=0; wg:=0; ek:=EWrite; eloc:=SOME (S 0 0); esem:=Relaxed;
                   erval:=0w; ewval:=1w |> ;
                <| eid:=1; thr:=1; wg:=0; ek:=ERead;  eloc:=SOME (S 0 0); esem:=Relaxed;
                   erval:=0w; ewval:=0w |> ] ;
       rf := (\i. NONE) ;
       mo := [] ;
       vinit := (K 0w) |>
End

Theorem mp_relaxed_stale_allowed:
  vmm_consistent mp_relaxed_stale
Proof
  EVAL_TAC
QED

Theorem mp_relaxed_is_race:
  data_race mp_relaxed_stale
Proof
  EVAL_TAC
QED

(* Message passing across a barrier: invocation 0 writes S 0 0 = 1 then a barrier; invocation 1 a
   barrier then reads S 0 0. The barrier's synchronizes-with orders the write before the read, so
   reading the stale initial 0 is forbidden, and the execution is race-free. *)
Definition mp_barrier_stale_def:
  mp_barrier_stale =
    <| evs := [ <| eid:=0; thr:=0; wg:=0; ek:=EWrite;   eloc:=SOME (S 0 0); esem:=Relaxed;
                   erval:=0w; ewval:=1w |> ;
                <| eid:=1; thr:=0; wg:=0; ek:=EBarrier; eloc:=NONE;         esem:=AcqRel;
                   erval:=0w; ewval:=0w |> ;
                <| eid:=2; thr:=1; wg:=0; ek:=EBarrier; eloc:=NONE;         esem:=AcqRel;
                   erval:=0w; ewval:=0w |> ;
                <| eid:=3; thr:=1; wg:=0; ek:=ERead;    eloc:=SOME (S 0 0); esem:=Relaxed;
                   erval:=0w; ewval:=0w |> ] ;
       rf := (\i. NONE) ;
       mo := [] ;
       vinit := (K 0w) |>
End

Theorem mp_barrier_stale_forbidden:
  ~vmm_consistent mp_barrier_stale
Proof
  EVAL_TAC
QED

(* The same across a barrier, now reading the written value 1 (rf from the write): consistent. *)
Definition mp_barrier_fresh_def:
  mp_barrier_fresh =
    <| evs := [ <| eid:=0; thr:=0; wg:=0; ek:=EWrite;   eloc:=SOME (S 0 0); esem:=Relaxed;
                   erval:=0w; ewval:=1w |> ;
                <| eid:=1; thr:=0; wg:=0; ek:=EBarrier; eloc:=NONE;         esem:=AcqRel;
                   erval:=0w; ewval:=0w |> ;
                <| eid:=2; thr:=1; wg:=0; ek:=EBarrier; eloc:=NONE;         esem:=AcqRel;
                   erval:=0w; ewval:=0w |> ;
                <| eid:=3; thr:=1; wg:=0; ek:=ERead;    eloc:=SOME (S 0 0); esem:=Relaxed;
                   erval:=1w; ewval:=0w |> ] ;
       rf := (\i. if i = 3 then SOME 0 else NONE) ;
       mo := [] ;
       vinit := (K 0w) |>
End

Theorem mp_barrier_fresh_allowed:
  vmm_consistent mp_barrier_fresh
Proof
  EVAL_TAC
QED

Theorem mp_barrier_race_free:
  drf mp_barrier_stale /\ drf mp_barrier_fresh
Proof
  EVAL_TAC
QED

(* Store buffering, relaxed: each invocation writes its own word then reads the other's; both
   reading the initial 0 is allowed (there is no sequentially-consistent fence). *)
Definition sb_relaxed_def:
  sb_relaxed =
    <| evs := [ <| eid:=0; thr:=0; wg:=0; ek:=EWrite; eloc:=SOME (S 0 0); esem:=Relaxed;
                   erval:=0w; ewval:=1w |> ;
                <| eid:=1; thr:=0; wg:=0; ek:=ERead;  eloc:=SOME (S 0 1); esem:=Relaxed;
                   erval:=0w; ewval:=0w |> ;
                <| eid:=2; thr:=1; wg:=0; ek:=EWrite; eloc:=SOME (S 0 1); esem:=Relaxed;
                   erval:=0w; ewval:=1w |> ;
                <| eid:=3; thr:=1; wg:=0; ek:=ERead;  eloc:=SOME (S 0 0); esem:=Relaxed;
                   erval:=0w; ewval:=0w |> ] ;
       rf := (\i. NONE) ;
       mo := [] ;
       vinit := (K 0w) |>
End

Theorem sb_relaxed_allowed:
  vmm_consistent sb_relaxed
Proof
  EVAL_TAC
QED

(* Coherence, read-read on one word: invocation 0 writes 1 then 2 to S 0 0 (modification order
   0 before 2); invocation 1 reads it twice. Reading 2 then 1 is forbidden by coherence. *)
Definition corr_bad_def:
  corr_bad =
    <| evs := [ <| eid:=0; thr:=0; wg:=0; ek:=EWrite; eloc:=SOME (S 0 0); esem:=Relaxed;
                   erval:=0w; ewval:=1w |> ;
                <| eid:=1; thr:=0; wg:=0; ek:=EWrite; eloc:=SOME (S 0 0); esem:=Relaxed;
                   erval:=0w; ewval:=2w |> ;
                <| eid:=2; thr:=1; wg:=0; ek:=ERead;  eloc:=SOME (S 0 0); esem:=Relaxed;
                   erval:=2w; ewval:=0w |> ;
                <| eid:=3; thr:=1; wg:=0; ek:=ERead;  eloc:=SOME (S 0 0); esem:=Relaxed;
                   erval:=1w; ewval:=0w |> ] ;
       rf := (\i. if i = 2 then SOME 1 else if i = 3 then SOME 0 else NONE) ;
       mo := [(0,1)] ;
       vinit := (K 0w) |>
End

Theorem corr_bad_forbidden:
  ~vmm_consistent corr_bad
Proof
  EVAL_TAC
QED
