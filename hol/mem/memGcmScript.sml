(* The GC abstract machine and the ngc arena's defrag, for HOL4.

   Companion to docs/design/memory-refinement.md ("a GC abstract machine refines the model"). This is the refinement
   layer that sits between the emitted bytecode (memEmitScript) and the proved model (memCompactScript, memArenaScript):

   gcm is a GC abstract machine over BOTH managed regions: its state carries the gc heap (roots + cells + node limit) and
   the ngc arena, and a step is a LABELLED transition on that one state. This layer populates the two labels that carry
   real proof -- Collect and Defrag; the simpler routines (alloc / free / reset / is-alive) are added as further labels in
   a later layer, without reshaping the state or the step relation, so the bytecode-binding layer can tie every routine to
   the machine the same way.

   PART A -- the state, the label type (Collect | Defrag, extended later), the invariant gcm_wf (gc heap well-formed with
   its roots landing on objects, AND the arena well-formed), and the one new gc fact collect_roots_ok (the rewritten roots
   still land on objects), which the machine needs to collect again.

   PART B -- arena_defrag, the ngc arena's compaction, added to the model (a genuine model sub-gap in the model today).
   It packs the live blocks to the bottom of the node in address order, so the free space coalesces into one trailing
   block. arena_defrag_wf (the packed arena is well-formed), arena_defrag_content (sizes and block count are preserved and
   each live block forwards to a live block of equal size), and arena_defrag_frag_zero (the arena's fragmentation is zero)
   are the ngc analogs of collect_heap_ok / collect_sound / defrag_frag_zero.

   PART C -- the labelled step gcm_step, and the two transitions as forward simulations. gcm_refines_collect: the Collect
   step preserves gcm_wf, every reachable object survives with its pointers forwarded (liveness, collect_related), and
   every survivor is a relocated reachable original (soundness, collect_sound) -- all riding on the collect_* theorems.
   gcm_refines_defrag: the Defrag step preserves gcm_wf and gives the content / frag-zero / allocatability guarantees of
   Part B as facts about the machine's own arena. The byte-level ngc relocation of the w2/w3 arena links is a later layer
   (an explicit P3 deliverable in docs/design/memory-refinement.md), not here.

   Everything is tag-clean: the build fails if any listed theorem rests on cheat, an oracle or an axiom. *)
Theory memGcm
Ancestors
  list rich_list arithmetic pred_set finite_map combin memHeap memCompact memArena
Libs
  listLib pred_setLib

(* ====================================================================== *)
(* ====  PART A -- the GC abstract machine: state, labels, invariant  ==== *)
(* ====================================================================== *)

(* The machine state carries BOTH managed regions -- the gc heap (roots + cells) and the ngc arena -- so every runtime
   routine is a labelled transition on one state. P2 populates the Collect (gc) and Defrag (ngc) transitions below; the
   simpler routines (alloc / free / reset / is-alive) are added as further labels in a later layer, without reshaping the
   state or the step relation, so the bytecode-binding layer can tie every routine to the machine uniformly. *)
Datatype: gcm_state = <| gc_roots : 'w field list ; gc_heap : 'w cell list ; gc_limit : num ; gc_arena : arena |>
End

Datatype: gcm_label = Collect | Defrag
End

(* The machine invariant: the gc heap fills its node and is pointer-closed with its roots landing on objects, and the ngc
   arena is well-formed. *)
Definition gcm_wf_def:
  gcm_wf s <=> heap_ok s.gc_heap s.gc_limit /\ roots_ok s.gc_roots s.gc_heap /\ arena_wf s.gc_arena
End

(* ---- the one new gc fact: the rewritten roots still land on objects ---- *)

(* A root points at a reachable object; collect_related rewrites that object into heap' at its forwarded address, and the
   root is rewritten to that same forwarded address, so it still lands on an object. Needed so the machine can collect
   again after a Collect step. *)
Theorem collect_roots_ok:
  roots_ok roots heap /\ heap_ok heap limit /\ collect roots heap = (roots', heap', f) ==>
  roots_ok roots' heap'
Proof
  rpt strip_tac >>
  drule_all collect_related >> strip_tac >>
  rw[roots_ok_def] >>
  `MEM (Ptr a) (MAP (relocate_field f) roots)` by fs[] >>
  drule MEM_Ptr_MAP_relocate_field >> strip_tac >>
  `reachable roots heap a2` by metis_tac[reachable_roots] >>
  `is_obj (heap_lookup a2 heap)` by metis_tac[reachable_is_obj] >>
  fs[is_obj_def] >>
  `heap_lookup (f a2) heap' = SOME (Obj (MAP (relocate_field f) fs) hdr)` by metis_tac[] >>
  simp[is_obj_def] >> metis_tac[]
QED

(* ====================================================================== *)
(* ====  PART B -- the ngc arena's defrag                             ==== *)
(* ====================================================================== *)

(* ---- the occupied-word set, and that disjoint in-bounds blocks total at most the capacity ---- *)

(* The half-open range [a,a+n) is the image of count n under (+a); it has exactly n elements. *)
Theorem arange_count:
  arange a n = IMAGE (\i. a + i) (count n)
Proof
  rw[arange_def, EXTENSION, count_def] >> eq_tac >> rw[] >- (qexists_tac `x - a` >> simp[]) >> simp[]
QED

Theorem FINITE_arange[simp]:
  FINITE (arange a n)
Proof
  rw[arange_count]
QED

Theorem CARD_arange[simp]:
  CARD (arange a n) = n
Proof
  rw[arange_count] >> `INJ (\i. a + i) (count n) UNIV` by (rw[INJ_DEF]) >>
  simp[CARD_IMAGE, CARD_INJ_IMAGE]
QED

(* The words a map of disjoint in-bounds blocks occupies. *)
Definition arena_occ_def:
  arena_occ ar = BIGUNION (IMAGE (\a. arange a (ar.blocks ' a)) (FDOM ar.blocks))
End

(* The total live words: the sum of the block sizes. *)
Definition arena_live_def:
  arena_live ar = SIGMA (\a. ar.blocks ' a) (FDOM ar.blocks)
End

(* For a disjoint finite family of finite sets, the size of the union is the sum of the sizes. *)
Theorem card_bigunion_sigma:
  !s. FINITE s ==>
      (!a. a IN s ==> FINITE (g a)) /\
      (!a b. a IN s /\ b IN s /\ a <> b ==> DISJOINT (g a) (g b)) ==>
      CARD (BIGUNION (IMAGE g s)) = SIGMA (\a. CARD (g a)) s
Proof
  Induct_on `FINITE` >> rw[SUM_IMAGE_THM] >>
  `DISJOINT (g e) (BIGUNION (IMAGE g s))` by
    (rw[DISJOINT_BIGUNION] >> first_x_assum irule >> simp[] >> metis_tac[]) >>
  `FINITE (g e) /\ FINITE (BIGUNION (IMAGE g s))` by
    (conj_tac >- metis_tac[] >> irule FINITE_BIGUNION >> rw[] >> metis_tac[]) >>
  simp[CARD_UNION_DISJOINT, DELETE_NON_ELEMENT_RWT]
QED

(* The live blocks are disjoint sub-ranges of [0, acap), so their sizes total at most the capacity. This is what makes
   room for the packed layout -- the defragged blocks fit below the capacity. *)
Theorem arena_live_le_acap:
  arena_wf ar ==> arena_live ar <= ar.acap
Proof
  rw[arena_live_def] >>
  qabbrev_tac `g = \a. arange a (ar.blocks ' a)` >>
  `(\a. ar.blocks ' a) = (\a. CARD (g a))` by (rw[FUN_EQ_THM, Abbr`g`]) >>
  pop_assum SUBST1_TAC >>
  `SIGMA (\a. CARD (g a)) (FDOM ar.blocks) = CARD (BIGUNION (IMAGE g (FDOM ar.blocks)))`
     by (irule (GSYM card_bigunion_sigma) >> rw[Abbr`g`] >> fs[arena_wf_def] >> metis_tac[]) >>
  pop_assum SUBST1_TAC >>
  `BIGUNION (IMAGE g (FDOM ar.blocks)) SUBSET count ar.acap`
     by (rw[SUBSET_DEF, Abbr`g`, arange_def, count_def] >> fs[arena_wf_def] >> res_tac >> decide_tac) >>
  `CARD (BIGUNION (IMAGE g (FDOM ar.blocks))) <= CARD (count ar.acap)`
     by (irule CARD_SUBSET >> simp[FINITE_COUNT]) >>
  fs[CARD_COUNT]
QED

(* ---- the packed layout: new_base slides each block down past the free space before it ---- *)

(* The live blocks strictly below a. *)
Definition before_def:
  before ar a = { b | b IN FDOM ar.blocks /\ b < a }
End

(* Where block a slides to: just past every live block at a lower address -- the running sum of their sizes. This is
   the ngc analog of the gc collector's forwarding map fwd; it is also the handle-forwarding map arena_defrag returns. *)
Definition new_base_def:
  new_base ar a = SIGMA (\b. ar.blocks ' b) (before ar a)
End

(* defrag: slide every live block down to new_base, so the free space coalesces into one block at the top. The block
   map is re-keyed by new base (its size unchanged); new_base ar is the handle-forwarding map. *)
Definition arena_defrag_def:
  arena_defrag ar =
    ar with blocks :=
      FUN_FMAP (\nb. ar.blocks ' (@a. a IN FDOM ar.blocks /\ new_base ar a = nb))
               (IMAGE (new_base ar) (FDOM ar.blocks))
End

Theorem FINITE_before[simp]:
  FINITE (before ar a)
Proof
  `before ar a SUBSET FDOM ar.blocks` by rw[before_def, SUBSET_DEF] >>
  metis_tac[SUBSET_FINITE, FDOM_FINITE]
QED

(* The block at a and everything below it total exactly new_base a + its own size. *)
Theorem new_base_plus:
  new_base ar a + ar.blocks ' a = SIGMA (\b. ar.blocks ' b) (a INSERT before ar a)
Proof
  `a NOTIN before ar a` by rw[before_def] >>
  rw[new_base_def, SUM_IMAGE_THM, DELETE_NON_ELEMENT_RWT]
QED

(* A block slides to within the live total: its new extent fits below arena_live. *)
Theorem new_base_size_le_live:
  a IN FDOM ar.blocks ==> new_base ar a + ar.blocks ' a <= arena_live ar
Proof
  rw[new_base_plus, arena_live_def] >> irule SUM_IMAGE_SUBSET_LE >>
  rw[SUBSET_DEF, before_def]
QED

(* Lower-addressed blocks slide strictly below: the sliding keeps the address order. *)
Theorem new_base_mono:
  a1 IN FDOM ar.blocks /\ a1 < a2 ==> new_base ar a1 + ar.blocks ' a1 <= new_base ar a2
Proof
  rw[new_base_plus, new_base_def] >> irule SUM_IMAGE_SUBSET_LE >>
  rw[SUBSET_DEF, before_def]
QED

(* So new_base is injective on live addresses: positive sizes make the slide strict. *)
Theorem new_base_inj:
  arena_wf ar /\ a1 IN FDOM ar.blocks /\ a2 IN FDOM ar.blocks /\ new_base ar a1 = new_base ar a2 ==> a1 = a2
Proof
  rw[] >> `0 < ar.blocks ' a1 /\ 0 < ar.blocks ' a2` by fs[arena_wf_def] >>
  CCONTR_TAC >> `a1 < a2 \/ a2 < a1` by decide_tac
  >- (`new_base ar a1 + ar.blocks ' a1 <= new_base ar a2` by metis_tac[new_base_mono] >> fs[])
  >- (`new_base ar a2 + ar.blocks ' a2 <= new_base ar a1` by metis_tac[new_base_mono] >> fs[])
QED

Theorem FINITE_new_dom[simp]:
  FINITE (IMAGE (new_base ar) (FDOM ar.blocks))
Proof
  simp[IMAGE_FINITE, FDOM_FINITE]
QED

Theorem defrag_FDOM:
  FDOM (arena_defrag ar).blocks = IMAGE (new_base ar) (FDOM ar.blocks)
Proof
  rw[arena_defrag_def, FDOM_FMAP]
QED

Theorem defrag_apply:
  arena_wf ar /\ a IN FDOM ar.blocks ==>
  (arena_defrag ar).blocks ' (new_base ar a) = ar.blocks ' a
Proof
  rw[arena_defrag_def] >>
  `new_base ar a IN IMAGE (new_base ar) (FDOM ar.blocks)` by (simp[IN_IMAGE] >> metis_tac[]) >>
  simp[FUN_FMAP_DEF] >>
  `(@a'. a' IN FDOM ar.blocks /\ new_base ar a' = new_base ar a) = a`
     by (SELECT_ELIM_TAC >> rw[] >- metis_tac[] >> metis_tac[new_base_inj]) >>
  simp[]
QED

(* Two ranges are disjoint when the first ends at or before the second begins. *)
Theorem arange_disjoint[local]:
  b1 + s1 <= b2 ==> DISJOINT (arange b1 s1) (arange b2 s2)
Proof
  rw[DISJOINT_ALT, arange_def] >> decide_tac
QED

(* The slid blocks are pairwise disjoint: a lower block ends at or before a higher block begins. *)
Theorem defrag_disjoint:
  arena_wf ar /\ a1 IN FDOM ar.blocks /\ a2 IN FDOM ar.blocks /\ new_base ar a1 <> new_base ar a2 ==>
  DISJOINT (arange (new_base ar a1) (ar.blocks ' a1)) (arange (new_base ar a2) (ar.blocks ' a2))
Proof
  rw[] >> `a1 <> a2` by metis_tac[] >> `a1 < a2 \/ a2 < a1` by decide_tac
  >- (`new_base ar a1 + ar.blocks ' a1 <= new_base ar a2` by metis_tac[new_base_mono] >>
      metis_tac[arange_disjoint])
  >- (`new_base ar a2 + ar.blocks ' a2 <= new_base ar a1` by metis_tac[new_base_mono] >>
      metis_tac[arange_disjoint, DISJOINT_SYM])
QED

(* ---- the three headline theorems ---- *)

(* CONTENT. Every live block survives: it is present at its forwarded base, with its size unchanged. With injectivity of
   the slide, no two blocks collide, so the block count is preserved too -- no live data is dropped, merged or resized. *)
Theorem arena_defrag_content:
  arena_wf ar ==>
  (!a. a IN FDOM ar.blocks ==>
       new_base ar a IN FDOM (arena_defrag ar).blocks /\
       (arena_defrag ar).blocks ' (new_base ar a) = ar.blocks ' a) /\
  CARD (FDOM (arena_defrag ar).blocks) = CARD (FDOM ar.blocks)
Proof
  strip_tac >> conj_tac
  >- (gen_tac >> strip_tac >> conj_tac
      >- (rw[defrag_FDOM, IN_IMAGE] >> metis_tac[])
      >- (irule defrag_apply >> simp[])) >>
  `INJ (new_base ar) (FDOM ar.blocks) UNIV` by (rw[INJ_DEF] >> metis_tac[new_base_inj]) >>
  rw[defrag_FDOM] >> metis_tac[INJ_CARD_IMAGE, FDOM_FINITE]
QED

(* WELL-FORMEDNESS. The defragged arena is well-formed: every slid block is non-empty and fits below the capacity
   (its new extent is at most the live total, which is at most the capacity), and the blocks are pairwise disjoint. *)
Theorem arena_defrag_wf:
  arena_wf ar ==> arena_wf (arena_defrag ar)
Proof
  strip_tac >> `(arena_defrag ar).acap = ar.acap` by simp[arena_defrag_def] >>
  simp[arena_wf_def, defrag_FDOM, PULL_EXISTS] >> conj_tac
  >- (rpt strip_tac >> `(arena_defrag ar).blocks ' (new_base ar x) = ar.blocks ' x` by metis_tac[defrag_apply] >>
      simp[]
      >- fs[arena_wf_def]
      >- (`new_base ar x + ar.blocks ' x <= arena_live ar` by metis_tac[new_base_size_le_live] >>
          `arena_live ar <= ar.acap` by metis_tac[arena_live_le_acap] >> decide_tac))
  >- (rpt strip_tac >>
      `(arena_defrag ar).blocks ' (new_base ar x) = ar.blocks ' x /\
       (arena_defrag ar).blocks ' (new_base ar x') = ar.blocks ' x'` by metis_tac[defrag_apply] >>
      simp[] >> irule defrag_disjoint >> metis_tac[])
QED

(* FRAGMENTATION ZERO. After defrag the occupied words are exactly [0, arena_live ar): the blocks slide together with no
   gaps between them, so the free space is the single block [arena_live ar, acap). This is the ngc analog of the gc
   collector's defrag_frag_zero. *)
Theorem arena_defrag_frag_zero:
  arena_wf ar ==> arena_occ (arena_defrag ar) = arange 0 (arena_live ar)
Proof
  strip_tac >>
  `!a b. a IN FDOM (arena_defrag ar).blocks /\ b IN FDOM (arena_defrag ar).blocks /\ a <> b ==>
         DISJOINT (arange a ((arena_defrag ar).blocks ' a)) (arange b ((arena_defrag ar).blocks ' b))` by
     (fs[defrag_FDOM] >> rw[] >> fs[defrag_apply] >> irule defrag_disjoint >> metis_tac[]) >>
  (* the slid region sits inside [0, arena_live ar) -- each block's new extent is at most the live total *)
  `arena_occ (arena_defrag ar) SUBSET arange 0 (arena_live ar)` by
     (rw[arena_occ_def, SUBSET_DEF] >> fs[defrag_FDOM, PULL_EXISTS, IN_IMAGE] >>
      `(arena_defrag ar).blocks ' (new_base ar x') = ar.blocks ' x'` by metis_tac[defrag_apply] >>
      `new_base ar x' + ar.blocks ' x' <= arena_live ar` by metis_tac[new_base_size_le_live] >>
      gvs[arange_def] >> decide_tac) >>
  `FINITE (arena_occ (arena_defrag ar))`
     by (simp[arena_occ_def, PULL_EXISTS] >> irule FINITE_BIGUNION >> simp[PULL_EXISTS, IMAGE_FINITE, FDOM_FINITE]) >>
  (* and it has size arena_live ar, by disjoint-union cardinality + injectivity of the slide; same size + subset ==> equal.
     (g names the per-block range so card_bigunion_sigma matches first-order; it is introduced only now so it does not
     fold arange away in the goals above.) *)
  qabbrev_tac `g = \a. arange a ((arena_defrag ar).blocks ' a)` >>
  `CARD (arena_occ (arena_defrag ar)) = arena_live ar` by
    (`arena_occ (arena_defrag ar) = BIGUNION (IMAGE g (FDOM (arena_defrag ar).blocks))` by rw[arena_occ_def, Abbr`g`] >>
     `CARD (arena_occ (arena_defrag ar)) = SIGMA (\a. CARD (g a)) (FDOM (arena_defrag ar).blocks)`
        by (pop_assum SUBST1_TAC >> irule card_bigunion_sigma >> rw[FDOM_FINITE] >> fs[Abbr`g`] >> metis_tac[]) >>
     `SIGMA (\a. CARD (g a)) (FDOM (arena_defrag ar).blocks) =
        SIGMA (\a. (arena_defrag ar).blocks ' a) (FDOM (arena_defrag ar).blocks)`
        by (irule SUM_IMAGE_CONG >> rw[Abbr`g`]) >>
     `INJ (new_base ar) (FDOM ar.blocks) UNIV` by (rw[INJ_DEF] >> metis_tac[new_base_inj]) >>
     `SIGMA (\a. (arena_defrag ar).blocks ' a) (FDOM (arena_defrag ar).blocks) = arena_live ar`
        by (simp[defrag_FDOM] >>
            `SIGMA (\a. (arena_defrag ar).blocks ' a) (IMAGE (new_base ar) (FDOM ar.blocks)) =
               SIGMA ((\a. (arena_defrag ar).blocks ' a) o new_base ar) (FDOM ar.blocks)`
               by metis_tac[SUM_IMAGE_INJ_o, FDOM_FINITE] >>
            `SIGMA ((\a. (arena_defrag ar).blocks ' a) o new_base ar) (FDOM ar.blocks) =
               SIGMA (\a. ar.blocks ' a) (FDOM ar.blocks)`
               by (irule SUM_IMAGE_CONG >> rw[defrag_apply]) >>
            fs[] >> simp[arena_live_def]) >>
     metis_tac[]) >>
  `CARD (arena_occ (arena_defrag ar)) = CARD (arange 0 (arena_live ar))` by simp[CARD_arange] >>
  metis_tac[SUBSET_EQ_CARD, FINITE_arange]
QED

(* occupied is just membership in the occupied-word set. *)
Theorem occupied_arena_occ:
  occupied ar x <=> x IN arena_occ ar
Proof
  rw[occupied_def, arena_occ_def, IN_BIGUNION_IMAGE, arange_def] >> metis_tac[]
QED

(* DEFRAG UNBLOCKS A FITTING ALLOC. After defrag, any request that fits in the free space fits as a single gap at the top
   of the live region: fragmentation never blocks an allocation the node has room for. The ngc analog of
   defrag_then_alloc, and the reason compaction restores allocatability. *)
Theorem arena_defrag_gap:
  arena_wf ar /\ n <= ar.acap - arena_live ar ==> gap_ok (arena_defrag ar) (arena_live ar) n
Proof
  rw[gap_ok_def]
  >- (`(arena_defrag ar).acap = ar.acap` by simp[arena_defrag_def] >>
      `arena_live ar <= ar.acap` by metis_tac[arena_live_le_acap] >> decide_tac)
  >- (rw[occupied_arena_occ] >>
      `arena_occ (arena_defrag ar) = arange 0 (arena_live ar)` by metis_tac[arena_defrag_frag_zero] >>
      simp[arange_def])
QED
(* ====================================================================== *)
(* ====  PART C -- the labelled machine step, and the two transitions ==== *)
(* ====================================================================== *)

(* One labelled transition per runtime routine. P2 defines the two that carry real proof -- Collect runs the model's
   collect on the gc heap; Defrag runs arena_defrag on the ngc arena -- each touching only its own region. The remaining
   routines are added as further labels in a later layer; the state and this relation do not change when they are. *)
Definition gcm_step_def:
  (gcm_step Collect s =
     let (roots', heap', f) = collect s.gc_roots s.gc_heap
     in s with <| gc_roots := roots' ; gc_heap := heap' |>) /\
  (gcm_step Defrag s = s with gc_arena := arena_defrag s.gc_arena)
End

Theorem gcm_step_Defrag_arena[local]:
  (gcm_step Defrag s).gc_arena = arena_defrag s.gc_arena
Proof
  simp[gcm_step_def]
QED

(* INVARIANT PRESERVATION (Collect). A collection step takes a well-formed machine state to a well-formed one: the gc heap
   stays well-formed (collect_heap_ok + collect_roots_ok) and the arena is untouched. *)
Theorem gcm_step_Collect_wf:
  gcm_wf s ==> gcm_wf (gcm_step Collect s)
Proof
  rw[gcm_wf_def, gcm_step_def] >> pairarg_tac >> fs[] >> metis_tac[collect_heap_ok, collect_roots_ok]
QED

(* THE COLLECT TRANSITION. For a well-formed state, the Collect step is a forward simulation of the model's collect: it
   preserves the invariant, every reachable object survives with its pointers forwarded through f, and every surviving
   object is a relocated reachable original. The machine therefore observes exactly the object graph the model does,
   before and after a collection. *)
Theorem gcm_refines_collect:
  gcm_wf s ==>
  gcm_wf (gcm_step Collect s) /\
  ?f. (gcm_step Collect s).gc_roots = MAP (relocate_field f) s.gc_roots /\
      (!a fs hdr. reachable s.gc_roots s.gc_heap a /\ heap_lookup a s.gc_heap = SOME (Obj fs hdr) ==>
         heap_lookup (f a) (gcm_step Collect s).gc_heap = SOME (Obj (MAP (relocate_field f) fs) hdr)) /\
      (!c gs ghdr. heap_lookup c (gcm_step Collect s).gc_heap = SOME (Obj gs ghdr) ==>
         ?a fso. reachable s.gc_roots s.gc_heap a /\ heap_lookup a s.gc_heap = SOME (Obj fso ghdr) /\
                 gs = MAP (relocate_field f) fso)
Proof
  strip_tac >> conj_tac >- metis_tac[gcm_step_Collect_wf] >>
  fs[gcm_wf_def, gcm_step_def] >> pairarg_tac >> fs[] >>
  qexists_tac `f` >>
  `roots' = MAP (relocate_field f) s.gc_roots` by metis_tac[collect_related] >>
  rw[]
  >- (drule_all collect_related >> metis_tac[])
  >- (drule_all collect_sound >> metis_tac[])
QED

(* INVARIANT PRESERVATION (Defrag). A defrag step takes a well-formed machine state to a well-formed one: the arena stays
   well-formed (arena_defrag_wf) and the gc heap is untouched. *)
Theorem gcm_step_Defrag_wf:
  gcm_wf s ==> gcm_wf (gcm_step Defrag s)
Proof
  rw[gcm_wf_def, gcm_step_def] >> metis_tac[arena_defrag_wf]
QED

(* THE DEFRAG TRANSITION. For a well-formed state, the Defrag step compacts the ngc arena: it preserves the invariant,
   keeps every live block (forwarded to new_base, same size) and the block count, drives fragmentation to zero -- the
   arena's occupied words become exactly [0, arena_live) -- and so leaves a single free block at the top, in which any
   request that fits is never blocked. The ngc-arena analog of the Collect transition's gc-heap guarantees. *)
Theorem gcm_refines_defrag:
  gcm_wf s ==>
  gcm_wf (gcm_step Defrag s) /\
  (!a. a IN FDOM s.gc_arena.blocks ==>
       new_base s.gc_arena a IN FDOM (gcm_step Defrag s).gc_arena.blocks /\
       (gcm_step Defrag s).gc_arena.blocks ' (new_base s.gc_arena a) = s.gc_arena.blocks ' a) /\
  CARD (FDOM (gcm_step Defrag s).gc_arena.blocks) = CARD (FDOM s.gc_arena.blocks) /\
  arena_occ (gcm_step Defrag s).gc_arena = arange 0 (arena_live s.gc_arena) /\
  (!n. n <= s.gc_arena.acap - arena_live s.gc_arena ==>
       gap_ok (gcm_step Defrag s).gc_arena (arena_live s.gc_arena) n)
Proof
  strip_tac >> `arena_wf s.gc_arena` by fs[gcm_wf_def] >>
  simp[gcm_step_Defrag_arena] >> conj_tac >- metis_tac[gcm_step_Defrag_wf] >>
  metis_tac[arena_defrag_content, arena_defrag_frag_zero, arena_defrag_gap]
QED

(* ---- No cheat and no oracle ---- *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("collect_roots_ok", collect_roots_ok),
           ("gcm_step_Collect_wf", gcm_step_Collect_wf), ("gcm_refines_collect", gcm_refines_collect),
           ("gcm_step_Defrag_wf", gcm_step_Defrag_wf), ("gcm_refines_defrag", gcm_refines_defrag),
           ("arange_count", arange_count), ("FINITE_arange", FINITE_arange), ("CARD_arange", CARD_arange),
           ("card_bigunion_sigma", card_bigunion_sigma), ("arena_live_le_acap", arena_live_le_acap),
           ("FINITE_before", FINITE_before), ("FINITE_new_dom", FINITE_new_dom),
           ("new_base_plus", new_base_plus), ("new_base_size_le_live", new_base_size_le_live),
           ("new_base_mono", new_base_mono), ("new_base_inj", new_base_inj),
           ("defrag_FDOM", defrag_FDOM), ("defrag_apply", defrag_apply), ("defrag_disjoint", defrag_disjoint),
           ("arena_defrag_content", arena_defrag_content), ("arena_defrag_wf", arena_defrag_wf),
           ("arena_defrag_frag_zero", arena_defrag_frag_zero), ("occupied_arena_occ", occupied_arena_occ),
           ("arena_defrag_gap", arena_defrag_gap)];
