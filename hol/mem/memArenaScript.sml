(* The ngc arena of Fahr's memory model, for HOL4.

   Companion to docs/design/memory-model.md. The ngc node is manually managed: a program allocates and frees by hand.
   This theory models the arena over the ngc node's word range and proves the runtime's half of memory safety:

     - alloc returns a block disjoint from every live block and inside the node, or fails cleanly;
     - a deref through a pointer whose generation does not match the slot's gives Undefined (NONE here), never another
       object's memory. A free bumps the generation, so use-after-free, double-free and a stale reference after a
       transfer are all caught by this one mechanism.

   The language-level claim that well-typed frc programs never produce a mismatched generation at all is frc's own
   soundness obligation; here we prove the runtime detects any mismatch rather than corrupting memory. *)
Theory memArena
Ancestors
  finite_map pred_set arithmetic combin memNode
Libs
  pred_setLib

(* The half-open word range [a, a+n). *)
Definition arange_def:
  arange (a:num) (n:num) = { x | a <= x /\ x < a + n }
End

(* An arena: its capacity in words (the ngc node size), the live blocks as a map from base address to size, and the
   current generation of each slot (base address). *)
Datatype: arena = <| acap : num ; blocks : num |-> num ; gen : num -> num |>
End

(* A pointer into the arena: a base address and the generation it was taken at. *)
Datatype: handle = <| haddr : num ; hgen : num |>
End

(* A word is occupied when it falls inside some live block. *)
Definition occupied_def:
  occupied ar x <=> ?a. a IN FDOM ar.blocks /\ a <= x /\ x < a + ar.blocks ' a
End

(* Well-formed: every live block is non-empty, inside the capacity, and disjoint from every other. *)
Definition arena_wf_def:
  arena_wf ar <=>
    (!a. a IN FDOM ar.blocks ==> 0 < ar.blocks ' a /\ a + ar.blocks ' a <= ar.acap) /\
    (!a b. a IN FDOM ar.blocks /\ b IN FDOM ar.blocks /\ a <> b ==>
           DISJOINT (arange a (ar.blocks ' a)) (arange b (ar.blocks ' b)))
End

(* ---- alloc ---- *)

(* A gap for n words at a: in bounds and touching no live block. *)
Definition gap_ok_def:
  gap_ok ar a n <=> a + n <= ar.acap /\ (!x. a <= x /\ x < a + n ==> ~occupied ar x)
End

(* The lowest in-bounds gap of size n at or above a, searching upward; NONE if none fits. *)
Definition find_gap_def:
  find_gap ar n a =
    if a >= ar.acap then NONE
    else if a + n > ar.acap then NONE
    else if gap_ok ar a n then SOME a
    else find_gap ar n (a + 1)
Termination
  WF_REL_TAC `measure (\(ar,n,a). ar.acap - a)`
End

Definition arena_alloc_def:
  arena_alloc ar n =
    case find_gap ar n 0 of
      NONE => NONE
    | SOME a => SOME (<| haddr := a ; hgen := ar.gen a |>, ar with blocks := ar.blocks |+ (a, n))
End

(* ---- free and deref ---- *)

(* Freeing removes the block and bumps the slot's generation, so every handle taken before now mismatches. *)
Definition arena_free_def:
  arena_free ar a =
    ar with <| blocks := ar.blocks \\ a ; gen := (a =+ (ar.gen a + 1)) ar.gen |>
End

(* A deref succeeds only when the handle names a live block AND carries that slot's current generation. *)
Definition arena_deref_def:
  arena_deref ar h =
    if h.haddr IN FDOM ar.blocks /\ ar.gen h.haddr = h.hgen then SOME h.haddr else NONE
End

(* ---- find_gap facts ---- *)

Theorem find_gap_SOME:
  !ar n a b. find_gap ar n a = SOME b ==> gap_ok ar b n /\ a <= b
Proof
  ho_match_mp_tac find_gap_ind >> rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  qpat_x_assum `find_gap _ _ _ = SOME _` mp_tac >>
  once_rewrite_tac[find_gap_def] >> rw[] >> fs[] >> res_tac >> fs[]
QED

(* ---- alloc theorems ---- *)

(* A returned block lies inside the node's capacity. *)
Theorem alloc_in_bounds:
  arena_alloc ar n = SOME (h, ar') ==> h.haddr + n <= ar.acap
Proof
  rw[arena_alloc_def] >> Cases_on `find_gap ar n 0` >> gvs[] >> imp_res_tac find_gap_SOME >> fs[gap_ok_def]
QED

(* A returned block is disjoint from every block that was already live. *)
Theorem alloc_disjoint:
  arena_alloc ar n = SOME (h, ar') /\ b IN FDOM ar.blocks ==>
  DISJOINT (arange h.haddr n) (arange b (ar.blocks ' b))
Proof
  rw[arena_alloc_def] >> Cases_on `find_gap ar n 0` >> gvs[] >> imp_res_tac find_gap_SOME >>
  fs[gap_ok_def, DISJOINT_ALT, arange_def] >> rw[] >> CCONTR_TAC >> fs[] >>
  first_x_assum drule >> rw[occupied_def] >> qexists_tac `b` >> simp[]
QED

(* alloc fails cleanly: no fitting gap means NONE, and the arena is untouched. *)
Theorem alloc_fails_cleanly:
  find_gap ar n 0 = NONE ==> arena_alloc ar n = NONE
Proof
  rw[arena_alloc_def]
QED

(* alloc preserves well-formedness: the fresh block is non-empty, in bounds, and disjoint from every live block. *)
Theorem alloc_wf:
  arena_wf ar /\ 0 < n /\ arena_alloc ar n = SOME (h, ar') ==> arena_wf ar'
Proof
  rw[arena_alloc_def] >> Cases_on `find_gap ar n 0` >> gvs[] >> imp_res_tac find_gap_SOME >>
  rename1 `find_gap ar n 0 = SOME a` >>
  `~occupied ar a /\ a + n <= ar.acap` by fs[gap_ok_def] >>
  `a NOTIN FDOM ar.blocks` by
    (CCONTR_TAC >> fs[occupied_def, arena_wf_def] >> res_tac >>
     `a <= a /\ a < a + ar.blocks ' a` by simp[] >> metis_tac[]) >>
  simp[arena_wf_def, FDOM_FUPDATE, FAPPLY_FUPDATE_THM] >> conj_tac
  >- (rw[] >> gvs[] >> fs[arena_wf_def] >> res_tac >> fs[]) >>
  rpt gen_tac >> strip_tac >> gvs[]
  >- (rw[DISJOINT_ALT, arange_def] >> fs[gap_ok_def] >> CCONTR_TAC >> fs[] >>
      first_x_assum (qspec_then `x` mp_tac) >> simp[occupied_def] >> metis_tac[])
  >- (rw[DISJOINT_ALT, arange_def] >> fs[gap_ok_def] >> CCONTR_TAC >> fs[] >>
      first_x_assum (qspec_then `x` mp_tac) >> simp[occupied_def] >> metis_tac[]) >>
  `a' <> a /\ b <> a` by metis_tac[] >> gvs[] >> fs[arena_wf_def] >> metis_tac[]
QED

(* A freshly allocated handle derefs to its address. *)
Theorem alloc_handle_valid:
  arena_alloc ar n = SOME (h, ar') ==> arena_deref ar' h = SOME h.haddr
Proof
  rw[arena_alloc_def] >> Cases_on `find_gap ar n 0` >> gvs[arena_deref_def, FAPPLY_FUPDATE_THM]
QED

(* ---- dead-pointer theorems ---- *)

(* A generation mismatch always derefs to NONE: never another object's memory. *)
Theorem stale_gen_none:
  h.hgen <> ar.gen h.haddr ==> arena_deref ar h = NONE
Proof
  rw[arena_deref_def]
QED

(* After freeing a, any handle to a derefs to NONE: the block is gone. This is use-after-free detection. *)
Theorem deref_after_free_none:
  h.haddr = a ==> arena_deref (arena_free ar a) h = NONE
Proof
  rw[arena_deref_def, arena_free_def, DOMSUB_FAPPLY_THM]
QED

(* And a handle taken before the free mismatches the bumped generation even if the slot is reused. *)
Theorem old_handle_stale_after_free:
  h.haddr = a /\ h.hgen = ar.gen a ==> h.hgen <> (arena_free ar a).gen a
Proof
  rw[arena_free_def, APPLY_UPDATE_THM]
QED

(* Freeing twice is harmless: the second free changes the block map no further. *)
Theorem double_free_blocks_idem:
  (arena_free (arena_free ar a) a).blocks = (arena_free ar a).blocks
Proof
  rw[arena_free_def, DOMSUB_IDEM]
QED

(* free preserves well-formedness. *)
Theorem free_wf:
  arena_wf ar ==> arena_wf (arena_free ar a)
Proof
  rw[arena_wf_def, arena_free_def, DOMSUB_FAPPLY_THM, FDOM_DOMSUB] >> metis_tac[]
QED

(* ---- bridge to the node partition ---- *)

(* Placed at the ngc node's low edge, an in-bounds arena block sits inside the ngc byte range, hence inside the
   machine's block [0, mem_size). *)
Theorem arena_block_in_ngc:
  layout_wf l /\ ar.acap = node_size l NNgc /\ a + n <= ar.acap /\ x < n ==>
  in_node l NNgc (node_lo l NNgc + a + x)
Proof
  rw[in_node_def, node_size_def] >>
  `node_lo l NNgc <= node_hi l NNgc` by metis_tac[node_lo_le_hi] >> decide_tac
QED

(* ---- No cheat and no oracle ---- *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("find_gap_SOME", find_gap_SOME), ("alloc_wf", alloc_wf), ("alloc_in_bounds", alloc_in_bounds),
           ("alloc_disjoint", alloc_disjoint), ("alloc_fails_cleanly", alloc_fails_cleanly),
           ("alloc_handle_valid", alloc_handle_valid),
           ("stale_gen_none", stale_gen_none), ("deref_after_free_none", deref_after_free_none),
           ("old_handle_stale_after_free", old_handle_stale_after_free),
           ("double_free_blocks_idem", double_free_blocks_idem), ("free_wf", free_wf),
           ("arena_block_in_ngc", arena_block_in_ngc)];
