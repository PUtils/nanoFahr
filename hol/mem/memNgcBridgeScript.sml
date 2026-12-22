(* The ngc byte bridge of Fahr's memory model, for HOL4.

   Companion to docs/design/memory-model.md. The gc byte bridge (memBridgeScript) lays the collected heap into the gc
   node's bytes. This theory does the same for the ngc node's manual allocator: it gives each live ngc block an
   object-content model and proves that an allocation, serialised into the flat bytes, reads back bit-for-bit, preserves
   the representation of every other live block, stays inside the ngc node, and leaves the gc node (hence the collector's
   own heap) untouched.

   An ngc object serialises EXACTLY like a gc cell — the same `Obj fs hdr` through memBridge's field_word / cell_slots /
   write_slots, over the machine's mem_write, in frc's layout: a four-word (32-byte) header (w0 the semantic `hdr`)
   followed by the field payload. No second layout. This is additive over memArenaScript: the arena there tracks block
   extents and generations; here a separate `ngc_content` map carries each block's object, and `ngc_ok` ties the two
   (a block's byte size is its object's serialised size). memArena is not touched.

   The (bse, H) parameters threaded through write_ngc / ngc_obj_repr / ngc_repr are what memBridge's field_word reads a
   pointer field's target base and generation from (for an ngc->gc field, the gc node's low byte and the gc heap); the
   theorems hold for any choice, so this bridge commits to nothing about where ngc pointers land.

   Units. The merged arena is byte-addressed: `arena_block_in_ngc` places arena coordinate a at byte node_lo+a with
   acap = node_size (bytes). So an object of `cell_words` words occupies `8 * cell_words` bytes, and `alloc` is called
   with that byte size (`ngc_osize` = 8*(LENGTH fs + 4)). The header word w0 sits at node_lo NNgc + a, and field k at
   node_lo NNgc + a + 8*(4+k). *)
Theory memNgcBridge
Ancestors
  machine memHeap memBridge memCompact memArena memNode finite_map pred_set arithmetic rich_list list
Libs
  pred_setLib

(* ---- Addressing and serialisation ---- *)

(* The byte address of ngc block base a (a is a byte offset within the ngc node). *)
Definition ngc_addr_def:
  ngc_addr l a = node_lo l NNgc + a
End

(* The serialised byte size of an object in frc's layout: the four-word (32-byte) header plus one 64-bit word per
   field. *)
Definition ngc_osize_def:
  ngc_osize fs = 8 * (LENGTH fs + 4)
End

(* Materialise an object at block base a, reusing memBridge's cell serialisation and write_slots over mem_write. The
   (bse, H) parameters are what memBridge's field_word reads a pointer field's target base and generation from: for an
   ngc->gc field, bse is the gc node's low byte and H the gc heap. They are threaded opaquely; the ngc theorems hold for
   any choice. *)
Definition write_ngc_def:
  write_ngc bse H l a fs hdr m = write_slots (ngc_addr l a) (cell_slots bse H (Obj fs hdr)) m
End

(* The object (fs, hdr) is represented in the bytes at block base a (frc layout: header word w0 first, fields after the
   four-word header): the header reads back at offset 0 and field k at word 4+k. *)
Definition ngc_obj_repr_def:
  ngc_obj_repr bse H l a fs hdr m <=>
    load_le m (ngc_addr l a) 8 = hdr /\
    (!k. k < LENGTH fs ==> load_le m (ngc_addr l a + 8 * (4 + k)) 8 = field_word bse H (EL k fs))
End

(* ---- The additive content layer over the arena ---- *)

(* ngc_content maps each live block base to its object (fields, header). ngc_ok ties it to the arena: same live set,
   and a block's recorded byte size is exactly its object's serialised size. *)
Definition ngc_ok_def:
  ngc_ok ar ct <=>
    FDOM ct = FDOM ar.blocks /\
    (!a. a IN FDOM ct ==> ar.blocks ' a = ngc_osize (FST (ct ' a)))
End

(* The representation relation for the whole ngc node: every live block's object is in the bytes. *)
Definition ngc_repr_def:
  ngc_repr bse H l ct m <=>
    !a. a IN FDOM ct ==> ngc_obj_repr bse H l a (FST (ct ' a)) (SND (ct ' a)) m
End

(* ---- Object slots ---- *)

Theorem LENGTH_cell_slots_obj:
  !bse H fs hdr. LENGTH (cell_slots bse H (Obj fs hdr)) = LENGTH fs + 4
Proof
  rw[cell_slots_def]
QED

Theorem cell_slots_obj_EL_field:
  !k bse H fs hdr. k < LENGTH fs ==>
    EL (4 + k) (cell_slots bse H (Obj fs hdr)) = SOME (field_word bse H (EL k fs))
Proof
  rpt strip_tac >> rw[cell_slots_def] >>
  `k + 4 = SUC (SUC (SUC (SUC k)))` by decide_tac >> pop_assum SUBST1_TAC >>
  rewrite_tac[EL, TL, HD] >> simp[EL_MAP]
QED

Theorem cell_slots_obj_EL_hdr:
  !bse H fs hdr. EL 0 (cell_slots bse H (Obj fs hdr)) = SOME hdr
Proof
  rw[cell_slots_def]
QED

(* ---- Round-trip ---- *)

(* THE ROUND-TRIP. An object materialised at block base a reads back bit-for-bit: every field word and the header. The
   memBridge write_slots_read lemma carries over directly, since an ngc object is just a gc cell placed at ngc_addr a. *)
Theorem write_ngc_roundtrip:
  !bse H l a fs hdr m. ngc_obj_repr bse H l a fs hdr (write_ngc bse H l a fs hdr m)
Proof
  rw[ngc_obj_repr_def, write_ngc_def]
  >- (qspecl_then [`cell_slots bse H (Obj fs hdr)`, `ngc_addr l a`, `m`, `0`, `hdr`] mp_tac write_slots_read >>
      simp[LENGTH_cell_slots_obj, cell_slots_obj_EL_hdr])
  >- (qspecl_then [`cell_slots bse H (Obj fs hdr)`, `ngc_addr l a`, `m`, `4 + k`, `field_word bse H (EL k fs)`]
        mp_tac write_slots_read >>
      simp[LENGTH_cell_slots_obj, cell_slots_obj_EL_field])
QED

(* ---- Frame: a block write touches only its own byte range ---- *)

(* An 8-byte load whose range lies entirely below or entirely above the written block is unchanged. *)
Theorem write_ngc_preserves_load:
  !bse H l a fs hdr m d. d + 8 <= ngc_addr l a \/ ngc_addr l a + ngc_osize fs <= d ==>
    load_le (write_ngc bse H l a fs hdr m) d 8 = load_le m d 8
Proof
  rpt gen_tac >> strip_tac >> rw[write_ngc_def] >> irule load_le_cong >> rw[] >| [
    (irule write_slots_below >> simp[]),
    (irule write_slots_above >> fs[LENGTH_cell_slots_obj, ngc_osize_def]) ]
QED

(* An object at a is undisturbed by a write to a disjoint block a0. *)
Theorem write_ngc_preserves_obj_repr:
  !bse H l a0 fs0 hdr0 a gfs ghdr m.
    (ngc_addr l a0 + ngc_osize fs0 <= ngc_addr l a \/ ngc_addr l a + ngc_osize gfs <= ngc_addr l a0) /\
    ngc_obj_repr bse H l a gfs ghdr m ==>
    ngc_obj_repr bse H l a gfs ghdr (write_ngc bse H l a0 fs0 hdr0 m)
Proof
  strip_tac >> fs[ngc_obj_repr_def] >> rw[] >>
  qmatch_goalsub_abbrev_tac `load_le _ D 8` >>
  `load_le (write_ngc bse H l a0 fs0 hdr0 m) D 8 = load_le m D 8`
     by (irule write_ngc_preserves_load >> fs[Abbr`D`, ngc_osize_def]) >>
  fs[Abbr`D`]
QED

(* ---- In-node and cross-node isolation ---- *)

(* A block that fits the ngc node is written entirely inside the ngc node's byte range, hence inside [0, mem_size). *)
Theorem write_ngc_in_ngc:
  !l a fs x. layout_wf l /\ a + ngc_osize fs <= node_size l NNgc /\ x < ngc_osize fs ==>
    in_node l NNgc (ngc_addr l a + x) /\ ngc_addr l a + x < l.msize
Proof
  rw[ngc_addr_def, in_node_def, node_size_def, node_lo_def, node_hi_def, node_range_def, layout_wf_def] >>
  decide_tac
QED

(* An ngc write changes no byte of the gc node: ngc sits above gc (b3 <= every ngc address), so every gc-node byte is
   below the write. The collector's heap, which lives in the gc node, is therefore byte-identical across an allocation —
   and so are the machine's sandbox theorems, which range over the whole block. *)
Theorem write_ngc_gc_untouched:
  !bse H l a fs hdr m x. layout_wf l /\ in_node l NGc x ==> write_ngc bse H l a fs hdr m x = m x
Proof
  rw[write_ngc_def] >> irule write_slots_below >>
  fs[in_node_def, ngc_addr_def, node_lo_def, node_hi_def, node_range_def, layout_wf_def] >> decide_tac
QED

(* So an ngc allocation preserves the gc byte-representation: a gc heap that fits its node reads back unchanged. *)
Theorem write_ngc_preserves_gc_repr:
  !bse H l gcheap a fs hdr m. layout_wf l /\ 8 * heap_len gcheap <= node_size l NGc /\
    heap_repr (node_lo l NGc) gcheap m ==>
    heap_repr (node_lo l NGc) gcheap (write_ngc bse H l a fs hdr m)
Proof
  rw[heap_repr_def] >>
  `load_le (write_ngc bse H l a fs hdr m) (node_lo l NGc + 8 * i) 8 = load_le m (node_lo l NGc + 8 * i) 8`
    by (irule write_ngc_preserves_load >> disj1_tac >>
        fs[LENGTH_heap_slots, ngc_addr_def, node_size_def, node_lo_def, node_hi_def, node_range_def, layout_wf_def]) >>
  fs[]
QED

(* ---- Disjoint intervals from the arena's DISJOINT ---- *)

Theorem arange_disjoint_le:
  !a1 n1 a2 n2. 0 < n1 /\ 0 < n2 /\ DISJOINT (arange a1 n1) (arange a2 n2) ==>
    a1 + n1 <= a2 \/ a2 + n2 <= a1
Proof
  rw[arange_def, DISJOINT_ALT] >> CCONTR_TAC >> fs[NOT_LESS_EQUAL] >>
  Cases_on `a1 <= a2`
  >- (first_x_assum (qspec_then `a2` mp_tac) >> simp[])
  >- (first_x_assum (qspec_then `a1` mp_tac) >> simp[])
QED

(* ---- Allocation preserves and extends the representation ---- *)

(* THE CAPSTONE OF THIS SLICE. Allocating an object of size ngc_osize fs and materialising it:
     - round-trips: the new block reads back as (fs, hdr);
     - preserves ngc_ok (the content map stays consistent with the arena);
     - preserves ngc_repr: every block already present still reads back, because alloc's block is disjoint from each of
       them (alloc_disjoint), so the write misses their bytes.
   Together with write_ngc_preserves_gc_repr (the gc node is untouched) and write_ngc_in_ngc (the write stays in the ngc
   node), an allocation is a byte-level extension of the ngc representation that disturbs nothing — live blocks, the
   collector's heap, or the machine's isolation.

   SCOPE. This theorem covers allocation and the automatic, alloc-triggered collection, which is mark-SWEEP: it relocates
   nothing and frees only gc blocks, so it never moves an ngc block and never rewrites an arena-chain link. That is why
   w2/w3 are carried through verbatim (opaque, never forwarded) and why the content map is preserved by disjointness
   alone. Explicit defrag is a SEPARATE operation that DOES relocate an unpinned ngc block and forward both its payload
   pointers and its w2/w3 arena-chain links; that case — defrag-driven ngc relocation with link-forwarding — is a real,
   still-open follow-on theorem, deferred here, not covered by this one. *)
Theorem arena_alloc_ngc_repr:
  !bse H ar ct l fs hdr h ar' m.
    arena_wf ar /\ ngc_ok ar ct /\ ngc_repr bse H l ct m /\
    arena_alloc ar (ngc_osize fs) = SOME (h, ar') ==>
    ngc_ok ar' (ct |+ (h.haddr, (fs, hdr))) /\
    ngc_obj_repr bse H l h.haddr fs hdr (write_ngc bse H l h.haddr fs hdr m) /\
    ngc_repr bse H l (ct |+ (h.haddr, (fs, hdr))) (write_ngc bse H l h.haddr fs hdr m)
Proof
  rpt gen_tac >> strip_tac >>
  (* destructure the allocation: the gap address is a0, the new block [a0, a0+ngc_osize fs) *)
  qpat_x_assum `arena_alloc _ _ = _` mp_tac >> simp[arena_alloc_def] >>
  Cases_on `find_gap ar (ngc_osize fs) 0` >> simp[] >> strip_tac >>
  imp_res_tac find_gap_SOME >>
  rename1 `find_gap ar (ngc_osize fs) 0 = SOME a0` >>
  `~occupied ar a0` by (fs[gap_ok_def] >> first_x_assum irule >> simp[ngc_osize_def]) >>
  gvs[] >> `0 < ngc_osize fs` by simp[ngc_osize_def] >> rpt conj_tac
  >- (* ngc_ok: FDOM ct = FDOM ar.blocks carries over the update; sizes still match the content *)
     (fs[ngc_ok_def] >> rw[FDOM_FUPDATE, FAPPLY_FUPDATE_THM] >> fs[] >> rw[] >> fs[FAPPLY_FUPDATE_THM])
  >- (* round-trip for the freshly materialised block *)
     simp[write_ngc_roundtrip]
  >- (* ngc_repr: the new block round-trips; each old block a is disjoint from [a0, a0+ngc_osize fs), so its bytes are
        untouched and it still reads back *)
     (rw[ngc_repr_def] >> Cases_on `a = a0` >> fs[FAPPLY_FUPDATE_THM, write_ngc_roundtrip] >>
      `a IN FDOM ar.blocks` by (fs[ngc_ok_def] >> metis_tac[]) >>
      `ar.blocks ' a = ngc_osize (FST (ct ' a))` by fs[ngc_ok_def] >>
      `0 < ar.blocks ' a` by (fs[arena_wf_def] >> res_tac >> fs[]) >>
      (* a0 is a gap, so no point of [a0, a0+ngc_osize fs) lies inside the live block a *)
      `a0 + ngc_osize fs <= a \/ a + ar.blocks ' a <= a0` by
        (CCONTR_TAC >> fs[NOT_LESS_EQUAL] >>
         `a0 <= MAX a0 a /\ MAX a0 a < a0 + ngc_osize fs /\ a <= MAX a0 a /\ MAX a0 a < a + ar.blocks ' a`
            by (rw[MAX_DEF] >> fs[]) >>
         `~occupied ar (MAX a0 a)` by (fs[gap_ok_def] >> first_x_assum irule >> simp[]) >>
         fs[occupied_def] >> first_x_assum (qspec_then `a` mp_tac) >> simp[]) >>
      `ngc_obj_repr bse H l a (FST (ct ' a)) (SND (ct ' a)) m` by fs[ngc_repr_def] >>
      irule write_ngc_preserves_obj_repr >> fs[ngc_addr_def])
QED

(* ---- Cross-node pointers and the collector's roots ---- *)

(* An ngc object's fields are the same Ptr/Word tagging the gc side uses, so an ngc->gc pointer serialises and forwards
   exactly as a gc pointer does: a Ptr field is the pointee's payload byte-address with its generation in the high bits,
   and a collection forwards it by rewriting the offset inside (relocate_field f (Ptr a) = Ptr (f a)), so it becomes the
   pointer to the relocated pointee. The collector needs no new mechanism for cross-node pointers — it suffices that
   every ngc->gc pointer is in the root set `collect` walks, which is the roots_ok obligation already stated for the gc
   side; an omitted ngc->gc pointer fails roots_ok rather than dangling. *)
Theorem ngc_ptr_forwards_as_gc:
  !bse H f a.
    field_word bse H (Ptr a) = n2w (bse + 8 * a + 32) || (gen_at H a << 48) /\
    field_word bse H (relocate_field f (Ptr a)) = field_word bse H (Ptr (f a))
Proof
  rw[field_word_def, relocate_field_def]
QED

(* ---- No cheat and no oracle ---- *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("LENGTH_cell_slots_obj", LENGTH_cell_slots_obj), ("cell_slots_obj_EL_field", cell_slots_obj_EL_field),
           ("cell_slots_obj_EL_hdr", cell_slots_obj_EL_hdr), ("write_ngc_roundtrip", write_ngc_roundtrip),
           ("write_ngc_preserves_load", write_ngc_preserves_load),
           ("write_ngc_preserves_obj_repr", write_ngc_preserves_obj_repr), ("write_ngc_in_ngc", write_ngc_in_ngc),
           ("write_ngc_gc_untouched", write_ngc_gc_untouched),
           ("write_ngc_preserves_gc_repr", write_ngc_preserves_gc_repr),
           ("arange_disjoint_le", arange_disjoint_le), ("arena_alloc_ngc_repr", arena_alloc_ngc_repr),
           ("ngc_ptr_forwards_as_gc", ngc_ptr_forwards_as_gc)];
