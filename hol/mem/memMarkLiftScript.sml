(* Lifting the arena header-marking walk to the ngc content relation.

   Companion to docs/design/memory-refinement.md. memMarkBindScript proved the raw-word postcondition of the mark loop:
   driving the w2-link node list to the exit sets each visited node's w0 and leaves every disjoint word untouched. This
   theory ties that to the abstract live set the content relation ngc_repr is keyed on, with NO correspondence left as a
   hypothesis: it names the invariant that the doubly-linked arena chain faithfully enumerates the live blocks, banks
   block-disjointness from arena_wf, and proves that over such a chain the mark loop leaves every live block in FDOM ct
   represented with its header mark bit set and its fields intact.

   The chain discipline is doubly-linked with an intrusive pprev back-link: w2 (byte offset 16) is the forward link the
   loop walks; w3 (offset 24) holds the ADDRESS of the forward slot that points at this node -- the fixed head slot hs
   for the first node, the predecessor's own w2 field (its base + 16) otherwise. This is the classic pprev idiom that
   gives O(1) unlink with no head-case branch: prepend on alloc, splice on free. arena_chain_ok fixes that shape over a
   head slot hs and chain start hd (hs holds hd). Proving the emitted allocator and free routine MAINTAIN arena_chain_ok
   is the separate establishment theorem; this file is the lift that consumes it. The moving/relocate phase (defrag slide
   with link forwarding) stays a documented hypothesis and is untouched here. *)
Theory memMarkLift
Ancestors
  machine memEmit memRun memExec memLoop memBridge memNgcBridge memDefrag memMarkBind memArena memNode
  finite_map pred_set list rich_list arithmetic
Libs
  wordsLib pred_setLib

(* ---- the doubly-linked chain invariant ---- *)

(* The w3 pprev back-link of the node based at byte address a: the 64-bit word at offset 24. By discipline it holds the
   address of the forward slot that points at a (the head slot hs, or the predecessor's w2 field at base + 16). *)
Definition w3_prev_def:
  w3_prev m a = w2n (load_le m (a + 24) 8 : word64)
End

(* The arena chain is faithful: the w2-link chain walked forward from hd enumerates exactly the live blocks' header
   addresses (one per block, no dups); the head slot hs holds hd; and each node's w3 points at the forward slot that
   references it (hs for the first node, the predecessor's base + 16 otherwise). node_lo-relative block base a is live
   iff its header address ngc_addr l a is on the chain. *)
Definition arena_chain_ok_def:
  arena_chain_ok l hs hd ct m <=>
    ?ns. w2_chain m hd ns /\ ALL_DISTINCT ns /\
         LIST_TO_SET ns = IMAGE (ngc_addr l) (FDOM ct) /\
         w2n (load_le m hs 8 : word64) = hd /\
         (!i. i < LENGTH ns ==>
              w3_prev m (EL i ns) = (if i = 0 then hs else EL (i - 1) ns + 16))
End

(* ---- ngc_addr is injective ---- *)

Theorem ngc_addr_11:
  ngc_addr l a = ngc_addr l b <=> a = b
Proof
  rw[ngc_addr_def]
QED

(* ---- block-disjointness from arena_wf (the field-lift's (b)) ---- *)

(* Two distinct live blocks occupy disjoint byte extents, in the <= form write_ngc_preserves_obj_repr consumes. *)
Theorem live_blocks_byte_disjoint:
  arena_wf ar /\ ngc_ok ar ct /\ a IN FDOM ct /\ b IN FDOM ct /\ a <> b ==>
    ngc_addr l a + ngc_osize (FST (ct ' a)) <= ngc_addr l b \/
    ngc_addr l b + ngc_osize (FST (ct ' b)) <= ngc_addr l a
Proof
  rw[] >>
  `a IN FDOM ar.blocks /\ b IN FDOM ar.blocks` by gvs[ngc_ok_def] >>
  `ar.blocks ' a = ngc_osize (FST (ct ' a)) /\ ar.blocks ' b = ngc_osize (FST (ct ' b))` by metis_tac[ngc_ok_def] >>
  `0 < ar.blocks ' a /\ 0 < ar.blocks ' b` by metis_tac[arena_wf_def] >>
  `DISJOINT (arange a (ar.blocks ' a)) (arange b (ar.blocks ' b))` by metis_tac[arena_wf_def] >>
  `a + ar.blocks ' a <= b \/ b + ar.blocks ' b <= a` by metis_tac[arange_disjoint_le] >>
  simp[ngc_addr_def] >> decide_tac
QED

(* ---- the chain has one node per live block, each in bounds ---- *)

(* node_lo of the ngc node is the layout's b3 boundary. *)
Theorem node_lo_NNgc:
  node_lo l NNgc = l.b3
Proof
  rw[node_lo_def, node_range_def]
QED

(* The chain length equals the number of live blocks. *)
Theorem arena_chain_len_card:
  FINITE (FDOM ct) /\ ALL_DISTINCT ns /\ LIST_TO_SET ns = IMAGE (ngc_addr l) (FDOM ct) ==>
    LENGTH ns = CARD (FDOM ct)
Proof
  rw[] >>
  `LENGTH ns = CARD (LIST_TO_SET ns)` by metis_tac[ALL_DISTINCT_CARD_LIST_TO_SET] >>
  `CARD (IMAGE (ngc_addr l) (FDOM ct)) = CARD (FDOM ct)` by
     (irule CARD_IMAGE_INJ >> rw[ngc_addr_11]) >>
  fs[]
QED

(* Each live block's header, w2 and w3 words all fit below mem_size: nodes_ok for the chain. *)
Theorem arena_chain_nodes_ok:
  layout_wf l /\ l.msize = msz /\ ar.acap = node_size l NNgc /\ arena_wf ar /\ ngc_ok ar ct /\
  LIST_TO_SET ns = IMAGE (ngc_addr l) (FDOM ct) ==>
    nodes_ok msz ns
Proof
  rw[nodes_ok_def, EVERY_MEM] >>
  rename1 `ngc_addr l b + 24 <= l.msize` >>
  `b IN FDOM ar.blocks` by gvs[ngc_ok_def] >>
  `ar.blocks ' b = ngc_osize (FST (ct ' b))` by metis_tac[ngc_ok_def] >>
  `b + ar.blocks ' b <= ar.acap` by metis_tac[arena_wf_def] >>
  `32 <= ngc_osize (FST (ct ' b))` by (rw[ngc_osize_def] >> decide_tac) >>
  `node_size l NNgc = l.msize - l.b3` by rw[node_size_def, node_hi_def, node_lo_def, node_range_def] >>
  `l.b3 <= l.msize` by fs[layout_wf_def] >>
  simp[ngc_addr_def, node_lo_NNgc] >> decide_tac
QED

(* ---- THE LIFT ---- *)

(* THE CAPSTONE OF THIS SLICE. Over a faithful doubly-linked chain, the mark loop reaches its exit and leaves every live
   block in FDOM ct represented with its header mark bit set and its fields intact: ngc_repr proper for the content map
   whose headers are OR'd with the mark bit. No correspondence hypothesis remains -- arena_chain_ok is the named invariant
   (established separately for the emitted allocator/free), block-disjointness is discharged from arena_wf, and the loop's
   raw-word postcondition from memMarkBind does the rest.

   SCOPE. Non-moving marking phase only. The moving/relocate phase (defrag slide with w2/w3 link forwarding) is a
   separate, still-open theorem and is not covered here. *)
Theorem mark_loop_lifts_ngc_repr:
  (p = prog_image canonical_prog mods msz grt iocap) /\ p.mem_size <= dimword (:64) /\
  layout_wf l /\ l.msize = p.mem_size /\ ar.acap = node_size l NNgc /\
  arena_wf ar /\ ngc_ok ar ct /\ ngc_repr bse H l ct s.mem /\
  arena_chain_ok l hs (w2n (s.regs 4)) ct s.mem /\
  s.pc = 843 /\ s.stat = Running /\
  7 * CARD (FDOM ct) + 2 <= s.fuel
  ==>
  ?s'. reaches fo host p (s,w) (s',w) /\ s'.pc = 851 /\ s'.stat = Running /\
       !a. a IN FDOM ct ==>
           ngc_obj_repr bse H l a (FST (ct ' a)) (SND (ct ' a) || 0x100000w) s'.mem
Proof
  strip_tac >>
  qpat_x_assum `arena_chain_ok l hs (w2n (s.regs 4)) ct s.mem`
     (strip_assume_tac o REWRITE_RULE[arena_chain_ok_def]) >>
  `FINITE (FDOM ct)` by rw[] >>
  `LENGTH ns = CARD (FDOM ct)` by metis_tac[arena_chain_len_card] >>
  `nodes_ok p.mem_size ns` by metis_tac[arena_chain_nodes_ok] >>
  `7 * LENGTH ns + 2 <= s.fuel` by fs[] >>
  `?s'. reaches fo host p (s,w) (s',w) /\ s'.pc = 851 /\ s'.stat = Running /\
        (!x. MEM x ns ==> load_le s'.mem x 8 = (load_le s.mem x 8 : word64) || 0x100000w) /\
        (!y. EVERY (\x. y + 8 <= x \/ x + 8 <= y) ns ==> load_le s'.mem y 8 = load_le s.mem y 8)`
     by (irule mark_loop_marks_chain >> metis_tac[]) >>
  qexists_tac `s'` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qx_gen_tac `a` >> strip_tac >>
  `ngc_addr l a IN IMAGE (ngc_addr l) (FDOM ct)`
     by (simp[IN_IMAGE] >> qexists_tac `a` >> asm_rewrite_tac[]) >>
  `ngc_addr l a IN LIST_TO_SET ns` by asm_rewrite_tac[] >>
  `MEM (ngc_addr l a) ns` by fs[] >>
  `ngc_obj_repr bse H l a (FST (ct ' a)) (SND (ct ' a)) s.mem`
     by (qpat_x_assum `ngc_repr bse H l ct s.mem` (strip_assume_tac o REWRITE_RULE[ngc_repr_def]) >>
         first_x_assum irule >> asm_rewrite_tac[]) >>
  qpat_x_assum `ngc_obj_repr bse H l a (FST (ct ' a)) (SND (ct ' a)) s.mem` mp_tac >>
  PURE_REWRITE_TAC[ngc_obj_repr_def] >> strip_tac >> conj_tac
  >- (* header: the mark loop OR'd the node word, which was the header *)
     (`load_le s'.mem (ngc_addr l a) 8 = (load_le s.mem (ngc_addr l a) 8 : word64) || 0x100000w`
        by (first_x_assum irule >> asm_rewrite_tac[]) >>
      asm_rewrite_tac[])
  >- (* field k: disjoint from every chain node, so untouched by the loop *)
     (rpt strip_tac >>
      `load_le s.mem (ngc_addr l a + 8 * (4 + k)) 8 = field_word bse H (EL k (FST (ct ' a)))`
        by (first_x_assum irule >> asm_rewrite_tac[]) >>
      `EVERY (\x. (ngc_addr l a + 8 * (4 + k)) + 8 <= x \/ x + 8 <= ngc_addr l a + 8 * (4 + k)) ns`
        by (rw[EVERY_MEM] >>
            qmatch_goalsub_rename_tac `_ <= ngc_addr l b` >>
            Cases_on `b = a`
            >- (gvs[] >> disj2_tac >> simp[ngc_addr_def])
            >- (`ngc_addr l a + ngc_osize (FST (ct ' a)) <= ngc_addr l b \/
                 ngc_addr l b + ngc_osize (FST (ct ' b)) <= ngc_addr l a`
                   by metis_tac[live_blocks_byte_disjoint] >>
                `8 * (4 + k) + 8 <= ngc_osize (FST (ct ' a))` by (rw[ngc_osize_def] >> decide_tac) >>
                `32 <= ngc_osize (FST (ct ' b))` by (rw[ngc_osize_def] >> decide_tac) >>
                fs[ngc_addr_def] >> decide_tac)) >>
      `load_le s'.mem (ngc_addr l a + 8 * (4 + k)) 8 = load_le s.mem (ngc_addr l a + 8 * (4 + k)) 8`
        by (first_x_assum irule >> asm_rewrite_tac[]) >>
      asm_rewrite_tac[])
QED

(* ---- No cheat and no oracle ---- *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("ngc_addr_11", ngc_addr_11), ("live_blocks_byte_disjoint", live_blocks_byte_disjoint),
           ("node_lo_NNgc", node_lo_NNgc),
           ("arena_chain_len_card", arena_chain_len_card), ("arena_chain_nodes_ok", arena_chain_nodes_ok),
           ("mark_loop_lifts_ngc_repr", mark_loop_lifts_ngc_repr)];
