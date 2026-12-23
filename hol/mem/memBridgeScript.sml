(* The byte bridge of Fahr's memory model, for HOL4.

   Companion to docs/design/memory-model.md (Layer 5, "the byte bridge"). This is the seam between the abstract heap of
   memHeapScript — a list of cells, each object a list of Ptr/Word fields and a header — and nanoFahr's flat
   `mem : num -> word8`. It reuses machineScript's own memory primitives, `load_le` and `mem_write`, and the machine's
   little-endian, 8-byte-per-word layout; it introduces NO second memory model and re-axiomatises nothing.

   It targets frc's SHIPPED object representation (frc/pointers.mfahr): a block is a four-word (32-byte) header then its
   field payload. Header word w0 is the semantic `hdr` (generation | flags | size); w1/w2/w3 (count|type_id, arena-chain
   links) are frc-internal bookkeeping the collector never reads as references, so the bridge leaves them unconstrained.
   An abstract word-offset a into a node maps to the byte address base + 8*a, where base is the node's low byte; the
   object's four header words are at words a..a+3 and its field k at word a+4+k. A plain Word field serialises to its
   value; a Ptr field to ONE word carrying the pointee's PAYLOAD byte address (base + 8*a' + 32, where a' is the
   pointee's forwarded offset) in bits 0..47 and the pointee's generation in bits 48... Free space serialises to
   don't-care bytes.

   What is proved here:
     - heap_repr base heap mem: the bytes at base represent the abstract heap.
     - heap_repr_write_heap: materialising a heap into the bytes satisfies heap_repr (the read-back).
     - write_heap_frame: materialising a heap touches ONLY the bytes of its own region, so a collection that rewrites
       the gc node leaves every other byte — hence the machine's escape-safety theorems — untouched.
     - write_heap_in_gc: a node-sized heap's bytes stay inside the gc node, hence inside [0, mem_size).
     - collect_bridge_related (THE CAPSTONE): after a collection, read the bytes of the collected heap through the
       forwarding map and every reachable object's fields and header come back bit-identical to the abstract
       collect_related image. The bytes move; a program reading through the model observes the same values. This carries
       the abstract crux down to the concrete `mem` and subsumes the abstract-only refinement theorem. *)
Theory memBridge
Ancestors
  machine memHeap memCompact memNode list rich_list arithmetic
Libs
  wordsLib blastLib

(* ---- Serialising a cell to 64-bit words (frc's shipped layout) ---- *)

(* The generation a block carries: the low fifteen bits of its header word w0 (= the abstract `hdr`). frc packs this
   generation into every pointer at the block, and bumps it on free so stale pointers no longer match — the
   stale-detection the arena model's deref already captures. *)
Definition gen_at_def:
  gen_at heap a =
    case heap_lookup a heap of
      SOME (Obj fs hdr) => (hdr : word64) && 0x7FFFw
    | _ => 0w
End

(* A field's machine word, in frc's representation. A plain Word keeps its value. A pointer to the object at
   word-offset a serialises to ONE word: bits 0..47 the absolute byte address of the pointee's PAYLOAD — the object's
   four-word (32-byte) header sits at words a..a+3, so the payload begins at word a+4 = byte base + 8*a + 32 — OR'd with
   the pointee's generation in bits 48... The forwarding map has already rewritten the offset a before serialisation, so
   this is the stored, forwarded pointer. *)
Definition field_word_def:
  field_word base heap (Word w) = (w : word64) /\
  field_word base heap (Ptr a) = n2w (base + 8 * a + 32) || (gen_at heap a << 48)
End

(* Pointer sentinels. frc encodes null / not-a-pointer as the word 0 and `Undefined` as 1 << 63 (bit 63 set). Both are
   NON-edges: a payload word that frc's per-type pointer map classifies as a pointer slot but that holds a sentinel is
   not a reachable reference. In this model a sentinel is simply a `Word` field (field_word (Word w) = w serialises it
   verbatim, including 0 and 1 << 63, and relocate_field leaves a Word untouched, so a collection never forwards it) —
   the `Ptr a` constructor is reserved for a LIVE pointer to the object at offset a. The two are disjoint by
   construction: a live pointer's serialised word has bit 63 clear and is non-zero, so it is never mistaken for a
   sentinel. The address bound below is frc's: a payload address fits in the 48 address bits. *)
Theorem ptr_word_live_not_sentinel_aux:
  !p g:word64. p <> 0w /\ ~word_bit 63 p /\ g && 0xFFFFFFFFFFFF8000w = 0w ==>
    p || (g << 48) <> 0w /\ ~word_bit 63 (p || (g << 48))
Proof
  blastLib.FULL_BBLAST_TAC
QED

Theorem field_word_Ptr_live_not_sentinel:
  !base heap a. base + 8 * a + 32 < 2 ** 48 ==>
    field_word base heap (Ptr a) <> 0w /\ ~word_bit 63 (field_word base heap (Ptr a))
Proof
  rw[field_word_def] >>
  `(n2w (base + 8 * a + 32) : word64) <> 0w` by simp[wordsTheory.n2w_11] >>
  `~word_bit 63 (n2w (base + 8 * a + 32) : word64)`
     by (simp[wordsTheory.word_bit_n2w] >> irule bitTheory.NOT_BIT_GT_TWOEXP >> simp[]) >>
  `gen_at heap a && 0xFFFFFFFFFFFF8000w = 0w`
     by (rw[gen_at_def] >> BasicProvers.EVERY_CASE_TAC >> blastLib.FULL_BBLAST_TAC) >>
  mp_tac (Q.SPECL [`n2w (base + 8 * a + 32)`, `gen_at heap a`] ptr_word_live_not_sentinel_aux) >> simp[]
QED

(* A cell's slots. An object is its four-word header then its field payload: slot 0 = the semantic header `hdr` (w0,
   generation | flags | size); slots 1..3 = w1/w2/w3 (count|type_id and the arena-chain links) — frc-internal
   bookkeeping, NOT object-graph edges (the collector never reads them as references and never rewrites them), so the
   bridge reserves them as three unconstrained slots; then field k of the payload at slot 4+k. Free space is that many
   don't-care slots. A slot is SOME w for a constrained word and NONE for an unconstrained one. *)
Definition cell_slots_def:
  cell_slots base heap (Obj fs hdr) =
    [SOME hdr; NONE; NONE; NONE] ++ MAP (\fld. SOME (field_word base heap fld)) fs /\
  cell_slots base heap (Free n) = REPLICATE n NONE
End

(* The slots of a whole heap. The first heap argument H is the fixed, complete heap that a pointer field's generation is
   read from (through field_word); the second is the list of cells being laid out, which the recursion walks. At the top
   both are the same heap. *)
Definition heap_slots_def:
  heap_slots base H [] = [] /\
  heap_slots base H (c::cs) = cell_slots base H c ++ heap_slots base H cs
End

(* The representation relation: for every constrained slot i, the little-endian word at base + 8*i is its value.
   Unconstrained slots constrain nothing; bytes outside the slots are unconstrained. *)
Definition heap_repr_def:
  heap_repr base heap mem <=>
    !i w. i < LENGTH (heap_slots base heap heap) /\ EL i (heap_slots base heap heap) = SOME w ==>
          load_le mem (base + 8 * i) 8 = w
End

(* ---- Materialising a heap into the flat bytes ---- *)

(* Write each constrained slot, in order, as an 8-byte little-endian word; skip free slots. Advances the address by 8
   per slot, so slot i lands at base + 8*i. Uses the machine's own mem_write. *)
Definition write_slots_def:
  write_slots base [] m = m /\
  write_slots base (NONE :: rest) m = write_slots (base + 8) rest m /\
  write_slots base (SOME w :: rest) m = write_slots (base + 8) rest (mem_write m base 8 w)
End

Definition write_heap_def:
  write_heap base heap m = write_slots base (heap_slots base heap heap) m
End

(* ---- Lengths ---- *)

Theorem LENGTH_cell_slots:
  !base heap c. LENGTH (cell_slots base heap c) = cell_words c
Proof
  rpt gen_tac >> Cases_on `c` >> rw[cell_slots_def, cell_words_def]
QED

Theorem heap_slots_APPEND:
  !base H xs ys. heap_slots base H (xs ++ ys) = heap_slots base H xs ++ heap_slots base H ys
Proof
  ntac 2 gen_tac >> Induct >> rw[heap_slots_def]
QED

Theorem LENGTH_heap_slots:
  !base H heap. LENGTH (heap_slots base H heap) = heap_len heap
Proof
  ntac 2 gen_tac >> Induct >> rw[heap_slots_def, heap_len_CONS, LENGTH_cell_slots]
QED

(* ---- The byte round-trip (machine-level) ---- *)

(* A word64 is the little-endian recomposition of its own eight bytes: writing v then reading eight bytes back gives v.
   Proved by bit-blasting the fully unfolded eight-byte load over the byte_of/mem_write definitions. *)
Theorem load_le_byte_of8:
  !v a. load_le (\x. byte_of v (x - a)) a 8 = v
Proof
  rpt gen_tac >>
  `(8:num) = SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC 0)))))))` by DECIDE_TAC >>
  pop_assum SUBST1_TAC >> rewrite_tac[load_le_def] >> simp[byte_of_def] >>
  blastLib.BBLAST_TAC
QED

(* load_le reads the same word from two byte functions that agree over its range. (As in vmStepScript; reproved here so
   the bridge depends only on machineTheory and HOL.) *)
Theorem load_le_cong:
  !n f g a b. (!k. k < n ==> f (b + k) = g (a + k)) ==> load_le f b n = load_le g a n
Proof
  Induct >> rw[load_le_def] >>
  `f b = g a` by (qpat_x_assum `!k. k < SUC n ==> _` (qspec_then `0` mp_tac) >> simp[]) >> simp[] >>
  qpat_x_assum `!f g a b. _` (qspecl_then [`f`, `g`, `a + 1`, `b + 1`] mp_tac) >>
  impl_tac >- (rw[] >> qpat_x_assum `!k. k < SUC n ==> _` (qspec_then `k + 1` mp_tac) >> simp[]) >> simp[]
QED

Theorem load_le_mem_write_same:
  !m a v. load_le (mem_write m a 8 v) a 8 = v
Proof
  rw[] >>
  `load_le (mem_write m a 8 v) a 8 = load_le (\x. byte_of v (x - a)) a 8`
    by (irule load_le_cong >> rw[mem_write_def]) >>
  rw[load_le_byte_of8]
QED

(* ---- write_slots frame: it writes only its own address range ---- *)

Theorem write_slots_below:
  !slots base m x. x < base ==> write_slots base slots m x = m x
Proof
  Induct >> simp[write_slots_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `h` >> fs[write_slots_def] >> simp[mem_write_def]
QED

Theorem write_slots_above:
  !slots base m x. base + 8 * LENGTH slots <= x ==> write_slots base slots m x = m x
Proof
  Induct >> simp[write_slots_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `h` >> fs[write_slots_def, MULT_SUC] >> simp[mem_write_def]
QED

(* ---- The read-back ---- *)

(* A constrained slot, once materialised, reads back as its value: slot i lands at base + 8*i and survives, because
   every later write is at a strictly higher 8-aligned address and every earlier write at a strictly lower one. *)
Theorem write_slots_read:
  !slots base m i w. i < LENGTH slots /\ EL i slots = SOME w ==>
    load_le (write_slots base slots m) (base + 8 * i) 8 = w
Proof
  Induct >> rw[] >> Cases_on `i` >> gvs[] >| [
    (* i = 0: the head slot, written last among the writes at or below base + 8, is read back whole *)
    (rw[write_slots_def] >>
     `load_le (write_slots (base + 8) slots (mem_write m base 8 w)) base 8 =
        load_le (mem_write m base 8 w) base 8`
        by (irule load_le_cong >> rw[] >> irule write_slots_below >> simp[]) >>
     simp[load_le_mem_write_same]),
    (* i = SUC n: slot n+1 of the tail, at (base + 8) + 8 * n *)
    (Cases_on `h` >> fs[write_slots_def] >>
     `base + 8 * SUC n = (base + 8) + 8 * n` by DECIDE_TAC >> pop_assum SUBST1_TAC >>
     first_x_assum irule >> simp[]) ]
QED

Theorem heap_repr_write_heap:
  !base heap m. heap_repr base heap (write_heap base heap m)
Proof
  rw[heap_repr_def, write_heap_def] >> irule write_slots_read >> simp[]
QED

(* The read-off used downstream: a constrained slot of a materialised heap reads back as its value. *)
Theorem write_heap_read:
  !base heap m i w. i < LENGTH (heap_slots base heap heap) /\ EL i (heap_slots base heap heap) = SOME w ==>
    load_le (write_heap base heap m) (base + 8 * i) 8 = w
Proof
  rw[write_heap_def] >> irule write_slots_read >> simp[]
QED

(* ---- Frame: a materialised heap touches only its own byte range ---- *)

(* write_heap changes no byte below base or at/above base + 8*heap_len. So a collection, which rewrites the gc node's
   bytes, leaves every byte of every other node — and everything the machine's sandbox theorems range over — exactly as
   it was. The overlay lives strictly inside its node. *)
Theorem write_heap_frame:
  !base heap m x. x < base \/ base + 8 * heap_len heap <= x ==> write_heap base heap m x = m x
Proof
  rw[write_heap_def]
  >- (irule write_slots_below >> simp[])
  >- (irule write_slots_above >> simp[LENGTH_heap_slots])
QED

(* When the gc node is wide enough for the heap, the whole materialised region sits inside the node's byte range, hence
   inside the machine's block [0, mem_size). Ties the overlay to the proven node partition (memNodeScript). *)
Theorem write_heap_in_gc:
  layout_wf l /\ l.msize = p.mem_size /\ 8 * heap_len heap <= node_size l NGc /\
  x < 8 * heap_len heap ==>
  in_node l NGc (node_lo l NGc + x) /\ node_lo l NGc + x < p.mem_size
Proof
  rw[in_node_def, node_size_def, node_lo_def, node_hi_def, node_range_def, layout_wf_def] >> decide_tac
QED

(* ---- Locating an object's slots ---- *)

(* An object found at word-offset a occupies slots [a, a + LENGTH fs + 4): its header word w0 at slot a, its three
   bookkeeping words at a+1..a+3, and its k-th field word at slot a + 4 + k. This is the structural fact that turns a
   heap_lookup on the abstract heap into concrete byte reads. *)
Theorem heap_slots_obj:
  !heap a fs hdr base H. heap_lookup a heap = SOME (Obj fs hdr) ==>
    EL a (heap_slots base H heap) = SOME hdr /\
    (!k. k < LENGTH fs ==> EL (a + 4 + k) (heap_slots base H heap) = SOME (field_word base H (EL k fs))) /\
    a + 4 + LENGTH fs <= LENGTH (heap_slots base H heap)
Proof
  rw[] >> imp_res_tac heap_lookup_SPLIT >>
  gvs[heap_slots_APPEND, heap_slots_def, cell_slots_def, LENGTH_heap_slots] >>
  TRY (fs[heap_len_APPEND, heap_len_CONS, cell_words_def] >> NO_TAC) >>
  simp[EL_APPEND_EQN, LENGTH_heap_slots] >>
  TRY (`k + 4 = SUC (SUC (SUC (SUC k)))` by decide_tac) >>
  simp[EL_MAP, EL_APPEND_EQN]
QED

(* ---- THE CAPSTONE: collect_related carried to the flat mem ---- *)

(* After a collection, materialise the collected heap into the gc node's bytes. Then for every object that was reachable
   before, reading the bytes at its forwarded address gives its header word w0 unchanged and, field by field, the
   forwarded field values: a Ptr read back as the payload-address+generation pointer to its relocated pointee, a Word
   unchanged. So a correct program, dereferencing the rewritten pointer and reading the object's words straight out of
   `mem`, observes exactly the abstract collect_related image — the collection is invisible at the byte level, not only
   in the abstract heap. (The three bookkeeping header words w1/w2/w3 are unconstrained and carry no graph edge, so the
   capstone makes no claim about them, by design — see cell_slots.) *)
Theorem collect_bridge_related:
  roots_ok roots heap /\ heap_ok heap limit /\ collect roots heap = (roots', heap', f) /\
  reachable roots heap a /\ heap_lookup a heap = SOME (Obj fs hdr) ==>
    load_le (write_heap base heap' m) (base + 8 * f a) 8 = hdr /\
    (!k. k < LENGTH fs ==>
       load_le (write_heap base heap' m) (base + 8 * (f a + 4 + k)) 8 =
         field_word base heap' (relocate_field f (EL k fs)))
Proof
  rpt gen_tac >> strip_tac >>
  `heap_lookup (f a) heap' = SOME (Obj (MAP (relocate_field f) fs) hdr)`
     by (drule_all collect_related >> rw[] >> first_x_assum irule >> metis_tac[]) >>
  drule heap_slots_obj >> disch_then (qspecl_then [`base`, `heap'`] strip_assume_tac) >>
  conj_tac
  >- (irule write_heap_read >> simp[])
  >- (gen_tac >> strip_tac >> irule write_heap_read >> conj_tac
      >- (`LENGTH (MAP (relocate_field f) fs) = LENGTH fs` by simp[] >> fs[])
      >- (first_x_assum (qspec_then `k` mp_tac) >> simp[EL_MAP]))
QED

(* ---- No cheat and no oracle ---- *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("LENGTH_cell_slots", LENGTH_cell_slots), ("heap_slots_APPEND", heap_slots_APPEND),
           ("LENGTH_heap_slots", LENGTH_heap_slots), ("load_le_byte_of8", load_le_byte_of8),
           ("load_le_cong", load_le_cong), ("load_le_mem_write_same", load_le_mem_write_same),
           ("write_slots_below", write_slots_below), ("write_slots_above", write_slots_above),
           ("write_slots_read", write_slots_read), ("heap_repr_write_heap", heap_repr_write_heap),
           ("write_heap_read", write_heap_read),
           ("write_heap_frame", write_heap_frame), ("write_heap_in_gc", write_heap_in_gc),
           ("heap_slots_obj", heap_slots_obj), ("collect_bridge_related", collect_bridge_related),
           ("ptr_word_live_not_sentinel_aux", ptr_word_live_not_sentinel_aux),
           ("field_word_Ptr_live_not_sentinel", field_word_Ptr_live_not_sentinel)];
