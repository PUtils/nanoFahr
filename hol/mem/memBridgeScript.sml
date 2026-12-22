(* The byte bridge of Fahr's memory model, for HOL4.

   Companion to docs/design/memory-model.md (Layer 5, "the byte bridge"). This is the seam between the abstract heap of
   memHeapScript — a list of cells, each object a list of Ptr/Word fields and a header — and nanoFahr's flat
   `mem : num -> word8`. It reuses machineScript's own memory primitives, `load_le` and `mem_write`, and the machine's
   little-endian, 8-byte-per-word layout; it introduces NO second memory model and re-axiomatises nothing.

   An abstract word-offset a into a node maps to the byte address base + 8*a, where base is the node's low byte. Each
   field and header serialises to one 64-bit word: a plain Word keeps its value, a Ptr carries its (forwarded)
   word-offset. Free space serialises to don't-care bytes.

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

(* ---- Serialising a cell to 64-bit words ---- *)

(* A field's machine word: a plain word keeps its value; a pointer carries its word-offset. (The forwarding map has
   already rewritten Ptr offsets before serialisation, so n2w of the offset is exactly the stored pointer.) *)
Definition field_word_def:
  field_word (Word w) = w /\
  field_word (Ptr a) = n2w a
End

(* A cell's slots: an object is its field words then its header word; free space is that many don't-care slots. A slot
   is SOME w for a constrained word and NONE for a free, unconstrained one. *)
Definition cell_slots_def:
  cell_slots (Obj fs hdr) = MAP (\fld. SOME (field_word fld)) fs ++ [SOME hdr] /\
  cell_slots (Free n) = REPLICATE n NONE
End

Definition heap_slots_def:
  heap_slots [] = [] /\
  heap_slots (c::cs) = cell_slots c ++ heap_slots cs
End

(* The representation relation: for every constrained slot i, the little-endian word at base + 8*i is its value. Free
   slots constrain nothing; bytes outside the slots are unconstrained. *)
Definition heap_repr_def:
  heap_repr base heap mem <=>
    !i w. i < LENGTH (heap_slots heap) /\ EL i (heap_slots heap) = SOME w ==>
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
  write_heap base heap m = write_slots base (heap_slots heap) m
End

(* ---- Lengths ---- *)

Theorem LENGTH_cell_slots:
  !c. LENGTH (cell_slots c) = cell_words c
Proof
  Cases >> rw[cell_slots_def, cell_words_def]
QED

Theorem heap_slots_APPEND:
  !xs ys. heap_slots (xs ++ ys) = heap_slots xs ++ heap_slots ys
Proof
  Induct >> rw[heap_slots_def]
QED

Theorem LENGTH_heap_slots:
  !heap. LENGTH (heap_slots heap) = heap_len heap
Proof
  Induct >> rw[heap_slots_def, heap_len_CONS, LENGTH_cell_slots]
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
  !base heap m i w. i < LENGTH (heap_slots heap) /\ EL i (heap_slots heap) = SOME w ==>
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

(* An object found at word-offset a occupies slots [a, a + LENGTH fs]: its k-th field word at a+k, its header at
   a + LENGTH fs, and it ends before the heap's last slot. This is the structural fact that turns a heap_lookup on the
   abstract heap into concrete byte reads. *)
Theorem heap_slots_obj:
  !heap a fs hdr. heap_lookup a heap = SOME (Obj fs hdr) ==>
    (!k. k < LENGTH fs ==> EL (a + k) (heap_slots heap) = SOME (field_word (EL k fs))) /\
    EL (a + LENGTH fs) (heap_slots heap) = SOME hdr /\
    a + LENGTH fs < LENGTH (heap_slots heap)
Proof
  rw[] >> imp_res_tac heap_lookup_SPLIT >>
  gvs[heap_slots_APPEND, heap_slots_def, cell_slots_def, LENGTH_heap_slots]
  >- simp[EL_APPEND_EQN, LENGTH_heap_slots, EL_MAP]
  >- simp[EL_APPEND_EQN, LENGTH_heap_slots]
  >- simp[heap_len_APPEND, heap_len_CONS, cell_words_def, LENGTH_heap_slots]
QED

(* ---- THE CAPSTONE: collect_related carried to the flat mem ---- *)

(* After a collection, materialise the collected heap into the gc node's bytes. Then for every object that was reachable
   before, reading the bytes at its forwarded address gives, field by field, the forwarded field values (a Ptr read back
   as n2w of its forwarded offset, a Word unchanged) and the header unchanged. So a correct program, dereferencing the
   rewritten pointer and reading the object's words straight out of `mem`, observes exactly the abstract collect_related
   image — the collection is invisible at the byte level, not only in the abstract heap. *)
Theorem collect_bridge_related:
  roots_ok roots heap /\ heap_ok heap limit /\ collect roots heap = (roots', heap', f) /\
  reachable roots heap a /\ heap_lookup a heap = SOME (Obj fs hdr) ==>
    (!k. k < LENGTH fs ==>
       load_le (write_heap base heap' m) (base + 8 * (f a + k)) 8 = field_word (relocate_field f (EL k fs))) /\
    load_le (write_heap base heap' m) (base + 8 * (f a + LENGTH fs)) 8 = hdr
Proof
  rpt gen_tac >> strip_tac >>
  `heap_lookup (f a) heap' = SOME (Obj (MAP (relocate_field f) fs) hdr)`
     by (drule_all collect_related >> rw[] >> first_x_assum irule >> metis_tac[]) >>
  drule heap_slots_obj >> strip_tac >> conj_tac
  >- (rw[] >>
      `k < LENGTH (MAP (relocate_field f) fs)` by simp[] >>
      `EL (f a + k) (heap_slots heap') = SOME (field_word (EL k (MAP (relocate_field f) fs)))` by metis_tac[] >>
      `f a + k < LENGTH (heap_slots heap')` by
         (`f a + LENGTH (MAP (relocate_field f) fs) < LENGTH (heap_slots heap')` by metis_tac[] >> fs[]) >>
      irule write_heap_read >> fs[EL_MAP])
  >- (`EL (f a + LENGTH (MAP (relocate_field f) fs)) (heap_slots heap') = SOME hdr` by metis_tac[] >>
      `f a + LENGTH (MAP (relocate_field f) fs) < LENGTH (heap_slots heap')` by metis_tac[] >>
      `LENGTH (MAP (relocate_field f) fs) = LENGTH fs` by simp[] >>
      irule write_heap_read >> fs[])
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
           ("heap_slots_obj", heap_slots_obj), ("collect_bridge_related", collect_bridge_related)];
