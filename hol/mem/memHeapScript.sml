(* The abstract heap of Fahr's memory model, for HOL4.

   Companion to docs/design/memory-model.md. The representation is ported from CakeML's own HOL4-verified collector
   (compiler/backend/gc/gc_sharedScript.sml, Myreen et al.): a heap is a list of cells, a cell is free space or an
   object, and an object's fields are each a pointer or a plain word. The pointer/word tag in the field IS the precise
   pointer map that frc emits; it is what makes the collector's forwarding provable. CakeML's collector is two-space
   copying and ours is one-space sliding, but these invariants — heap well-formedness, reachability, pointer forwarding
   — are the same, so the shape is reused rather than reinvented.

   This theory is the abstract level only: it does not touch the machine's flat mem. Laying an abstract heap into a
   node's bytes is a later layer (the byte bridge of memory-model.md). *)
Theory memHeap
Ancestors
  list rich_list arithmetic pred_set relation
Libs
  listLib

(* ---- The representation ---- *)

(* A field of an object: a pointer to the word-offset of another object, or a plain non-pointer word. *)
Datatype: field = Ptr num | Word 'w
End

(* A cell: n words of free space, or an object with its fields and its one semantic header word `hdr` — the generation,
   flags and size word (frc's w0). *)
Datatype: cell = Free num | Obj (('w field) list) 'w
End

(* The word size of a cell. An object's serialised block is a four-word header (w0 = the semantic `hdr`, then three
   bridge-level words w1/w2/w3 carrying count/type_id and arena links) followed by the field payload, so an object of
   LENGTH fs fields occupies LENGTH fs + 4 words. The extra three header words are not part of the abstract object — the
   byte bridge supplies them and preserves them verbatim — but the word count must account for them so the abstract
   word-offsets line up with the concrete layout. *)
Definition cell_words_def:
  cell_words (Free n) = n /\
  cell_words (Obj fs hdr) = LENGTH fs + 4
End

(* The total size of a heap, in words. *)
Definition heap_len_def:
  heap_len heap = SUM (MAP cell_words heap)
End

(* Look up the cell that starts exactly at word-offset a; NONE if a falls inside a cell or past the end. Recurses on the
   list, so it terminates whatever the sizes. (CakeML's heap_lookup.) *)
Definition heap_lookup_def:
  heap_lookup a [] = NONE /\
  heap_lookup a (c::cs) =
    (if a = 0 then SOME c
     else if a < cell_words c then NONE
     else heap_lookup (a - cell_words c) cs)
End

Definition is_obj_def:
  is_obj x <=> ?fs hdr. x = SOME (Obj fs hdr)
End

Definition is_free_def:
  is_free x <=> ?n. x = SOME (Free n)
End

(* ---- Well-formedness ---- *)

(* Every cell has a positive size. An object always does (a header word); a free cell of zero size would be a
   degenerate hole with no address of its own, so a well-formed heap carries none — empty free space is just the
   absence of a free cell. This is what CakeML gets for free from el_length = l + 1; we state it. *)
Definition cells_pos_def:
  cells_pos heap <=> EVERY (\c. 0 < cell_words c) heap
End

(* The heap fills its node, has only positive cells, and every pointer in every object points at the start of some
   object. *)
Definition heap_ok_def:
  heap_ok heap limit <=>
    heap_len heap = limit /\ cells_pos heap /\
    (!fs hdr a. MEM (Obj fs hdr) heap /\ MEM (Ptr a) fs ==> is_obj (heap_lookup a heap))
End

(* The roots — the pointers held outside the heap: the imaginary-stack frames and the globals — all point at objects. *)
Definition roots_ok_def:
  roots_ok roots heap <=>
    !a. MEM (Ptr a) roots ==> is_obj (heap_lookup a heap)
End

(* ---- Reachability ---- *)

(* The points-to edge: object at a has a pointer field to b. *)
Definition heap_edge_def:
  heap_edge heap a b <=> ?fs hdr. heap_lookup a heap = SOME (Obj fs hdr) /\ MEM (Ptr b) fs
End

(* y is reachable when some root reaches it through the reflexive-transitive closure of the edge. (CakeML's
   reachable_addresses.) An object is live iff reachable, garbage otherwise. *)
Definition reachable_def:
  reachable roots heap y <=> ?a. MEM (Ptr a) roots /\ RTC (heap_edge heap) a y
End

Definition live_set_def:
  live_set roots heap = { a | reachable roots heap a }
End

(* ---- Structural lemmas (ported from gc_shared) ---- *)

Theorem heap_len_NIL[simp]:
  heap_len [] = 0
Proof
  rw[heap_len_def]
QED

Theorem heap_len_CONS:
  heap_len (c::cs) = cell_words c + heap_len cs
Proof
  rw[heap_len_def]
QED

Theorem heap_len_APPEND:
  heap_len (xs ++ ys) = heap_len xs + heap_len ys
Proof
  rw[heap_len_def, SUM_APPEND]
QED

Theorem cell_words_pos_obj:
  !fs hdr. 0 < cell_words (Obj fs hdr)
Proof
  rw[cell_words_def]
QED

Theorem heap_lookup_NIL[simp]:
  heap_lookup a [] = NONE
Proof
  rw[heap_lookup_def]
QED

(* A found cell splits the heap around it, and its offset is the length of the part before it. *)
Theorem heap_lookup_SPLIT:
  !heap a c. heap_lookup a heap = SOME c ==> ?h1 h2. heap = h1 ++ c::h2 /\ a = heap_len h1
Proof
  Induct >> rw[heap_lookup_def]
  >- (qexistsl_tac [`[]`, `heap`] >> rw[]) >>
  first_x_assum drule >> rw[] >>
  qexistsl_tac [`h::h1`, `h2`] >> rw[heap_len_CONS]
QED

(* A found cell starts before the end of the heap (the cell itself has positive size). *)
Theorem heap_lookup_LESS:
  !heap a c. cells_pos heap /\ heap_lookup a heap = SOME c ==> a < heap_len heap
Proof
  rw[] >> imp_res_tac heap_lookup_SPLIT >>
  gvs[heap_len_APPEND, heap_len_CONS, cells_pos_def] >>
  `0 < cell_words c` by (fs[EVERY_MEM] >> first_x_assum irule >> simp[]) >> decide_tac
QED

(* The reverse: a cell placed at the length of the prefix is found at that offset, when the prefix has no zero-size
   cell (objects always have positive size; free cells of positive size are the well-formed ones). *)
Theorem heap_lookup_PREFIX:
  !h1 c h2. EVERY (\c. 0 < cell_words c) h1 ==> heap_lookup (heap_len h1) (h1 ++ c::h2) = SOME c
Proof
  Induct >> rw[heap_lookup_def, heap_len_CONS] >> fs[] >> rw[heap_lookup_def]
QED

Theorem is_obj_SOME:
  is_obj (SOME c) <=> ?fs hdr. c = Obj fs hdr
Proof
  rw[is_obj_def]
QED

(* A reachable address is reached in the obvious base/step way: every root is reachable, and an edge extends it. *)
Theorem reachable_roots:
  MEM (Ptr a) roots ==> reachable roots heap a
Proof
  rw[reachable_def] >> qexists_tac `a` >> rw[]
QED

Theorem reachable_edge:
  reachable roots heap a /\ heap_edge heap a b ==> reachable roots heap b
Proof
  rw[reachable_def] >> qexists_tac `a'` >> rw[] >>
  `RTC (heap_edge heap) a b` by metis_tac[RTC_SINGLE] >>
  metis_tac[RTC_RTC]
QED

(* heap_ok makes every pointer field land on an object, so every heap edge from a live object is to an object. *)
Theorem heap_edge_is_obj:
  heap_ok heap limit /\ heap_edge heap a b ==> is_obj (heap_lookup b heap)
Proof
  rw[heap_ok_def, heap_edge_def] >>
  `MEM (Obj fs hdr) heap` by (imp_res_tac heap_lookup_SPLIT >> gvs[MEM_APPEND]) >>
  metis_tac[]
QED

(* So from a root that lands on an object, every reachable address lands on an object: nothing live dangles. *)
Theorem reachable_is_obj:
  heap_ok heap limit /\ roots_ok roots heap /\ reachable roots heap y ==> is_obj (heap_lookup y heap)
Proof
  rw[reachable_def] >>
  `!x y. RTC (heap_edge heap) x y ==> is_obj (heap_lookup x heap) ==> is_obj (heap_lookup y heap)`
    by (ho_match_mp_tac RTC_INDUCT >> rw[] >> metis_tac[heap_edge_is_obj]) >>
  `is_obj (heap_lookup a heap)` by (fs[roots_ok_def] >> metis_tac[]) >>
  metis_tac[]
QED

(* ---- No cheat and no oracle ---- *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("heap_len_APPEND", heap_len_APPEND), ("heap_lookup_LESS", heap_lookup_LESS),
           ("heap_lookup_SPLIT", heap_lookup_SPLIT), ("heap_lookup_PREFIX", heap_lookup_PREFIX),
           ("reachable_roots", reachable_roots), ("reachable_edge", reachable_edge),
           ("heap_edge_is_obj", heap_edge_is_obj), ("reachable_is_obj", reachable_is_obj)];
