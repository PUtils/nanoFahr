(* The sliding mark-compact collector of Fahr's memory model, for HOL4 — WORK IN PROGRESS.

   Companion to docs/design/memory-model.md. This is Layer D: a one-space, non-copying, sliding (Lisp2-style)
   mark-compact collector on the abstract heap of memHeapScript. Compaction IS defrag(). It is the analog of CakeML's
   copying_gcScript.full_gc_related, but sliding (the forwarding map is monotonic) rather than copying to a fresh
   semispace.

   This file currently carries the DEFINITIONS and the first foundational lemmas; the main theorems — invariant
   preservation, GC soundness (FDOM = reachable), the crux collect_related (pointer rewriting across a move is
   value- and reference-preserving), and the fragmentation metric — are stated in memory-model.md and being proved.
   Everything present is tag-clean. *)
Theory memCompact
Ancestors
  list rich_list arithmetic combin memHeap
Libs
  listLib

(* ---- Rewriting pointers through a forwarding map ---- *)

Definition relocate_field_def:
  relocate_field f (Ptr a) = Ptr (f a) /\
  relocate_field f (Word w) = Word w
End

Definition relocate_def:
  relocate f (Obj fs hdr) = Obj (MAP (relocate_field f) fs) hdr /\
  relocate f (Free n) = Free n
End

(* ---- The forwarding map ---- *)

(* A left-to-right walk that maps each old cell-offset to its new offset. The new offset advances only over live
   cells, so live objects slide down past the garbage before them, keeping their order — the sliding property. *)
Definition fwd_walk_def:
  fwd_walk live newoff off [] = (\a. 0n) /\
  fwd_walk live newoff off (c::cs) =
    (off =+ newoff)
      (fwd_walk live (newoff + (if live off then cell_words c else 0)) (off + cell_words c) cs)
End

Definition fwd_def:
  fwd live heap = fwd_walk live 0 0 heap
End

(* The number of words the live cells of a heap suffix occupy — the amount the new offset advances across it. The
   forwarding map's accumulation equals this, and so does the length of the compacted cells. *)
Definition live_words_def:
  live_words live off [] = 0 /\
  live_words live off (c::cs) =
    (if live off then cell_words c else 0) + live_words live (off + cell_words c) cs
End

(* ---- The compacted heap ---- *)

(* The live cells, in their original order, each with its pointer fields rewritten through f. *)
Definition compact_cells_def:
  compact_cells f live off [] = [] /\
  compact_cells f live off (c::cs) =
    (if live off then relocate f c :: compact_cells f live (off + cell_words c) cs
     else compact_cells f live (off + cell_words c) cs)
End

(* The collector: rewrite the roots and the live objects through the forwarding map, then one Free cell for all the
   reclaimed space (omitted when nothing was reclaimed, so no degenerate zero-size cell appears). *)
Definition collect_def:
  collect roots heap =
    let live = (\a. reachable roots heap a) ;
        f = fwd live heap ;
        heap1 = compact_cells f live 0 heap ;
        reclaimed = heap_len heap - heap_len heap1
    in (MAP (relocate_field f) roots,
        (if reclaimed = 0 then heap1 else heap1 ++ [Free reclaimed]),
        f)
End

(* ---- Fragmentation metric (program-visible API) ---- *)

(* The sizes of the free cells, and their count. The metric 1 - largest_free/total_free is reported as a scaled
   integer (per-mille) internally; the Fahr-surface value's type is the owner's call. 0 when free space is one block. *)
Definition free_sizes_def:
  free_sizes [] = [] /\
  free_sizes (Free n :: cs) = n :: free_sizes cs /\
  free_sizes (Obj fs hdr :: cs) = free_sizes cs
End

Definition total_free_def:
  total_free heap = SUM (free_sizes heap)
End

Definition largest_free_def:
  largest_free heap = FOLDR MAX 0 (free_sizes heap)
End

Definition frag_permille_def:
  frag_permille heap =
    if total_free heap = 0 then 0
    else 1000 - (1000 * largest_free heap) DIV total_free heap
End

(* ---- Foundational lemmas (more underway) ---- *)

Theorem relocate_field_word[simp]:
  relocate_field f (Word w) = Word w
Proof
  rw[relocate_field_def]
QED

Theorem relocate_free[simp]:
  relocate f (Free n) = Free n
Proof
  rw[relocate_def]
QED

(* Relocating a cell does not change its size: the compacted object occupies as many words as the original. This is
   what lets the forwarding offsets line up, and is the first step toward the crux. *)
Theorem relocate_cell_words:
  cell_words (relocate f c) = cell_words c
Proof
  Cases_on `c` >> rw[relocate_def, cell_words_def]
QED

(* The reclaimed space is non-negative and the compacted cells never exceed the original heap. *)
Theorem compact_cells_len_LE:
  !heap f live off. heap_len (compact_cells f live off heap) <= heap_len heap
Proof
  Induct >> rw[compact_cells_def, heap_len_CONS, relocate_cell_words] >>
  first_x_assum (qspecl_then [`f`, `live`, `off + cell_words h`] mp_tac) >> decide_tac
QED

(* The forwarding map is the identity on the very first offset of a live-prefixed heap, and in general advances
   monotonically — the sliding property. (Monotonicity theorem being proved.) *)
Theorem fwd_walk_zero:
  fwd_walk live newoff off (c::cs) off = newoff
Proof
  rw[fwd_walk_def, APPLY_UPDATE_THM]
QED

(* Compaction distributes over a heap split. *)
Theorem compact_cells_APPEND:
  !h1 f live off rest.
    compact_cells f live off (h1 ++ rest) =
    compact_cells f live off h1 ++ compact_cells f live (off + heap_len h1) rest
Proof
  Induct >> rw[compact_cells_def, heap_len_CONS] >>
  first_x_assum (qspecl_then [`f`, `live`, `off + cell_words h`, `rest`] mp_tac) >> simp[]
QED

(* The compacted cells occupy exactly the live words — relocation preserves each cell's size. *)
Theorem compact_cells_heap_len:
  !cs f live off. heap_len (compact_cells f live off cs) = live_words live off cs
Proof
  Induct >> rw[compact_cells_def, heap_len_CONS, live_words_def, relocate_cell_words] >>
  first_x_assum (qspecl_then [`f`, `live`, `off + cell_words h`] mp_tac) >> simp[]
QED

(* Compacted cells are all positive-sized when the originals are: relocation keeps objects objects. *)
Theorem compact_cells_pos:
  !cs f live off. cells_pos cs ==> EVERY (\c. 0 < cell_words c) (compact_cells f live off cs)
Proof
  Induct >> rw[compact_cells_def, cells_pos_def, relocate_cell_words] >>
  first_x_assum irule >> fs[cells_pos_def]
QED

(* The forwarding map at a cell-start is the base new-offset plus the live words before it — i.e. the compacted
   address of that cell. This ties fwd_walk to the compacted layout, and needs the prefix to be positive-sized. *)
Theorem fwd_walk_split:
  !h1 live newoff off c cs.
    EVERY (\x. 0 < cell_words x) h1 ==>
    fwd_walk live newoff off (h1 ++ c::cs) (off + heap_len h1) = newoff + live_words live off h1
Proof
  Induct >> rw[fwd_walk_def, APPLY_UPDATE_THM, heap_len_CONS, live_words_def] >>
  `off + (cell_words h + heap_len h1) <> off` by decide_tac >> simp[] >>
  first_x_assum (qspecl_then
    [`live`, `newoff + (if live off then cell_words h else 0)`, `off + cell_words h`, `c`, `cs`] mp_tac) >>
  simp[] >> disch_then kall_tac >>
  `off + cell_words h + heap_len h1 = off + (cell_words h + heap_len h1)` by decide_tac >> simp[]
QED

(* ---- The crux backbone ---- *)

(* A live object is found, relocated, at its forwarded address in the compacted heap. This is the heart of
   pointer-rewriting-across-a-move: the object has physically slid to fwd(a), its fields rewritten through fwd,
   and heap_lookup confirms it is there. Reachability preservation and heap_ok then assemble collect_related. *)
Theorem compact_lookup_live:
  cells_pos heap /\ heap_lookup a heap = SOME (Obj fs hdr) /\ live a ==>
  heap_lookup (fwd live heap a) (compact_cells f live 0 heap) = SOME (relocate f (Obj fs hdr))
Proof
  rw[] >> imp_res_tac heap_lookup_SPLIT >>
  qpat_x_assum `heap = _` SUBST_ALL_TAC >> qpat_x_assum `a = _` SUBST_ALL_TAC >>
  `EVERY (\x. 0 < cell_words x) h1` by fs[cells_pos_def] >>
  `fwd live (h1 ++ Obj fs hdr::h2) (heap_len h1) = heap_len (compact_cells f live 0 h1)` by
    (simp[fwd_def, compact_cells_heap_len] >>
     `fwd_walk live 0 0 (h1 ++ Obj fs hdr::h2) (0 + heap_len h1) = 0 + live_words live 0 h1`
       by (irule fwd_walk_split >> simp[]) >> fs[]) >>
  simp[compact_cells_APPEND] >>
  `compact_cells f live (heap_len h1) (Obj fs hdr::h2) =
     relocate f (Obj fs hdr) :: compact_cells f live (heap_len h1 + cell_words (Obj fs hdr)) h2`
     by (simp[Once compact_cells_def] >> fs[]) >>
  simp[] >> irule heap_lookup_PREFIX >> simp[compact_cells_pos, cells_pos_def]
QED

(* A lookup below a heap's length is unaffected by anything appended after it — so the reclaimed Free tail the
   collector appends does not disturb any live object's address. *)
Theorem heap_lookup_APPEND_left:
  !h1 a h2. a < heap_len h1 ==> heap_lookup a (h1 ++ h2) = heap_lookup a h1
Proof
  Induct >> rw[heap_lookup_def, heap_len_CONS] >> fs[] >> first_x_assum irule >> decide_tac
QED

(* ---- collect_related: the crux ---- *)

(* THE CRUX. For every reachable object, its collected image is the same object with every pointer field rewritten
   through the forwarding map and every plain word unchanged, found at its forwarded address. The roots are rewritten
   the same way. So the object graph a correct program sees is identical before and after a collection: pointer
   rewriting across the move is value- and reference-preserving, with none missed and none wrong. This covers the
   roots, the imaginary-stack frames, and the cross-node pointers (stack->gc, ngc->gc), all of which are in `roots`;
   an omitted cross-node pointer would fail roots_ok rather than silently dangle. *)
Theorem collect_related:
  roots_ok roots heap /\ heap_ok heap limit /\ collect roots heap = (roots', heap', f) ==>
  roots' = MAP (relocate_field f) roots /\
  !a fs hdr. reachable roots heap a /\ heap_lookup a heap = SOME (Obj fs hdr) ==>
    heap_lookup (f a) heap' = SOME (Obj (MAP (relocate_field f) fs) hdr)
Proof
  rw[collect_def] >>
  `cells_pos heap` by fs[heap_ok_def] >>
  qabbrev_tac `L = (\a. reachable roots heap a)` >>
  `heap_lookup (fwd L heap a) (compact_cells (fwd L heap) L 0 heap) = SOME (relocate (fwd L heap) (Obj fs hdr))`
     by (irule compact_lookup_live >> fs[Abbr`L`]) >>
  `cells_pos (compact_cells (fwd L heap) L 0 heap)` by (simp[cells_pos_def] >> irule compact_cells_pos >> fs[]) >>
  `fwd L heap a < heap_len (compact_cells (fwd L heap) L 0 heap)` by metis_tac[heap_lookup_LESS] >>
  fs[relocate_def, heap_lookup_APPEND_left]
QED

(* ---- Invariant preservation: collect_heap_ok ---- *)

(* Relocating a cell yields an object exactly when the cell was an object with the same header; its fields are the
   originals rewritten through f. The reverse direction of relocate, used to reflect a compacted object back to its
   live original. *)
Theorem relocate_eq_Obj:
  relocate f c = Obj gs ghdr <=> ?fso. c = Obj fso ghdr /\ gs = MAP (relocate_field f) fso
Proof
  Cases_on `c` >> rw[relocate_def] >> metis_tac[]
QED

(* A pointer in a rewritten field list comes from a pointer in the original: relocate_field turns Ptr a2 into
   Ptr (f a2) and leaves words alone, so every Ptr b in the image is the forward of some original Ptr a2. *)
Theorem MEM_Ptr_MAP_relocate_field:
  !fso f b. MEM (Ptr b) (MAP (relocate_field f) fso) ==> ?a2. MEM (Ptr a2) fso /\ b = f a2
Proof
  Induct >> rw[] >> fs[]
  >- (Cases_on `h` >> fs[relocate_field_def] >> metis_tac[]) >>
  first_x_assum drule >> rw[] >> metis_tac[]
QED

(* Every cell of the compacted heap is the relocation of a live original, found in the source heap. The completeness
   companion to compact_lookup_live: nothing appears in the output that was not a live input. *)
Theorem compact_cells_MEM:
  !cs f live off x. cells_pos cs /\ MEM x (compact_cells f live off cs) ==>
    ?a c. heap_lookup a cs = SOME c /\ live (off + a) /\ x = relocate f c
Proof
  Induct >> rw[compact_cells_def] >>
  `0 < cell_words h /\ cells_pos cs` by fs[cells_pos_def]
  >- (qexistsl_tac [`0`, `h`] >> fs[heap_lookup_def])
  >- (`?a c. heap_lookup a cs = SOME c /\ live (off + cell_words h + a) /\ x = relocate f c`
        by metis_tac[] >>
      `cell_words h + a <> 0 /\ ~(cell_words h + a < cell_words h) /\
       cell_words h + a - cell_words h = a /\ cell_words h + a + off = off + cell_words h + a`
        by decide_tac >>
      qexistsl_tac [`cell_words h + a`, `c`] >> fs[heap_lookup_def])
  >- (`?a c. heap_lookup a cs = SOME c /\ live (off + cell_words h + a) /\ x = relocate f c`
        by metis_tac[] >>
      `cell_words h + a <> 0 /\ ~(cell_words h + a < cell_words h) /\
       cell_words h + a - cell_words h = a /\ cell_words h + a + off = off + cell_words h + a`
        by decide_tac >>
      qexistsl_tac [`cell_words h + a`, `c`] >> fs[heap_lookup_def])
QED

(* A live object's compacted image is itself an object (the is_obj form of compact_lookup_live). *)
Theorem compact_lookup_is_obj:
  cells_pos heap /\ is_obj (heap_lookup a heap) /\ live a ==>
  is_obj (heap_lookup (fwd live heap a) (compact_cells f live 0 heap))
Proof
  rw[is_obj_def] >>
  `heap_lookup (fwd live heap a) (compact_cells f live 0 heap) = SOME (relocate f (Obj fs hdr))`
    by (irule compact_lookup_live >> fs[]) >>
  simp[relocate_def]
QED

(* The compacted live heap is pointer-closed: every pointer field of every object in it lands on an object. An object
   in the compacted heap is a relocated reachable object; its rewritten pointer Ptr (fwd .. a2) targets a2, which is
   reachable (one edge further) and so lands on a live object, whose own image sits at fwd .. a2. *)
Theorem compact_pointers_ok:
  roots_ok roots heap /\ heap_ok heap limit /\
  MEM (Obj gs ghdr) (compact_cells (fwd (\a. reachable roots heap a) heap)
                       (\a. reachable roots heap a) 0 heap) /\
  MEM (Ptr b) gs ==>
  is_obj (heap_lookup b
            (compact_cells (fwd (\a. reachable roots heap a) heap)
               (\a. reachable roots heap a) 0 heap))
Proof
  rw[] >>
  qabbrev_tac `L = (\a. reachable roots heap a)` >>
  `cells_pos heap` by fs[heap_ok_def] >>
  drule_then drule compact_cells_MEM >> rw[] >>
  `?fso. c = Obj fso ghdr /\ gs = MAP (relocate_field (fwd L heap)) fso`
     by metis_tac[relocate_eq_Obj] >>
  gvs[] >>
  drule MEM_Ptr_MAP_relocate_field >> rw[] >>
  `heap_edge heap a a2` by (rw[heap_edge_def] >> metis_tac[]) >>
  `reachable roots heap a2` by (irule reachable_edge >> fs[Abbr`L`] >> metis_tac[]) >>
  `is_obj (heap_lookup a2 heap)` by metis_tac[reachable_is_obj] >>
  `L a2` by simp[Abbr`L`] >>
  metis_tac[compact_lookup_is_obj]
QED

(* INVARIANT PRESERVATION. A collection takes a well-formed heap to a well-formed heap of the same size: the roots
   and every live object are rewritten consistently, the compacted part is pointer-closed (compact_pointers_ok), and
   the reclaimed space is a single positive Free cell, so the one-space heap still fills its node. A correct program
   can therefore collect repeatedly and the invariant the next collection relies on always holds. *)
Theorem collect_heap_ok:
  roots_ok roots heap /\ heap_ok heap limit /\ collect roots heap = (roots', heap', f) ==>
  heap_ok heap' limit
Proof
  rw[collect_def] >>
  qabbrev_tac `L = (\a. reachable roots heap a)` >>
  qabbrev_tac `h1 = compact_cells (fwd L heap) L 0 heap` >>
  `cells_pos heap` by fs[heap_ok_def] >>
  `cells_pos h1` by (simp[cells_pos_def, Abbr`h1`] >> irule compact_cells_pos >> fs[]) >>
  `heap_len h1 <= heap_len heap` by (simp[Abbr`h1`] >> irule compact_cells_len_LE) >>
  `heap_len heap = limit` by fs[heap_ok_def]
  >- (simp[heap_ok_def] >> rw[] >>
      fs[Abbr`h1`, Abbr`L`] >> irule compact_pointers_ok >> metis_tac[])
  >- (qabbrev_tac `R = heap_len heap - heap_len h1` >>
      `0 < R` by (simp[Abbr`R`] >> decide_tac) >>
      simp[heap_ok_def] >> rw[]
      >- (simp[heap_len_APPEND, heap_len_CONS, cell_words_def, Abbr`R`] >> decide_tac)
      >- fs[cells_pos_def, EVERY_APPEND, cell_words_def]
      >- (fs[MEM_APPEND] >>
          `is_obj (heap_lookup a h1)`
             by (fs[Abbr`h1`, Abbr`L`] >> irule compact_pointers_ok >> metis_tac[]) >>
          `a < heap_len h1` by (fs[is_obj_def] >> metis_tac[heap_lookup_LESS]) >>
          fs[heap_lookup_APPEND_left]))
QED

(* ---- GC soundness and the defragmentation payoff ---- *)

(* A looked-up cell is a member of the heap. *)
Theorem MEM_heap_lookup:
  !xs a c. heap_lookup a xs = SOME c ==> MEM c xs
Proof
  Induct >> rw[heap_lookup_def] >> metis_tac[]
QED

Theorem free_sizes_APPEND:
  !xs ys. free_sizes (xs ++ ys) = free_sizes xs ++ free_sizes ys
Proof
  Induct >> rw[free_sizes_def] >> Cases_on `h` >> fs[free_sizes_def]
QED

(* A heap of nothing but objects has no free cells. *)
Theorem free_sizes_NIL_obj:
  !xs. EVERY (\c. ?gs ghdr. c = Obj gs ghdr) xs ==> free_sizes xs = []
Proof
  Induct >> rw[free_sizes_def] >> fs[free_sizes_def] >> first_x_assum irule >> fs[]
QED

(* GC SOUNDNESS. Every object surviving a collection is a reachable (live) source object, header kept and fields
   rewritten through the forwarding map. So the collector retains only live data — no garbage is kept, and the space
   of every unreachable object is reclaimed. The companion of collect_related (which says every live object survives):
   together they are the two halves of a correct collection. *)
Theorem collect_sound:
  roots_ok roots heap /\ heap_ok heap limit /\ collect roots heap = (roots', heap', f) /\
  heap_lookup c heap' = SOME (Obj gs ghdr) ==>
  ?a fso. reachable roots heap a /\ heap_lookup a heap = SOME (Obj fso ghdr) /\
          gs = MAP (relocate_field f) fso
Proof
  rw[collect_def] >>
  qabbrev_tac `L = (\a. reachable roots heap a)` >>
  qabbrev_tac `h1 = compact_cells (fwd L heap) L 0 heap` >>
  `cells_pos heap` by fs[heap_ok_def] >>
  `MEM (Obj gs ghdr) h1` by (imp_res_tac MEM_heap_lookup >> fs[MEM_APPEND]) >>
  `?a cc. heap_lookup a heap = SOME cc /\ L (0 + a) /\ Obj gs ghdr = relocate (fwd L heap) cc`
     by (irule compact_cells_MEM >> fs[Abbr`h1`] >> metis_tac[]) >>
  `?fso. cc = Obj fso ghdr /\ gs = MAP (relocate_field (fwd L heap)) fso` by metis_tac[relocate_eq_Obj] >>
  qexistsl_tac [`a`, `fso`] >> fs[Abbr`L`]
QED

(* GC COMPLETENESS (the FDOM = reachable analog). The objects that survive a collection are EXACTLY the relocated
   reachable source objects: an object is a member of heap' iff some reachable source object relocates to it. The two
   directions are compact_lookup_live (every reachable object survives) and compact_cells_MEM (nothing survives that was
   not a reachable source). CakeML states this as FDOM f = reachable_addresses; our forwarding map is a total function,
   not a finite map, so there is no FDOM to equate — the faithful statement is this membership equivalence, which needs
   no injectivity of f and says precisely what CakeML's does: the live set kept is the reachable set, no more, no less. *)
Theorem collect_fdom_reachable:
  roots_ok roots heap /\ heap_ok heap limit /\ collect roots heap = (roots', heap', f) ==>
  (MEM (Obj gs ghdr) heap' <=>
   ?a fso. reachable roots heap a /\ heap_lookup a heap = SOME (Obj fso ghdr) /\
           gs = MAP (relocate_field f) fso)
Proof
  rw[collect_def] >>
  qabbrev_tac `L = (\a. reachable roots heap a)` >>
  qabbrev_tac `h1 = compact_cells (fwd L heap) L 0 heap` >>
  `cells_pos heap` by fs[heap_ok_def] >>
  `!gs0 ghdr0. MEM (Obj gs0 ghdr0) h1 <=>
     ?a fso. reachable roots heap a /\ heap_lookup a heap = SOME (Obj fso ghdr0) /\
             gs0 = MAP (relocate_field (fwd L heap)) fso` by
    (rpt gen_tac >> eq_tac
     >- (strip_tac >>
         `?a cc. heap_lookup a heap = SOME cc /\ L (0 + a) /\ Obj gs0 ghdr0 = relocate (fwd L heap) cc`
            by (irule compact_cells_MEM >> fs[Abbr`h1`] >> metis_tac[]) >>
         `?fso. cc = Obj fso ghdr0 /\ gs0 = MAP (relocate_field (fwd L heap)) fso` by metis_tac[relocate_eq_Obj] >>
         qexistsl_tac [`a`, `fso`] >> fs[Abbr`L`])
     >- (strip_tac >>
         `L a` by fs[Abbr`L`] >>
         `heap_lookup (fwd L heap a) h1 = SOME (relocate (fwd L heap) (Obj fso ghdr0))`
            by (fs[Abbr`h1`] >> irule compact_lookup_live >> fs[]) >>
         `MEM (relocate (fwd L heap) (Obj fso ghdr0)) h1` by metis_tac[MEM_heap_lookup] >>
         `relocate (fwd L heap) (Obj fso ghdr0) = Obj gs0 ghdr0` by simp[relocate_def] >> fs[])) >>
  rw[] >> fs[MEM_APPEND]
QED

(* The compacted part is nothing but objects: a kept cell sits at a reachable offset, which is an object. *)
Theorem compact_cells_all_obj:
  roots_ok roots heap /\ heap_ok heap limit /\
  MEM x (compact_cells (fwd (\a. reachable roots heap a) heap) (\a. reachable roots heap a) 0 heap) ==>
  ?gs ghdr. x = Obj gs ghdr
Proof
  rw[] >>
  qabbrev_tac `L = (\a. reachable roots heap a)` >>
  `cells_pos heap` by fs[heap_ok_def] >>
  drule_then drule compact_cells_MEM >> rw[] >>
  `reachable roots heap a` by fs[Abbr`L`] >>
  `is_obj (heap_lookup a heap)` by metis_tac[reachable_is_obj] >>
  gvs[is_obj_def] >> simp[relocate_def]
QED

(* DEFRAG structure. After a collection the free space is a single block (or none): the live objects slide together
   and all reclaimed space coalesces into the one trailing Free cell. This is why compaction IS defrag(). *)
Theorem collect_free_single:
  roots_ok roots heap /\ heap_ok heap limit /\ collect roots heap = (roots', heap', f) ==>
  free_sizes heap' = [] \/ ?n. free_sizes heap' = [n] /\ 0 < n
Proof
  rw[collect_def] >>
  qabbrev_tac `L = (\a. reachable roots heap a)` >>
  qabbrev_tac `h1 = compact_cells (fwd L heap) L 0 heap` >>
  `free_sizes h1 = []` by
    (irule free_sizes_NIL_obj >> rw[EVERY_MEM] >>
     metis_tac[compact_cells_all_obj, Abbr`L`, Abbr`h1`]) >>
  `heap_len h1 <= heap_len heap` by (simp[Abbr`h1`] >> irule compact_cells_len_LE)
  >- rw[]
  >- (disj2_tac >> qexists_tac `heap_len heap - heap_len h1` >>
      simp[free_sizes_APPEND, free_sizes_def] >> decide_tac)
QED

(* DEFRAG PAYOFF. The fragmentation of a just-collected heap is zero. With a single free block largest_free equals
   total_free, so the program-visible metric 1 - largest_free/total_free is 0: defrag() has fully defragmented. *)
Theorem defrag_frag_zero:
  roots_ok roots heap /\ heap_ok heap limit /\ collect roots heap = (roots', heap', f) ==>
  frag_permille heap' = 0
Proof
  rw[] >>
  `free_sizes heap' = [] \/ ?n. free_sizes heap' = [n] /\ 0 < n` by metis_tac[collect_free_single] >>
  fs[frag_permille_def, total_free_def, largest_free_def, MAX_0, MULT_DIV]
QED

(* DEFRAG UNBLOCKS A FITTING ALLOC. After a collection the free space is one block, so any request that fits in the
   total free space fits in the largest (single) free block: fragmentation never blocks an allocation that the node has
   room for. This is the abstract-heap form of memory-model.md's "if total free >= requested, an alloc succeeds after
   defrag()" — stated in the program-visible fragmentation API (largest_free), since the gc node's own bump pointer is
   the byte-bridge layer's to carve. *)
Theorem defrag_then_alloc:
  roots_ok roots heap /\ heap_ok heap limit /\ collect roots heap = (roots', heap', f) /\
  n <= total_free heap' ==> n <= largest_free heap'
Proof
  rw[] >>
  `free_sizes heap' = [] \/ ?m. free_sizes heap' = [m] /\ 0 < m` by metis_tac[collect_free_single] >>
  fs[total_free_def, largest_free_def] >> rw[MAX_DEF] >> fs[]
QED

(* ---- No cheat and no oracle ---- *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("relocate_cell_words", relocate_cell_words), ("compact_cells_len_LE", compact_cells_len_LE),
           ("fwd_walk_zero", fwd_walk_zero), ("compact_cells_APPEND", compact_cells_APPEND),
           ("compact_cells_heap_len", compact_cells_heap_len), ("compact_cells_pos", compact_cells_pos),
           ("fwd_walk_split", fwd_walk_split), ("compact_lookup_live", compact_lookup_live),
           ("heap_lookup_APPEND_left", heap_lookup_APPEND_left), ("collect_related", collect_related),
           ("relocate_eq_Obj", relocate_eq_Obj), ("MEM_Ptr_MAP_relocate_field", MEM_Ptr_MAP_relocate_field),
           ("compact_cells_MEM", compact_cells_MEM), ("compact_lookup_is_obj", compact_lookup_is_obj),
           ("compact_pointers_ok", compact_pointers_ok), ("collect_heap_ok", collect_heap_ok),
           ("MEM_heap_lookup", MEM_heap_lookup), ("free_sizes_APPEND", free_sizes_APPEND),
           ("free_sizes_NIL_obj", free_sizes_NIL_obj), ("collect_sound", collect_sound),
           ("collect_fdom_reachable", collect_fdom_reachable),
           ("compact_cells_all_obj", compact_cells_all_obj), ("collect_free_single", collect_free_single),
           ("defrag_frag_zero", defrag_frag_zero), ("defrag_then_alloc", defrag_then_alloc)];
