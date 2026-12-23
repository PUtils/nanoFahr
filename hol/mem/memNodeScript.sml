(* The node partition of Fahr's memory model, for HOL4.

   This is the formal companion to docs/design/memory-model.md and docs/design/fahr-memory.md. It changes nothing in the
   machine: the nodes are a program-level overlay on nanoFahr's flat memory, inside the block [0, mem_size) that
   machineScript already proves a program cannot leave. Here we prove only the partition's geometry: the four typed
   nodes are disjoint, ordered, in-bounds and cover the block, and a boundary move preserves that.

   Node sizes are volatile: a boundary may move. layout_wf is what a move must preserve. *)
Theory memNode
Ancestors
  machine

(* ---- The nodes ---- *)

(* The four typed nodes of fahr-memory.md, in order: the imaginary-stack (recursion frames, logical not hardware; its
   frames are GC roots), the service node (runtime-only, reserved), the gc node (collected), the ngc node (manual). *)
Datatype: nkind = NStack | NService | NGc | NNgc
End

(* A layout is the three internal boundaries and the total. The nodes are [0,b1) [b1,b2) [b2,b3) [b3,msize). *)
Datatype: layout = <| b1 : num ; b2 : num ; b3 : num ; msize : num |>
End

Definition layout_wf_def:
  layout_wf l <=> l.b1 <= l.b2 /\ l.b2 <= l.b3 /\ l.b3 <= l.msize
End

(* The half-open byte range [lo, hi) a node occupies. *)
Definition node_range_def:
  node_range l NStack   = (0, l.b1) /\
  node_range l NService = (l.b1, l.b2) /\
  node_range l NGc      = (l.b2, l.b3) /\
  node_range l NNgc     = (l.b3, l.msize)
End

Definition node_lo_def:
  node_lo l k = FST (node_range l k)
End

Definition node_hi_def:
  node_hi l k = SND (node_range l k)
End

Definition in_node_def:
  in_node l k x <=> node_lo l k <= x /\ x < node_hi l k
End

Definition node_size_def:
  node_size l k = node_hi l k - node_lo l k
End

(* ---- Geometry ---- *)

Theorem node_lo_le_hi:
  layout_wf l ==> node_lo l k <= node_hi l k
Proof
  Cases_on `k` >> rw[layout_wf_def, node_lo_def, node_hi_def, node_range_def]
QED

(* Every node ends at or before the total, so a node's whole range is in bounds. *)
Theorem node_hi_le_msize:
  layout_wf l ==> node_hi l k <= l.msize
Proof
  Cases_on `k` >> rw[layout_wf_def, node_hi_def, node_range_def]
QED

Theorem in_node_in_bounds:
  layout_wf l /\ in_node l k x ==> x < l.msize
Proof
  rw[in_node_def] >> `node_hi l k <= l.msize` by metis_tac[node_hi_le_msize] >> decide_tac
QED

(* The bridge to the machine: when the layout fills a program's block, a node's range is in_bounds for that program. *)
Theorem node_range_in_bounds_prog:
  layout_wf l /\ l.msize = p.mem_size ==> in_bounds p (node_lo l k) (node_size l k)
Proof
  rw[in_bounds_def, node_size_def] >>
  `node_hi l k <= l.msize` by metis_tac[node_hi_le_msize] >>
  `node_lo l k <= node_hi l k` by metis_tac[node_lo_le_hi] >> decide_tac
QED

(* The nodes are pairwise disjoint. *)
Theorem nodes_disjoint:
  layout_wf l /\ k1 <> k2 ==> ~(in_node l k1 x /\ in_node l k2 x)
Proof
  Cases_on `k1` >> Cases_on `k2` >>
  rw[layout_wf_def, in_node_def, node_lo_def, node_hi_def, node_range_def] >> decide_tac
QED

(* The nodes cover the whole block: every in-bounds byte lies in exactly one node. *)
Theorem nodes_cover:
  layout_wf l /\ x < l.msize ==> ?k. in_node l k x
Proof
  rw[layout_wf_def] >>
  Cases_on `x < l.b1` >- (qexists_tac `NStack` >> rw[in_node_def, node_lo_def, node_hi_def, node_range_def]) >>
  Cases_on `x < l.b2` >- (qexists_tac `NService` >> rw[in_node_def, node_lo_def, node_hi_def, node_range_def]) >>
  Cases_on `x < l.b3` >- (qexists_tac `NGc` >> rw[in_node_def, node_lo_def, node_hi_def, node_range_def]) >>
  qexists_tac `NNgc` >> rw[in_node_def, node_lo_def, node_hi_def, node_range_def]
QED

Theorem nodes_cover_unique:
  layout_wf l /\ in_node l k1 x /\ in_node l k2 x ==> k1 = k2
Proof
  metis_tac[nodes_disjoint]
QED

(* ---- Volatile boundaries ---- *)

(* Moving b3 is exactly the gc/ngc split: the stack and service ranges are untouched. This is why crossing between gc
   and ngc, which moves b3, cannot disturb the other nodes. *)
Theorem move_b3_fixes_others:
  node_range (l with b3 := v) NStack = node_range l NStack /\
  node_range (l with b3 := v) NService = node_range l NService
Proof
  rw[node_range_def]
QED

(* Sliding b3 up by d (within the block) grows gc by d and shrinks ngc by d, and keeps the layout well-formed. *)
Theorem move_b3_up_wf:
  layout_wf l /\ l.b3 + d <= l.msize ==> layout_wf (l with b3 := l.b3 + d)
Proof
  rw[layout_wf_def]
QED

Theorem move_b3_up_sizes:
  layout_wf l /\ l.b3 + d <= l.msize ==>
  node_size (l with b3 := l.b3 + d) NGc = node_size l NGc + d /\
  node_size (l with b3 := l.b3 + d) NNgc = node_size l NNgc - d
Proof
  rw[layout_wf_def, node_size_def, node_hi_def, node_lo_def, node_range_def] >> decide_tac
QED

(* The total size is conserved across any well-formed layout: the four node sizes sum to msize. *)
Theorem node_sizes_sum:
  layout_wf l ==>
  node_size l NStack + node_size l NService + node_size l NGc + node_size l NNgc = l.msize
Proof
  rw[layout_wf_def, node_size_def, node_hi_def, node_lo_def, node_range_def] >> decide_tac
QED

(* ---- No cheat and no oracle ---- *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("node_lo_le_hi", node_lo_le_hi), ("node_hi_le_msize", node_hi_le_msize),
           ("in_node_in_bounds", in_node_in_bounds), ("node_range_in_bounds_prog", node_range_in_bounds_prog),
           ("nodes_disjoint", nodes_disjoint), ("nodes_cover", nodes_cover),
           ("nodes_cover_unique", nodes_cover_unique), ("move_b3_fixes_others", move_b3_fixes_others),
           ("move_b3_up_wf", move_b3_up_wf), ("move_b3_up_sizes", move_b3_up_sizes),
           ("node_sizes_sum", node_sizes_sum)];
