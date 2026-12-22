<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> The memory model, in HOL4</h1>

Status: spec, 2026-12-22. The design — nodes, `gc`/`ngc`, crossing, dead pointers, `defrag()`, the fragmentation
metric, pointer maps — is settled in [fahr-memory.md](fahr-memory.md). This page makes that model concrete enough to
build and to prove in HOL4: the heap representation, the node partition, the `ngc` arena, the mark-compact collector,
and the theorems. It is the formal companion to [reverse-runtime.md](reverse-runtime.md) and
[homomorphic.md](homomorphic.md), and like them it states plainly what is proved and what is assumed.

**It changes nothing in the machine.** nanoFahr's [machine](../../hol/machineScript.sml) gives an instance one flat
block of memory, `mem : num -> word8` bounded by `mem_size`, and already proves — in
[theoremsScript.sml](../../hol/theoremsScript.sml) and [isolationScript.sml](../../hol/isolationScript.sml) — that a
program can neither change nor read a byte outside `[0, mem_size)`, under any host and any float functions. The arena,
the nodes and the collector all live **inside** that flat block, as ordinary program-level memory emitted by frc and a
runtime library. So we do not re-prove escape safety: the machine guarantees it already, for this runtime as for any
program. What we prove here is **functional**: that allocation hands out disjoint in-bounds blocks, that a collection
never reclaims a reachable object, and that a collection or `defrag()` is invisible to a correct program — the heap it
sees afterwards holds the same values, reachable by the same paths, as before.

Keeping the collector at program level is a deliberate choice (see [fahr-memory.md](fahr-memory.md)): it is **not** a
trusted machine primitive. Adding it to the VM would enlarge nanoFahr's trusted base. A bug in the collector can make a
wrong program; it cannot make an escape, and the machine's theorems say so without mentioning it.

## Two layers

| Layer | Where | What it is | What is proved |
|---|---|---|---|
| Machine | [machineScript.sml](../../hol/machineScript.sml) | flat `mem`, `mem_size`, sandbox | unchanged; escape safety already proved |
| Memory model | `hol/mem/` (new) | nodes, heap, arena, collector, laid over the flat block | functional correctness of alloc, free, collect, `defrag()` |

The memory model is a **logical overlay**. A heap is modelled abstractly as a list of cells; a separate layout predicate
places that abstraction in the flat bytes of a node's range. The abstract level is where the collector is proved
correct; the layout predicate is the bridge to the bytes, and the honest boundary (see [limits](#what-is-proved-and-what-is-assumed)).

## The heap, concretely

The representation is ported from CakeML's own HOL4-verified collector
(`compiler/backend/gc/gc_sharedScript.sml`, Myreen et al.), which nanoFahr already rides through CakeML's verified
compiler. Their collector is two-space copying and ours is one-space sliding, but the **invariants** — heap
well-formedness, reachability, pointer forwarding — are the same, so we reuse the shape rather than invent one.

A heap is a list of **cells**. A cell is either free space or an object:

```
field  = Ptr num          a pointer: the word-offset of the object it points at
       | Word word64       a plain, non-pointer word

cell   = Free num          n words of free space
       | Obj (field list) word64
                           an object: its fields and its semantic header word `hdr` (frc's w0: generation, flags, size)
```

The **fields carry the precise pointer map in the representation itself**: a field is a `Ptr` or a `Word`, and nothing
else. This is the whole reason the crux is provable — the collector reads which words are pointers straight off the
object, and cannot miss one or mistake a word for a pointer. frc emits this map (a per-type bitmap in the header); the
model takes it as given, tagged into the fields.

A cell's size in words, matching frc's shipped block layout — a four-word (32-byte) header, then the fields:

```
cell_size (Free n)     = n
cell_size (Obj fs hdr) = LENGTH fs + 4          the +4 is frc's four-word header
```

The abstract `Obj` keeps only the one semantic header word `hdr` (frc's w0); the other three header words are
bridge-level bookkeeping the collector never reads as references. The stride is `+ 4` so an object's abstract word
offsets line up with the concrete block layout the byte bridge writes.

An **address** is a word-offset into the heap. `heap_lookup a heap` walks the list, subtracting each cell's size, and
returns the cell that starts exactly at `a` (`NONE` if `a` falls inside a cell or past the end). `heap_len heap` is the
sum of the cell sizes. These are CakeML's `heap_lookup` and `heap_length`, renamed.

**Well-formedness.** `heap_ok heap limit` says the heap fills its node (`heap_len heap = limit`) and every pointer in
every object points at the start of some object:

```
heap_ok heap limit <=>
  heap_len heap = limit /\
  (!fs hdr a. MEM (Obj fs hdr) heap /\ MEM (Ptr a) fs ==> is_obj (heap_lookup a heap))
```

`roots_ok roots heap` says the same of the roots — the pointers held outside the heap, which for us are the
imaginary-stack frames and the globals.

**Reachability** is the reflexive-transitive closure of the points-to relation from the roots, exactly CakeML's
`reachable_addresses`:

```
heap_edge heap a b <=> ?fs hdr. heap_lookup a heap = SOME (Obj fs hdr) /\ MEM (Ptr b) fs
reachable roots heap y <=> ?a. MEM (Ptr a) roots /\ RTC (heap_edge heap) a y
```

An object is **live** if it is reachable and **garbage** otherwise. The collector's job is to keep exactly the live
objects and reclaim the rest, moving nothing a correct program can observe.

## The nodes

The flat block is partitioned into the four typed nodes of [fahr-memory.md](fahr-memory.md), in this order:

| # | Node | Range | Holds |
|---|---|---|---|
| 1 | imaginary-stack | `[0, b1)` | recursion frames (logical, not the hardware stack); its frames are GC roots |
| 2 | service | `[b1, b2)` | runtime-only: where the program is, what comes next, validation. Reserved |
| 3 | `gc` | `[b2, b3)` | collected objects |
| 4 | `ngc` | `[b3, mem_size)` | manually allocated objects |

A layout is the three boundaries and the total:

```
layout = <| b1 : num ; b2 : num ; b3 : num ; msize : num |>
```

well-formed when `0 <= b1 <= b2 <= b3 <= msize`. The node ranges are then disjoint, ordered, in-bounds and cover
`[0, msize)` — four one-line theorems. **Sizes are volatile:** a boundary may move, and `layout_wf` is what a move must
preserve. The only move that changes the split between two nodes keeps every byte of every node that is not shrinking.

## Crossing `gc` and `ngc` is an explicit transfer

A value does not cross between `ngc` and `gc` by sliding a boundary over it. It is an explicit **transfer**: the object's
words are physically moved into the receiving node, its ownership changes, and the one pointer that named it is
rewritten to its new address. This is modelled as a relocation of a cell from one node's heap to the other's, and we
prove it **value-preserving** (the bytes at the new address equal the bytes at the old) and **reference-preserving**
(every `Ptr` that named the old address now names the new one, found through the same pointer map the collector uses).
Crossing is therefore a one-object special case of the forwarding the collector already does.

## The `ngc` arena: alloc and free

`ngc` is manual. The arena is modelled over the `ngc` range as a set of live blocks plus free space, with a
**generation** per slot, as [fahr-memory.md](fahr-memory.md) specifies: each allocation carries a generation number in
its header, and each pointer a copy of it in its top bits.

```
alloc arena n   = SOME (addr, gen, arena')   a free run of >= n words, or
                = NONE                        a clean failure, arena unchanged
free arena addr = arena'                      marks the block free, bumps the slot's generation
deref arena ptr = SOME v | Undefined          Undefined when the pointer's generation /= the slot's
```

Proved for the arena:

- **`alloc_disjoint`** — a block `alloc` returns is disjoint from every other live block, and
- **`alloc_in_bounds`** — lies inside the `ngc` range, so inside `[0, mem_size)`. A returned block never overlaps live
  memory and never leaves the node.
- **`alloc_fails_cleanly`** — when no free run is large enough, `alloc` returns `NONE` and the arena is unchanged.
- **`dead_pointer_undefined`** — a `deref` through a pointer whose generation does not match the slot's current
  generation yields `Undefined`, never another object's bytes. A value dying or changing owner raises its generation, so
  this covers use-after-free, double-free (a second `free` sees the raised generation and is a no-op) and a stale
  reference after a transfer, with one mechanism.

The language-level claim that **well-typed frc programs never produce a mismatched generation at all** — no
use-after-free, no double-free — is a soundness property of frc's ownership types, and is frc's to prove once the types
are specified. What HOL4 proves here is the runtime's half: a mismatch, however it arises, is *detected* and turns into
`Undefined`, and never reads or corrupts live memory.

## The collector: precise mark-compact, sliding

The `gc` node is collected by a **sliding mark-compact** collector (Lisp2-style): one space, non-copying — no 2× semispace
— and compaction *is* `defrag()`. It runs in three logical passes over the abstract heap:

1. **Mark.** Compute the live set — the reachable addresses — from the roots.
2. **Forward.** Assign each live object its new address: the sum of the sizes of the live objects before it. This map,
   `fwd`, is **monotonic** — live objects keep their order — which is what makes it *sliding* rather than copying, and
   gives the RAM-friendly single space.
3. **Compact.** Emit the live objects in order, each with its `Ptr` fields rewritten through `fwd`, followed by one
   `Free` cell covering all the reclaimed space.

```
collect roots heap limit = (roots', heap', fwd)     roots' = roots with every Ptr rewritten by fwd
```

Precision is non-negotiable here and comes from the pointer map: pass 3 rewrites exactly the `Ptr` fields and leaves
every `Word` alone. A conservative scan — guessing which words are pointers — could not be proved to rewrite every
pointer and only pointers, so it could never give the crux theorem below. This is why frc must emit precise maps.

### The theorems

Mirrored on CakeML's `full_gc_related` and on the machine's own `agree`/confinement style in
[isolationScript.sml](../../hol/isolationScript.sml):

1. **Invariant preservation.** Every operation — `alloc`, `free`, transfer, `collect` — takes a well-formed heap and
   layout to a well-formed heap and layout. (`collect_heap_ok`, `alloc_wf`, …)

2. **GC soundness — never reclaim a reachable object.** The objects surviving a collection are *exactly* the relocated
   reachable objects: every reachable object survives and nothing else does. So no reachable object is dropped, and all
   garbage is reclaimed. (`collect_fdom_reachable`, a membership equivalence — the total-function analog of CakeML's
   `FDOM f = reachable_addresses roots heap`, our `fwd` being a total map rather than a finite one — with `collect_sound`
   its per-lookup half.)

3. **Observational invisibility — the crux.** After `collect`, the heap viewed through `fwd` is the same graph as
   before: for every reachable object, its collected fields are its old fields with each `Ptr` sent through `fwd`, and
   every `Word` identical. Reading any value by following pointers from the roots gives bit-identical results before and
   after. This is the pointer-rewriting-across-a-move property — every reference to a moved object, in the roots, the
   imaginary-stack frames, and in cross-node pointers (stack→gc, ngc→gc), is found and rewritten, none missed and none
   wrong — stated as a graph isomorphism `collect_related`, in the shape of `homomorphic.md`'s "computes what the
   machine's `run` gives." A correct program cannot tell a collection happened.

4. **Progress and termination.** `collect` terminates (it is structural over a finite heap). `defrag()` strictly reduces
   the fragmentation metric unless it is already 0 — afterwards the node's free space is one block, so the metric reads
   0 — and a request that fits in the total free space fits in that single block, so fragmentation never blocks an
   allocation the node has room for. (`defrag_frag_zero`, `defrag_then_alloc`.)

5. **Refinement.** A program running with the collector behaves as the same program on an unbounded heap, up to a genuine
   out-of-memory: collections are invisible (theorem 3), so the only observable difference from an idealised infinite
   heap is that the finite one can report OOM where the infinite one would not. The byte bridge makes this concrete:
   `collect_bridge_related` shows a program reading the collected bytes through the forwarding map sees every reachable
   object bit-for-bit as before, which is theorem 3 — and so this refinement — carried all the way to the machine's `mem`.

The **fragmentation metric** is the program-visible API of [fahr-memory.md](fahr-memory.md): `frag = 1 - largest_free /
total_free` per node, with the free-range count beside it. It is a defined function of the heap here, 0 when free space
is one block and approaching 1 as it scatters, and theorem 4 is stated in its terms.

## What is proved, and what is assumed

Proved, in HOL4, over the heap and node model and nothing trusted beyond the machine:

- the node partition is disjoint, ordered, in-bounds and covering, and every move preserves that;
- `alloc` returns a disjoint in-bounds block or fails cleanly; a mismatched-generation `deref` is `Undefined`;
- `collect` preserves well-formedness, reclaims exactly the garbage (the surviving objects are exactly the relocated
  reachable ones), and is observationally invisible on the reachable state; `defrag()` drives fragmentation to 0 and a
  request that fits in the free space fits in the single free block.
- the abstract heap serialises into a node's flat bytes and reads back unchanged; a collection rewrites only that node's
  bytes, leaving every other byte — and so the machine's escape-safety theorems — untouched; and read back through the
  forwarding map, the collected bytes reproduce every reachable object's fields and header bit-for-bit. This is the crux
  carried down to the machine's `mem : num -> word8`, reusing its own `load_le`/`mem_write` and layout.

Assumed, as the honest boundary:

- **frc's emitted memory code matches the serialisation.** The byte bridge lays an abstract heap into a node's bytes in
  frc's shipped layout — a four-word (32-byte) header (w0 the semantic header word) then one little-endian 64-bit word
  per field, a pointer field carrying its target's payload byte-address with the target's generation in the high bits —
  and proves, at that serialisation, round-trip and byte-level invisibility of a collection (the analog of CakeML's
  `word_heap`/`memory_rel`). What remains outside HOL4 is that the frc-emitted runtime code reads and writes objects in
  exactly this layout, and that the gc node's own bump allocator behaves as modelled. The abstract crux does not depend
  on the bridge; the bridge makes the dependence on frc's code explicit and narrow.
- **frc emits correct pointer maps and respects ownership types.** The model takes the `Ptr`/`Word` tagging as given.
  That the compiler tags every field correctly, and that its ownership types rule out a mismatched generation, are
  frc-side obligations, stated here and proved there.
- The machine's own trusted base, unchanged: HOL4, and that the unverified runtime and the host are honest. Escape
  safety is not assumed — it is proved, in the machine's existing theorems, and this model lives inside it.

## The build order

1. **Node partition** — `hol/mem/memNodeScript.sml`: the layout, `layout_wf`, the node ranges, disjointness, cover,
   in-bounds, and boundary moves. (This PR.)
2. **Abstract heap** — `hol/mem/memHeapScript.sml`: cells, `heap_lookup`, `heap_len`, `heap_ok`, `roots_ok`, `reachable`,
   and their lemmas, ported from `gc_shared`. (This PR.)
3. **`ngc` arena** — `hol/mem/memArenaScript.sml`: `alloc`, `free`, `deref`, generations, and theorems
   `alloc_disjoint`, `alloc_in_bounds`, `alloc_fails_cleanly`, `dead_pointer_undefined`. (This PR.)
4. **Mark-compact** — `hol/mem/memCompactScript.sml`: `mark`, `fwd`, `collect`, `defrag`, the fragmentation metric, and
   theorems 1–5 above, with the crux `collect_related`. (Proved, tag-clean.)
5. **The byte bridge** — `hol/mem/memBridgeScript.sml`: the serialisation of the abstract heap into a node's flat bytes
   (`heap_slots`, `write_heap`) over the machine's own `load_le`/`mem_write`, the read-back and frame lemmas, and the
   capstone `collect_bridge_related` — the crux, theorem 3, carried down to `mem`. (Proved, tag-clean.)
6. **The `ngc` byte bridge** — `hol/mem/memNgcBridgeScript.sml`: the manual allocator's side of the same bridge. Each
   live `ngc` block gets an object content (`ngc_content`, tied to the arena by `ngc_ok`), serialised with the *same*
   `Obj`/field layout as the gc side — not a second layout. The capstone `arena_alloc_ngc_repr`: an allocation laid into
   the bytes reads back bit-for-bit, preserves every other live block (it fills a gap disjoint from them), and extends
   the representation; the write stays in the `ngc` node and leaves the gc node — the collector's heap — untouched, so
   the machine's isolation theorems are undisturbed. (Proved, tag-clean.)
7. **frc** — precise pointer maps and ownership types on the Fahr side. (Later, not nanoFahr.)

Every script ends with the same oracle-and-axiom audit as [isolationScript.sml](../../hol/isolationScript.sml) and
[checksScript.sml](../../hol/checksScript.sml): no `cheat`, no `mk_thm`, no `new_axiom`, or the build fails.

The Fahr **surface syntax** for nodes, `alloc`/`free`, `defrag()` and the fragmentation API is settled separately, on the
Fahr side; this page is the runtime and its proofs, not the language.
