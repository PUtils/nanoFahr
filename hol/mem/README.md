<h1><img src="../../docs/logo/nanofahr-mark.svg" alt="" height="32"> The memory model in HOL4</h1>

The formal companion to [docs/design/memory-model.md](../../docs/design/memory-model.md) and
[docs/design/fahr-memory.md](../../docs/design/fahr-memory.md): Fahr's arena/GC memory model, as a program-level overlay
on nanoFahr's flat memory. It changes nothing in the machine — the sandbox and escape-safety theorems of
[`machineScript.sml`](../machineScript.sml), [`theoremsScript.sml`](../theoremsScript.sml) and
[`isolationScript.sml`](../isolationScript.sml) hold for this runtime as for any program. What is proved here is
functional: allocation hands out disjoint in-bounds blocks, a dead pointer reads as Undefined, and a collection is
invisible to a correct program and leaves its free space defragmented.

| File | What it is | Status |
|---|---|---|
| [`memNodeScript.sml`](memNodeScript.sml) | **The node partition:** the four typed nodes (imaginary-stack, service, gc, ngc), disjoint, ordered, in-bounds, covering the block; volatile boundaries | proved, tag-clean |
| [`memHeapScript.sml`](memHeapScript.sml) | **The abstract heap:** cells, objects with precise pointer maps (fields tagged `Ptr`/`Word`), `heap_ok`, `roots_ok`, reachability — ported from CakeML's `gc_shared` | proved, tag-clean |
| [`memArenaScript.sml`](memArenaScript.sml) | **The `ngc` arena:** `alloc` returns a disjoint in-bounds block or fails cleanly; a generation-mismatched `deref` is Undefined (use-after-free / double-free / stale-after-transfer detection) | proved, tag-clean |
| [`memCompactScript.sml`](memCompactScript.sml) | **The sliding mark-compact collector and `defrag()`:** the crux `collect_related` — pointer rewriting across a move is value- and reference-preserving — plus invariant preservation (`collect_heap_ok`), GC soundness (`collect_sound`, only live data kept) and the defragmentation payoff (`defrag_frag_zero`, free space coalesced to one block) | proved, tag-clean |

Every script ends with the same oracle-and-axiom audit as [`isolationScript.sml`](../isolationScript.sml): the build
fails if any listed theorem rests on `cheat`, an oracle or an axiom.

## Prior art

The heap representation is ported from CakeML's own HOL4-verified collector
(`compiler/backend/gc/gc_sharedScript.sml`, Myreen et al.), which nanoFahr already rides through CakeML's verified
compiler. Theirs is two-space copying and ours is one-space sliding (mark-compact, Lisp2-style), but the invariants —
heap well-formedness, reachability, pointer forwarding — are the same, so the shape is reused. The crux theorem
`collect_related` is the analog of CakeML's `full_gc_related`.

## Building

```bash
export HOLDIR=path/to/HOL
(cd hol/mem && $HOLDIR/bin/Holmake)      # about 6 seconds; depends only on machineTheory and HOL
```

The theories depend on [`machineScript.sml`](../machineScript.sml) (for `in_bounds` and the block bound) and on HOL's
`finite_map`, `pred_set` and `relation`; they do not depend on CakeML, so they build on their own.
