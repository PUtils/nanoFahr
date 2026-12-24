<h1><img src="../../docs/logo/nanofahr-mark.svg" alt="" height="32"> The memory model in HOL4</h1>

The formal companion to [docs/design/memory-model.md](../../docs/design/memory-model.md) and
[docs/design/fahr-memory.md](../../docs/design/fahr-memory.md): Fahr's arena/GC memory model, as a program-level overlay
on nanoFahr's flat memory. It changes nothing in the machine — the sandbox and escape-safety theorems of
[`machineScript.sml`](../machineScript.sml), [`theoremsScript.sml`](../theoremsScript.sml) and
[`isolationScript.sml`](../isolationScript.sml) hold for this runtime as for any program. What is proved here is
functional: allocation hands out disjoint in-bounds blocks, a dead pointer reads as Undefined, a collection is
invisible to a correct program and leaves its free space defragmented, and — through the byte bridge — that invisibility
holds byte-for-byte in the machine's own flat `mem`.

| File | What it is | Status |
|---|---|---|
| [`memNodeScript.sml`](memNodeScript.sml) | **The node partition:** the four typed nodes (imaginary-stack, service, gc, ngc), disjoint, ordered, in-bounds, covering the block; volatile boundaries | proved, tag-clean |
| [`memHeapScript.sml`](memHeapScript.sml) | **The abstract heap:** cells, objects with precise pointer maps (fields tagged `Ptr`/`Word`), `heap_ok`, `roots_ok`, reachability — ported from CakeML's `gc_shared` | proved, tag-clean |
| [`memArenaScript.sml`](memArenaScript.sml) | **The `ngc` arena:** `alloc` returns a disjoint in-bounds block or fails cleanly; a generation-mismatched `deref` is Undefined (use-after-free / double-free / stale-after-transfer detection) | proved, tag-clean |
| [`memCompactScript.sml`](memCompactScript.sml) | **The sliding mark-compact collector and `defrag()`:** the crux `collect_related` — pointer rewriting across a move is value- and reference-preserving — plus invariant preservation (`collect_heap_ok`), GC soundness (`collect_sound`/`collect_fdom_reachable`, survivors are exactly the relocated reachable objects) and the defragmentation payoff (`defrag_frag_zero`, free space coalesced to one block; `defrag_then_alloc`, a fitting request is never blocked) | proved, tag-clean |
| [`memBridgeScript.sml`](memBridgeScript.sml) | **The byte bridge:** serialises the abstract heap into a node's flat bytes over the machine's own `load_le`/`mem_write` (`heap_slots`, `write_heap`, `heap_repr`); the read-back (`heap_repr_write_heap`), the frame (`write_heap_frame` — a collection touches only its node) and the capstone `collect_bridge_related` — read through the forwarding map, the collected bytes reproduce every reachable object bit-for-bit | proved, tag-clean |
| [`memNgcBridgeScript.sml`](memNgcBridgeScript.sml) | **The `ngc` byte bridge:** gives each live `ngc` block an object content (`ngc_content`, tied to the arena by `ngc_ok`) and serialises it with the *same* `Obj`/field layout the gc side uses — no second layout. The capstone `arena_alloc_ngc_repr`: an allocation materialised into the flat bytes reads back bit-for-bit (`write_ngc_roundtrip`), preserves every other live block (disjoint from the gap it fills), and extends `ngc_ok`/`ngc_repr`. The write stays inside the `ngc` node (`write_ngc_in_ngc`) and leaves the gc node — hence the collector's own heap — untouched (`write_ngc_gc_untouched`, `write_ngc_preserves_gc_repr`), so the machine's isolation theorems are undisturbed; a cross-node `ngc`→gc pointer forwards exactly as a gc pointer (`ngc_ptr_forwards_as_gc`), discharged by the existing `roots_ok` obligation | proved, tag-clean |
| [`memEmitScript.sml`](memEmitScript.sml) | **The emitted-bytecode pin:** `canonical_prog` is the exact instruction stream the compiler emits for one canonical configuration (a fixed `alloc_at`, a single arena), with each runtime routine named by its entry PC (`alloc_entry`, `free_entry`, `dead_entry`, `reset_entry`, `defrag_entry`) as a sub-range of the whole program. The stream is assembled to bytes by `asm1`, and `fetch_canonical_prog` proves *fetching the assembled bytes returns the pinned instruction at every index* — the assembler is not trusted at this seam. [`emit/golden_emit.py`](emit/golden_emit.py) guards it in two parts: a build-time check (every `make test`, no Fahr toolchain) that `assemble(canonical_prog)` equals a committed golden byte file, and a periodic pin-bump check that rebuilds the compiler at the recorded commit and re-emits. See [docs/design/memory-refinement.md](../../docs/design/memory-refinement.md) | proved, tag-clean |
| [`memGcmScript.sml`](memGcmScript.sml) | **The GC abstract machine and the `ngc` `defrag`:** a GC abstract machine whose state carries both managed regions — the gc heap and the `ngc` arena — and whose step is a labelled transition (`gcm_step`), one label per runtime routine. The two that carry proof here: **Collect** runs the model's `collect` on the heap, with `gcm_refines_collect` — it preserves the invariant (`gcm_wf`) and relocates every reachable object faithfully, reusing `collect_heap_ok`/`collect_sound`; **Defrag** runs the new `arena_defrag` on the arena, with `gcm_refines_defrag`. `arena_defrag` slides each live block down by the running sum of the lower-addressed blocks' sizes (`new_base`), proved well-formed (`arena_defrag_wf`), content- and count-preserving (`arena_defrag_content`), fragmentation-zero (`arena_defrag_frag_zero` — occupied words become exactly `[0, arena_live)`) and allocation-unblocking (`arena_defrag_gap`) — the `ngc` analogs of the gc collector's `defrag_frag_zero`/`defrag_then_alloc`. The simpler routines (alloc/free/reset/is-alive) are added as further labels later without reshaping the state or step. See [docs/design/memory-refinement.md](../../docs/design/memory-refinement.md) | proved, tag-clean |
| [`memRunScript.sml`](memRunScript.sml) | **The block-run Hoare schema:** the reusable layer for proving the emitted bytecode implements the GC abstract machine. nanoFahr's `run` is step-counted with sticky halting, so block-level reasoning is assembled here: `reaches` (`reaches_refl`/`reaches_trans`) composes the run over one routine's PC range with the next; `htriple` is a block Hoare triple with sequential composition (`htriple_seq`) and the rule of consequence (`htriple_conseq`); and `run_frame` is the memory frame — a run whose every step writes only inside a region leaves memory outside it untouched, localising a routine's writes to its node the way `write_heap_frame` localises the bridge's. `gc_entries_in_code` anchors the schema to `memEmitScript`: every runtime routine's entry PC is an addressable position inside `canonical_prog`, so a routine proof may start its run there. See [docs/design/memory-refinement.md](../../docs/design/memory-refinement.md) | proved, tag-clean |

Every script ends with the same oracle-and-axiom audit as [`isolationScript.sml`](../isolationScript.sml): the build
fails if any listed theorem rests on `cheat`, an oracle or an axiom.

## Prior art

The heap representation is ported from CakeML's own HOL4-verified collector
(`compiler/backend/gc/gc_sharedScript.sml`, Myreen et al.), which nanoFahr already rides through CakeML's verified
compiler. Theirs is two-space copying and ours is one-space sliding (mark-compact, Lisp2-style), but the invariants —
heap well-formedness, reachability, pointer forwarding — are the same, so the shape is reused. The crux theorem
`collect_related` is the analog of CakeML's `full_gc_related`, and the byte bridge (`memBridgeScript.sml`) is the analog
of CakeML's `word_heap`/`memory_rel` — the layer that carries the abstract collector down to concrete memory.

## Building

```bash
export HOLDIR=path/to/HOL
(cd hol/mem && $HOLDIR/bin/Holmake)      # about 10 seconds; depends only on machineTheory and HOL
```

The theories depend on [`machineScript.sml`](../machineScript.sml) (for `in_bounds` and the block bound) and on HOL's
`finite_map`, `pred_set` and `relation`; they do not depend on CakeML, so they build on their own.
