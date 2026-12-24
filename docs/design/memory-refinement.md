<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> The memory model, end to end</h1>

Status: charter, 2026-12-24. This page sets out how the proved memory model in [memory-model.md](memory-model.md) is
bound to the code the compiler actually emits, so that "garbage collection is proved" comes to mean *the emitted
collector*, not only the algorithm. It states the top theorem, the one assumption it leans on, and the layered route
that reaches it — and, in the manner of [TRUST.md](../../TRUST.md), it says plainly what each layer establishes and what
it leaves outside the logic.

## What is already proved, and the gap

[memory-model.md](memory-model.md) proves, in `hol/mem/`, an abstract mark-compact collector and its arena:

- `collect_sound`, `collect_heap_ok`, `collect_related` — a collection keeps every reachable object, with its fields and
  header value-identical, and preserves well-formedness ([memCompactScript.sml](../../hol/mem/memCompactScript.sml)).
- `defrag_frag_zero` — compaction coalesces free space to a single block ([memCompactScript.sml](../../hol/mem/memCompactScript.sml)).
- The **byte bridge** — `heap_repr`, `write_heap` and the capstone `collect_bridge_related` — carries that result down to
  the machine's flat `mem : num -> word8`, through the machine's own `load_le`/`mem_write` and nanoFahr's shipped object
  layout ([memBridgeScript.sml](../../hol/mem/memBridgeScript.sml), [memNgcBridgeScript.sml](../../hol/mem/memNgcBridgeScript.sml)).

The gap this page closes: those theorems are about an *algorithm written in the logic*. The compiler emits a concrete
instruction sequence for collection, allocation and defrag. Nothing yet says that emitted sequence does what the
algorithm does. Until it does, a reader must trust that the hand-written bytecode matches the proved model.

## The top theorem

> **`emitted_gc_refines_model`.** For the one pinned canonical heap configuration, run the compiler's emitted collector
> bytecode `gc_prog` on the machine (`run`, [machineScript.sml](../../hol/machineScript.sml)) from any state whose memory
> holds the byte-bridge image of a well-formed abstract heap `heap` with roots `roots` — i.e. `heap_repr` holds at the gc
> node. Then the run halts and the resulting memory holds the byte-bridge image of `collect roots heap`.

So the emitted code inherits the model's guarantees — `collect_sound` (no reachable object lost), `collect_heap_ok`
(well-formedness kept) and, for the defrag companion, `defrag_frag_zero` (free space coalesced) — as facts about the
*bytes that run*, not only about the algorithm. Three companions state the same for the emitted `alloc`, `free` and
`defrag` sequences.

The seam that makes this tractable: the machine's `Load W64` / `Store W64` are defined by exactly the `load_le` /
`mem_write` the byte bridge is built on ([machineScript.sml](../../hol/machineScript.sml), `exec_def`). Emitted code and
proof already speak one language about memory. The theorem is stated over `run`, so it holds of every backend and of the
prepared interpreter without re-proof; the emitted routine uses only core instructions, and a guard lemma records that.

## The one assumption: `no_false_pointer`

The compiler marks live objects by scanning each object's words against its type's `pointer_words` map (the precise
per-type map, [memory-model.md](memory-model.md) §Q4). `no_false_pointer` says that scan flags as a pointer only words
that are genuine references: no non-pointer word is ever misread as a pointer.

Marking is proved **safe without this assumption**: the marked set is always a *superset* of the reachable set, so no
live object is ever collected — this is the result shipped for v1. Only the *exactness* of marking (marked = reachable,
hence no floating garbage retained) needs `no_false_pointer`. The assumption is stated where it is used and listed in the
honest boundary below; it is never silently assumed.

## The layered route

A one-shot bytecode-to-`collect` proof is not attempted: there is no Hoare tooling over nanoFahr bytecode, and a full
decompiler is more than the result needs. Instead the refinement is layered, each layer a theorem against the one below.

- **Pin the emitted bytecode in the logic.** [memEmitScript.sml](../../hol/mem/memEmitScript.sml): `canonical_prog` is
  the exact instruction stream the compiler emits for one canonical configuration (a fixed `alloc_at`, a single arena).
  The compiler and assembler resolve every jump to a *whole-program* instruction index, and the emitted runtime routines
  share helpers and branch across one another (the collector runs inline in `alloc`); so the pin is the **whole emitted
  program**, not four standalone routine lists — a re-based per-routine list would sever those cross-routine jumps and
  could not run. Each routine is named by its entry PC into `canonical_prog` (`alloc_entry`, `free_entry`, `dead_entry`,
  `reset_entry`, `defrag_entry`); the later layers reason over a routine as the sub-range `[entry, return)` in the
  program's own numbering. The program is assembled to bytes by `asm1`, and `fetch_canonical_prog` proves *fetching the
  assembled bytes returns the pinned instruction at every index* — the assembler (nfas) is not trusted at this seam. The
  golden check (`emit/golden_emit.py`) has two parts: a build-time guard, run every `make test` with no compiler
  toolchain, asserts `assemble(canonical_prog)` equals a committed golden byte file (the nfas code section at the pin),
  so the literal and encoder cannot drift from the bytes; a periodic guard, run when the pin is bumped, rebuilds the
  compiler at the recorded commit and re-emits, catching compiler drift.
- **A GC abstract machine refines the model.** [memGcmScript.sml](../../hol/mem/memGcmScript.sml): a GC abstract machine
  whose state carries both managed regions — the gc heap and the `ngc` arena — and whose step is a *labelled* transition,
  one label per runtime routine, so the bytecode-binding layer below can tie every routine to the machine uniformly. This
  layer populates the two labels that carry real proof. **Collect** runs the model's `collect` on the heap, with
  `gcm_refines_collect` — it preserves the invariant (`gcm_wf`, now covering the arena too) and relocates every reachable
  object faithfully, reusing the `collect_*` theorems. **Defrag** runs the new `arena_defrag` on the arena, with
  `gcm_refines_defrag`; `arena_defrag` closes a genuine model sub-gap on the `ngc` side — it slides each live block down
  by the running sum of the lower-addressed blocks' sizes, proved well-formed (`arena_defrag_wf`), content- and
  count-preserving (`arena_defrag_content`), fragmentation-zero (`arena_defrag_frag_zero`, occupied words become exactly
  `[0, arena_live)`) and allocation-unblocking (`arena_defrag_gap`) — the `ngc` analogs of the gc collector's
  `defrag_frag_zero` / `defrag_then_alloc`. The simpler routines (alloc / free / reset / is-alive) are added as further
  labels in the next layer, without reshaping the state or the step relation.
- **The bytecode implements the GC machine.** The block-level Hoare schema is in
  [memRunScript.sml](../../hol/mem/memRunScript.sml), built on the step-counted `run` and the induction patterns already
  used in [isolationScript.sml](../../hol/isolationScript.sml): `reaches` composes a run over one routine's entry→return
  PC range with the next (`reaches_trans`), `htriple` is the block triple with sequential composition (`htriple_seq`) and
  the rule of consequence (`htriple_conseq`), and `run_frame` confines a routine's memory writes to its node.
  `gc_entries_in_code` pins each routine's entry PC inside `canonical_prog`, so a routine proof may start its run there.
  The per-instruction atoms that decompile a routine are in [memExecScript.sml](../../hol/mem/memExecScript.sml): one
  `step_*` lemma per emitted instruction form reducing a single `step` to an explicit next state, with each routine's
  return pcs read off the pinned program (`routine_rets`, the `Jr 15` positions) under a no-back-edge certificate
  (`routine_loopfree`); `is_alive_null_returns` runs the loop-free is-alive routine end-to-end against the machine as the
  first such decompilation. A routine with a back-edge needs a termination argument, supplied by
  [memLoopScript.sml](../../hol/mem/memLoopScript.sml): `reaches_wf_loop` is a well-founded measure lemma over `reaches`
  (the invariant's iterations composed by `reaches_trans`), the back-edge is read off the pinned program like the return
  pcs (`routine_backedges`), and `reset_loop_reaches_return` validates the technique on the arena-reset routine's real
  back-edge (`Jmp 158` at pc 164). [memDefragScript.sml](../../hol/mem/memDefragScript.sml) carries that out end to end
  for the first real reclamation loop, the header-marking scan: it adds the reader the byte bridge leaves open for the
  `w2` arena-link chain (`w2_chain`, its determinism `w2_chain_det`, its length `w2_clen`, and `w2_chain_write_frame` —
  a `w0` mark write leaves every link word intact), decompiles the scan's body turn and its fall-through exit to machine
  reaches-edges (`mark_step_reaches` / `mark_exit_reaches`), and composes them through the measure driver into
  `mark_loop_terminates`: from any loop-head state over a well-formed, in-bounds chain the scan reaches its exit. On that
  schema, one lemma per emitted loop — mark scan / drain / root / overflow, sweep / coalesce, the defrag slide — chains
  to `gc_prog_implements_gcm`. Binding the defrag slide is also where the one byte-level gap the abstract
  `arena_defrag` leaves open is discharged, in the same step rather than a separate later sub-stage: that routine is
  exactly what relocates `ngc` blocks and forwards their `w2`/`w3` arena links (a moved block's back-pointer and
  generation words) in the bytes, serialised through
  [memNgcBridgeScript.sml](../../hol/mem/memNgcBridgeScript.sml)'s layout — the `ngc` counterpart of the gc side's
  `collect_bridge_related`. This layer also adds the remaining machine labels (alloc / free / reset / is-alive).
- **Conservative vs precise marking.** Safety (marked ⊇ reachable) unconditionally; exact equality only under
  `no_false_pointer`.
- **Compose, and tie to the byte bridge.** `emitted_gc_refines_model` and the `alloc` / `free` / `defrag` companions,
  each with the oracle-and-axiom-free audit every `hol/mem/` script carries.

## What this will and will not establish

Stated honestly, as the model's own boundary is:

- For **one pinned configuration**, the emitted collector and its `alloc` / `free` / `defrag` companions refine the proved
  model. Other configurations are covered by re-running the golden check and the per-config lemmas, not by a single
  parametric theorem.
- Marking is **safe unconditionally**; its **exactness** holds only under `no_false_pointer`, a stated assumption, not a
  theorem.
- The link from the compiler's live output to the pinned snippet is held by a **golden check, not a proof**: if the
  compiler's emission changes, the check fails and the snippet must be re-pinned and the lemmas re-run.
- Everything below the machine is unchanged: HOL4, and the honest limits already recorded in [TRUST.md](../../TRUST.md).

When the composed theorem and its companions are proved and oracle-clean, a row is added to [TRUST.md](../../TRUST.md) and
to [hol/mem/README.md](../../hol/mem/README.md), with the "not established" points above carried over verbatim.
