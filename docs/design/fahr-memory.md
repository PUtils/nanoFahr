<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> Memory in Fahr</h1>

**Status: proposed. Nothing here is built or measured, and Fahr does not exist yet.** It records
decisions made so far, so they can be tested against a prototype. Every cost below is reasoning,
not a measurement.

All of this is Fahr's runtime, running inside the sandbox on nanoFahr's flat memory. It needs no
machine changes, with one possible exception under [protecting the runtime](#protecting-the-runtime).
A bug in it can make a wrong program, but not an escape.

## What a programmer chooses

**Every function says how its memory is managed.** An unmarked function is a compile error, so the
programmer has to decide what is performance critical.

```
gc type foo(param) {
    // collected
}

ngc type bar(param) {
    // freed by hand
}
```

K&R style parameters may be offered as syntax. They are still type checked, unlike C's.

**Two separate questions, and all four combinations are allowed:**

| Question | Options |
|---|---|
| Who frees memory? | `gc`, or `ngc` by hand |
| Who decides when to defragment? | The programmer, or the runtime |

For example, `gc` with programmer-timed compaction suits a game that collects only between levels.
The debate between garbage collection and manual allocation is the programmer's to settle, per
function and per project.

**A config file can restrict a file or a project** to `ngc` only or `gc` only. Both are allowed
otherwise. The config only restricts and never changes what code means: "`ngc` only" turns a `gc`
function into a compile error, and a function reads the same under any config.

## Nodes

Memory is divided into nodes, which share it between them.

| Node | Holds |
|---|---|
| Runtime | Where the program is, what comes next and validation. Reserved for the runtime |
| Stack | A classic stack, with limits the programmer can tweak at runtime |
| `gc` | Collected values |
| `ngc` | Values freed by hand |

The total is the memory the `.nfb` declares, fixed at load. Limits move inside that total. Asking the
host for more would need a new capability or machine feature.

## Globals

Globals are declared in their own construct, which is not a function or a structure. Each one states
where it lives, as a function does, and it is a compile error not to:

```
global {
    gc i64 i;
    ngc i32 j;
}
```

**A project has one `global { }`.** It can be written in any file, and read from every file, and a second
one is a compile error. It runs before anything else. Having one block is what removes the question C++
struggles with, the order between files, since there is no such order. It also discourages globals: they
exist, but they are not where billions of values should go.

**It initialises from top to bottom,** so a global can use only those above it. A library is its own
project with its own block, and those run in dependency order, which has no cycles. Whether an initial
value may call a function is not decided. A function that reads a later global would defeat the rule, so
constants only is the simple start.

**What has a known size gets a fixed place** in the runtime node, or a node of its own. What is
allocated dynamically is reached through the pointer maps. A fixed global that holds a pointer is still a
root, so it is in the maps too.

**Integer types state their size:** `i32`, `i64`. There is no `int` or `long` whose width depends on
the platform. The machine's word is 64 bits on every target, 32-bit ones included.

## Crossing between `gc` and `ngc`

The model is Java talking to C: the receiver works with what it was given, wherever it came from.

**Crossing changes authority, not the address.** A value passed from `gc` to `ngc` stays where it is,
and moves to the `ngc` node's authority. `ngc` receives a pointer to it. To go the other way, `gc`
claims the value. If the node giving up the value is not short of memory itself, the claiming node
gives some memory back, so neither one runs dry. No bytes are copied.

**`slreturn`, a slow return,** places the returned value on the border between the nodes. Handing it
over then only moves the border by its size, which needs no ownership record and leaves no hole. It
costs one copy to the border. There is one border, so values cross in stack order, and a value that
cannot do that falls back to being claimed in place.

**Pinning.** A form of object pinning is planned, to be specified.

## Dead pointers

**Using a dead pointer gives `Undefined`,** the same idea as in
[the instructions](instructions.md#undefined): the programmer gets a signal that this value can no
longer be used, and nothing reads garbage quietly.

Each allocation has a small header holding a generation number, and each pointer carries a copy in
its top bits. Each use costs one load and a compare, unless the compiler proves the pointer is live.
A value dying or changing owner raises its generation, so a claim invalidates every old reference
without any further work.

Accepted cost: that load and compare, about the price of a bounds check.

## Fragmentation

**Compaction is per chunk.** Chunks with nothing pinned or borrowed are compacted, and the rest are
skipped, so a pinned object only holds up its own chunk.

**`defrag()` is the programmer's operation.** It restructures the `gc` and `ngc` memory, updating the
pointers. It is a call into the runtime, not a nanoFahr instruction. It is expected to be expensive and
rare, such as at a loading screen, and the cost is paid only by a program that calls it. It is
cheaper when little memory is in use, as its time grows with the number of pointers. It needs a real
fuel cost, or it is the [fuel weakness](instructions.md#fuel-costs) again.

**The runtime can decide instead,** for a programmer who prefers that. It decides from the
fragmentation metric, never from a clock, so every run moves memory at the same points and results
stay the same on every machine. The compiler has to add safe points where a move is allowed, such as
at calls or loop back-edges, with a small check at each. Programmer-controlled code does not need
them, and keeping them out of those builds is part of the design.

**The fragmentation metric is exposed to the program:** `1 - largest_free / total_free`, per node,
with the number of free ranges beside it. It reads 0 when free memory is one block and approaches 1 as
it scatters. Keeping counters up to date makes reading it cheap. A program could then say: if this is
above 0.6 at a level load, call `defrag()`.

## Pointers

**Pointer maps, not handles.** A pointer is a direct address, and the compiler records where every
pointer lives so that `defrag()` can rewrite them. Handles would be simpler, but they add a table
lookup to every use, and allocating and freeing may happen billions of times. So normal use stays
cheap, and the cost falls on `defrag()`, which the programmer chose to call.

**So casts between pointers and integers are forbidden.** A pointer hidden inside an integer would be
missed, and left pointing at the wrong place after a move. Unions holding pointers have the same
problem. This follows from pointer maps, and it shapes the language more than anything else here.

**Addresses are not visible to a program.** If a program could see or compare them, `defrag()` would
change what it does.

## Fewer pointers

Each pointer avoided is one less generation check and one less thing for `defrag()` to rewrite, so
the language should make them the unusual case. The syntax below is illustrative, and not decided.

**Values by default.** A struct inside a struct, or in an array, sits inline. An array of a million
points is one pointer, not a million.

**Pointer-free allocations.** The compiler knows when a type holds no pointers, so `defrag()` can move
that block without looking inside it. A large pixel or vertex buffer costs almost nothing to scan.

**Borrows.** A function can read or change a value without getting a pointer it can keep. It lasts only
for the call. Whether borrows live in their own node or in the stack frame is not decided.

```
ngc float length(read Point p) { ... }
ngc void scale(edit Point p, float k) { ... }
```

**Pointers take deliberate syntax,** so that nobody writes one by accident:

```
Point p;                       // a value, inline
ptr<Point> q = pointer_to(p);  // a pointer, and it looks like one
```

**Indices have their own type per array and carry a generation,** so a stale one gives `Undefined`, as
a dead pointer does. The whole array can move, and only its one base pointer changes.

```
Node[1024] nodes;
index<nodes> left = nodes.add(n);
nodes[left]                    // Undefined if that slot has since been freed
```

**Arenas** allocate many values in one block and free them all at once, such as per frame or per
level. They can be a separate construct, or part of a type:

```
arena level;
Point in level p;              // one value, in this arena

arena type Particle { ... }    // every Particle is arena-allocated
```

Freeing is nearly free: resetting an arena raises one generation, so every pointer into it gives
`Undefined` at once. Where arenas sit among the nodes is not decided.

**Growing an inline array.** There are two ways: relocate it, or link a new chunk at the end of the
current one. Linking avoids the copy, but then finding element `i` is no longer one multiply and add.
The compiler chooses where it knows enough, and the programmer can choose for themselves.

## Open questions

1. **A value that points to other values.** When `gc` hands over a tree, do its children go too? Either
   transfer the whole graph, which means walking it, or let only flat values cross without a copy.
   This is the biggest open question.
2. **Other references to a claimed value.** Code still holding one gets `Undefined`, possibly far from
   the transfer. That is safe and visible, but may be hard to debug. How much the compiler can warn
   about is not known.
3. **A borrowed reference that outlives its call.** Rules for what `ngc` may keep are not written.
4. **Generation wrap.** With 16 bits, the count wraps after 65,536 reuses of a slot, and a stale pointer
   could look valid again. Wider tags use more address space, and retiring a slot wastes it. Not decided.
5. **Does "`ngc` only" cover libraries?** Covering them gives a real guarantee that no collector runs,
   but fewer libraries qualify. Recommended, not decided.
6. **Tight loops.** How often the compiler can prove a pointer live and drop the check decides much of
   the real cost.
7. **Threads.** Nothing here has been thought through with threads, which are themselves
   [not designed](../roadmap.md#2-speed). Moving memory while another thread runs is much harder.

## Protecting the runtime

nanoFahr gives an instance one flat block of memory, with nothing protected inside it. So the machine
cannot stop a bad `ngc` pointer overwriting the runtime node or the stack. Other instances and the host
stay safe, as the theorems say, but the program can corrupt itself.

Fahr has to prevent this, which forbidding pointer arithmetic and casts and checking pointers should
largely do. If that proves too slow, the machine could gain a protected region as a module.

## What to measure first

Before committing to this, a prototype should measure:

- The cost of the generation check per use, on real workloads, with and without the compiler
  removing it.
- Pointer maps against handles, since the choice here rests on reasoning about cost.
- How much fragmentation real programs produce, and how long `defrag()` takes at realistic sizes.
- The cost of safe points in runtime mode.
