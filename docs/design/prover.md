<h1><img src="../logo/fahr-prover-mark.svg" alt="" height="32"> A prover a programmer can read</h1>

**Status: design, 2026-11-18; first slice built, 2026-11-19.** Option A's steps 1 and 2 are in [`prover/`](../../prover/README.md):
the surface language with [its grammar](../../prover/grammar.md), a parser and printer whose round trip is
[proved](../../prover/roundtrip.md) (of the same functions written in HOL, which the SML ones are tested equal to), and an
elaborator to HOL4 terms and tactics. [`isolationScript.sml`](../../hol/isolationScript.sml) is ported, every theorem proved
by HOL4's kernel, and a check compares each statement with the original's as HOL terms. A readability test of the port passed on 2026-11-21. Programs and loop invariants parse and
print, and are not elaborated. On 2026-11-20, microFahr's `mfc --proofs` began writing a program's
`spec`, `theorem` and `example` items, with its functions as data of its semantics' slice, for this elaborator; `sum_to.mfahr`,
a loop, is proved there with a while rule and an invariant (step 7, by way of microFahr's semantics, not yet Fahr's). Step 4 has
begun: an arm of a proof's `match` may name several cases, so automation closes one group of cases at a time and the source says
which facts close each, as `exec_agree` now does, and a fact a `by` names is refused unless the step fails without it. A step that
does not close says what is missing in the prover's syntax: the fact the goal still needs once simplified, that it simplifies to
false, or why its method could not apply. The first VM
theory, `vmStepScript.sml`, is ported as [`prover/vmStep.fp`](../../prover/vmStep.fp), checked statement for statement, and so is
`vmHostScript.sml`, as [`prover/vmHost.fp`](../../prover/vmHost.fp), and `vmHostIoScript.sml`, as
[`prover/vmHostIo.fp`](../../prover/vmHostIo.fp). So are all 55 per-instruction theories, `vmOpT<n>Script.sml` and
`vmOpIllScript.sml`, in [`prover/ops/`](../../prover/ops/), each checked statement for statement. The rest of the page is still
design, and the surface syntax still waits on Fahr's.

## What is wanted

A prover in the role HOL4 plays for CakeML, Rocq for the old nanoFahr and Coq for CompCert. It is in charge of the proofs of the
machine, the VM, FahrGPU, Fahr's compiler, and later the proofs Fahr programmers write about their own programs. Two demands:

- **Strict.** A theorem it accepts is true, for a reason a sceptic can check without trusting the prover's authors, its automation,
  or the person who wrote the proof.
- **Readable by a programmer.** Someone who writes Fahr, Rust or C, and has never used a proof assistant, can read a definition, the
  theorem about it, and the proof, and follow why it holds, without running the prover.

Today's provers give the first and fail the second. That second failure is the problem this page is about. A proof only a
specialist can read does less than it should: the people who use the code cannot check what was proved, and that gap is where
the real mistakes hide. The mistake is rarely a wrong proof. It is a statement that says something other than what its author
believed.

## What is wrong with provers today

Examples are from this repository, because they are the ones we know.

**Proofs record what the prover did, not why the claim is true.** This is `wr_facts`, from
[vmStepScript.sml](../../hol/vm/vmStepScript.sml):

```
Proof
  rw[wr_def] >> CCONTR_TAC >> gvs[] >>
  FIRST [qpat_x_assum `!i. _ = _ + _ ==> _` (qspec_then `0` mp_tac) >> simp[] >> NO_TAC,
         qpat_x_assum `!i. _ = _ + _ ==> _` (qspec_then `i` mp_tac) >> fs[] >> NO_TAC,
         ...
```

The idea is one sentence long: "an address that is not writable is none of the writable ones, because each writable one is
writable by definition." The script never says that. Its patterns name terms as the simplifier rewrote them (`n2w j + h.sb`, not the
`h.sb + n2w j` of the statement), so to read it you have to replay it in the prover and look at goals the text never shows. Rocq's
Ltac and ssreflect scripts, and the VST proofs of the old C VM, have the same problem.

**Statements hide in notation.** `n2w`, `w2n`, `<<`, `byte_align`, implicit coercions, overloaded `+` and `<` on numbers and words,
precedence a reader must know, and Unicode in Rocq and Lean that a reader must recognise. A `<` that silently means words and not
numbers broke one of the proofs above. If it can trip the author, it can mislead the reader.

**Names are abbreviations.** `fs`, `gvs`, `irule`, `qspec_then`, `WORD_ADD_0`, `APPLY_UPDATE_THM`. Each is learnable. Together they
form a dialect a programmer has to learn before reading a single line.

**What to trust is not separated from what to skip.** To trust a result you only need to read the definitions and the statement.
The proof is the prover's business. Today all three sit together in one file, in one style, and nothing tells the reader which part
matters. That is why [TRUST.md](../../TRUST.md) has to exist as a hand-written page.

**Errors are about the prover, not about the proof.** A failed tactic reports a goal in internal form, often after normalisation,
far from the line that caused it.

**Proofs break when the library changes,** because they depend on what automation happened to do, not on stated facts. A simp set
that gains one rule can break a proof that never mentioned it.

Others have worked on parts of this, and this design borrows from them. Isabelle's Isar and Mizar have proofs as readable steps.
Lean 4 has a programming language for definitions and readable error messages. Dafny, Verus and SPARK put contracts and loop
invariants in the program, with `requires`, `ensures` and `invariant`, and are the closest to how programmers already write. HOL Light and HOL4 have small kernels and the LCF
architecture. Candle is HOL Light's kernel, implemented in CakeML and proved sound. None of them puts all of this in one place,
with a small proved kernel under a programmer's syntax, and none is readable by a programmer as its first design rule.

## Strict

**One small kernel, and nothing else trusted.** The logic is higher-order logic, the one HOL4, HOL Light and CakeML's proofs use:
simple types, classical, three axioms (extensionality, choice, infinity), and definitions that are conservative by construction.
Every theorem is a value only the kernel can make, as in LCF. Automation, the parser, the elaborator, tactics and the editor are
outside it. If they are wrong, the result is a proof that fails, never a false theorem.

**The kernel is proved.** It is Candle-style: an implementation in CakeML, whose soundness is proved in HOL4 against HOL's semantics
and compiled by CakeML's verified compiler. It sits on the stack this repository already trusts, with nothing new added.

**Proofs can be checked again, by something else.** Every accepted theorem can be written out as a proof certificate in an open
format, such as OpenTheory articles or a format of our own, and checked by a separate small checker. That is de Bruijn's
criterion: trusting a result means trusting a checker short enough to read, not the system that produced it.

**What you read is what is checked.** The printer and the parser round-trip, and that is proved, as `parse_serialize` is for
`.nfb`. A statement printed for a reader therefore has exactly one meaning, and no notation can make it say something other than
what is checked. This closes the "notational trick" route to a false belief, which a small kernel alone does not close.

**No hidden axioms, and every result says what it rests on.** Adding an axiom is possible but loud, and it shows up in every
dependent theorem. Each theorem carries a generated list of the definitions, axioms and trusted assumptions it depends on, such as
the FFI's C in our case. A TRUST.md-style report is a query, not a document kept by hand.

**Automation must explain itself to the kernel.** Decision procedures and external solvers, SMT included, are allowed only if
they produce a proof the kernel replays. Nothing is accepted on a solver's word.

**Reproducible.** Checking a proof gives the same answer on every machine and build: no timeouts in the kernel, and no result that
depends on how fast the machine is.

## Readable

**Three layers, kept apart, and labelled by what a reader must do with them:**

| Layer | What it is | Who must read it |
|---|---|---|
| Definitions | What the words mean | Anyone who trusts the result |
| Theorems | What is claimed | Anyone who trusts the result |
| Proofs | Why it is true | Anyone curious, or anyone changing it |

A file can be read with its proofs folded away, and the trust report lists only the first two layers.

**It is written like a programming language.** The syntax follows Fahr's, which is C-like: braces for every block, `;` after
every statement, types before names, and `if`, `else`, `match`, `return` and calls doing what a programmer expects. The proof
side reuses those forms instead of adding its own. The table is the whole idea:

| A prover's notion | Written as | Read as |
|---|---|---|
| A definition | `spec bool writable(...) { ... }` | A pure function, which runs |
| A theorem | `theorem name(params) requires ... ensures ... { ... }` | A function's contract: the signature is the claim, the body the proof |
| "For all x" | A parameter, `word64 a` | Works for any argument you pass |
| "If A then B" | `requires A` and `ensures B` | A precondition and a postcondition |
| Using a lemma | A call, `size_of_subset(s, t);` | Calling a function whose contract you know |
| A proof step | `have fact by reason;` | A statement, one line, checkable on its own |
| Cases | `if`, `else` and `match` | Branches |
| Induction | A recursive call, with `decreases n` | Recursion that ends |
| Checked examples | `example { assert ...; }` | Unit tests |

There is no `end`, `qed` or `proof` keyword. A block closes with `}`, as in any program.

**Definitions are programs.** A `spec` function is pure and total, so the logic can talk about it, and it runs: it can be evaluated,
and the `example` blocks next to it are checked, the way `theories/Examples.v` pinned down what `add` computes in the Rocq version
(kept under the tag `rocq-c-final`). Examples are part of the specification. A reader who does not follow the definition can still
check that it gives the answers they expect.

```
// The live cells of a board: the positions holding something other than 0.
spec set<(num, num)> live_set(u8[H][W] board) {
    return { (y, x) | y < H and x < W and board[y][x] != 0 };
}

spec num live_cells(u8[H][W] board) {
    return size(live_set(board));
}

example { assert live_cells(zero_board) == 0; }
example { assert live_cells(full_board) == H * W; }
example { assert live_cells(glider_board) == 5; }
```

**Statements are expressions.** `and`, `or` and `not` are words, as in Fahr. `forall` and `exists` are written the same way inside
an expression, `exists num i where i < 16 and ...`, and are rarely needed at the top of a theorem, where parameters do their job. No
implicit coercions: a conversion from number to word is a named call, `to_word64(n)`, visible where it happens. Types are written
where a reader could guess them wrongly, and the elaborator requires them where an operator would otherwise be ambiguous, such as
`<` on words. Mathematical notation (`∀`, `→`) is a display option over the same terms, for readers who prefer it. It is not a
second language.

**Proofs are steps that state their facts.** Each `have` says what it establishes, and `by` names what it uses. The goal between
steps is in the text, so the proof reads without the prover. Automation closes the gaps between steps, and only those. The same
`wr_facts` idea, for the register case:

```
spec bool writable(word64 k, word64 r, word64 m, word64 h, word64 p, word64 a) {
    return a in control_block(k)
        or exists num i where i < 16 and a == r + to_word64(i) * 8
        or ...;
}

theorem not_writable_means_not_a_register(word64 a, num i)
    requires not writable(k, r, m, h, p, a)
    requires i < 16
    ensures  a != r + to_word64(i) * 8
{
    if (a == r + to_word64(i) * 8) {
        have writable(k, r, m, h, p, a)    by writable, with i;
        contradiction;                     // with the first requires
    }
}
```

Every line says something true and checkable on its own. A programmer who has never seen a prover can follow it. A specialist sees
a natural-deduction proof: the `if` is a case split, and `contradiction` closes the case that cannot happen.

**Using a lemma is a call.** Its `requires` must hold where it is called, and its `ensures` is known after, exactly as for a
function with a contract:

```
theorem live_cells_at_most_all_cells(u8[H][W] board)
    ensures live_cells(board) <= H * W
{
    let all = { (y, x) | y < H and x < W };
    have live_set(board) subset all    by live_set;
    have size(all) == H * W;
    size_of_subset(live_set(board), all);
}
```

**Proofs about programs live in the program.** A function states what it guarantees with `ensures`, and each loop states what stays
true with `invariant`. The checker shows each invariant holds on entry and after every pass, and then the `ensures`. Nothing about
the function is restated somewhere else. This is `count` from microFahr's `examples/life.mfahr`, with its contract:

```
i64 count(read u8[H][W] board)
    ensures result == to_i64(live_cells(board))
{
    i64 live = 0;
    for (i64 y = 0; y < H; y++)
        invariant live == to_i64(live_before(board, y, 0))
    {
        for (i64 x = 0; x < W; x++)
            invariant live == to_i64(live_before(board, y, x))
        {
            if (board[y][x] != 0) {
                live++;    // cannot wrap: live_before(board, y, x) < H * W, by live_cells_at_most_all_cells
            }
        }
    }
    ret live;
}
```

Once `count` is checked, `live` is never `Undefined`, so the compiler drops the check the source comment used to warn about.
Separate `theorem` blocks remain for facts that are not about one function, such as `non_interference`.

**Induction is recursion.** A theorem may call itself on something smaller, and `decreases` says what gets smaller, so the call is
an induction hypothesis and the checker sees that it ends:

```
theorem fuel_bounds_run(state s, num fuel)
    decreases fuel
    ensures steps(run(s, fuel)) <= fuel
{
    match (fuel) {
        0     => { have run(s, 0) == s    by run; }
        n + 1 => {
            fuel_bounds_run(step(s), n);   // the hypothesis, for one fuel less
            have steps(run(s, n + 1)) == steps(run(step(s), n)) + 1    by run;
        }
    }
}
```

**Tactics still exist, but at the leaves.** Large proofs about the VM need automation that grinds through cases, as `leaf_tac` does
today. It is called like any function, `have fact by simplify(writable, add_zero);`, under one rule: a step closed by automation
must state what it proves, and a step it cannot close shows the remaining goal in the source syntax, at the line that failed. Any
proof, scripted or not, can be rendered as its sequence of goals, in HTML for instance, so a reader can step through it without
installing anything.

**Names are words.** The library uses `add_zero`, not `WORD_ADD_0`. Its automation is `simplify`, `cases`, `induction` and `use`,
not `fs`, `gvs` and `irule`. Short aliases may exist for experts typing, but the printer always writes the full name.

**Errors are about the proof, and read like compiler errors.** A failure gives the file and line, which step, what was expected, what
was there, and, where it can, what is missing: "this needs `i < 16`, which is not among the facts here", as a compiler says which
argument has the wrong type.

**Proofs depend on stated facts.** A step's `by` list is the set of facts it may use. Default rule sets are small and versioned, so
a library change breaks a proof only where it changes a fact the proof named.

## Proofs from other provers

The prover accepts three kinds of proof, not just its own. Each kind is accepted for a different reason, and the trust report says
which one a theorem rests on.

| Kind | Examples | How it is accepted | What it adds to trust |
|---|---|---|---|
| **Our own format** | The language above | Checked by our kernel | Nothing |
| **The same logic** | HOL4, HOL Light, Isabelle/HOL | Imported as theorems with their proofs, through OpenTheory or HOL4's own theory files, and checked by our kernel again | Nothing. The logic is the same, so the proof is replayed, not believed |
| **A different logic** | Rocq, Lean | The statement is translated into HOL, and the other prover's kernel checks the original proof | That prover's kernel, and the translation of the statement |

**HOL4 comes for free.** Under option A, below, HOL4's theories are already native, so every proof in `hol/` stays usable and is
not ported. Under option B they are imported and checked again. A user can write a new proof in either form, and our format is a
choice, not a requirement.

**Rocq is harder, because its logic differs.** Rocq's logic is dependent type theory, and it is constructive by default, so its
proofs cannot be replayed step by step in HOL. They can still be accepted, on these terms:

- **Rocq's kernel checks the proof,** with `coqchk` run on the compiled files, at a pinned version. The trust report names it, as it
  names any axiom: "rests on Rocq 9.x's kernel". This is loud, as in [Strict](#strict). It is not hidden.
- **Only statements that translate exactly are accepted:** a fragment whose meaning is the same in both logics. That covers natural
  numbers, integers, booleans, lists, records, plain inductive types, and first-order statements about them. A statement outside
  it, such as one quantifying over `Prop` or one using universes, is refused, not approximated.
- **The translation of the statement is the risky part,** not the proof. A wrong translation proves something other than what is
  claimed. So the translator prints both versions side by side for review, and examples on both sides check that the definitions
  compute the same answers. That is what the old Rocq specification and the C VM did for each other, over 20,571 vectors.
- **Re-checking without Rocq is a later option,** through a shared format such as Dedukti, which can express both logics. It would
  replace "rests on Rocq's kernel" with "rests on our checker", for the proofs it can translate.

Lean fits the same row as Rocq.

## Options for getting there

| | What | For | Against |
|---|---|---|---|
| **A. A front end over HOL4** | The readable language elaborates to HOL4 terms and tactics, and HOL4's kernel checks | Every proof in `hol/` stays valid, nothing about the logic changes, and it is the smallest start | HOL4's kernel is not the verified one, and the front end lives inside HOL4's build and limits |
| **B. Our own system on a Candle-style kernel** | A, plus our own verified kernel in CakeML, with HOL4's theories imported through OpenTheory | The strict side is complete: a proved kernel, a separate checker | Much larger. Importing HOL4's libraries is real work, and keeping the two in step is ongoing work |
| C. Lean, or a new dependent type theory | | Lean 4 is the closest existing tool to "readable by a programmer" | The compiler, the VM and CakeML are proved in HOL. Moving logic means proving all of it again |

**Recommendation: A, designed so that B is a change of kernel and not of language.** The language, the proof style, the trust
report and the round-tripping printer are what a reader sees, and all of them can be built over HOL4's kernel first. Since the logic
is HOL's either way, moving to a verified kernel later changes nothing a user writes. The first test of the whole idea: rewrite one
real theory from `hol/`, say `isolationScript.sml`, in the new style, and show it to a programmer who has never used a prover.

## Order

1. **The surface language:** `spec` functions, theorems with `requires` and `ensures`, loop invariants and `have` steps, with the grammar written down and the parser and
   printer round-trip proved. Its syntax follows Fahr's, where Fahr's is decided.
2. **The elaborator to HOL4,** checked by HOL4's kernel. Port `isolationScript.sml` and test it on programmers. Done: ported, and the readability test passed, 2026-11-21.
3. **Rendering:** folded views, goal-by-goal HTML, and the generated trust report, replacing TRUST.md's hand-kept parts. Begun
   2026-11-21: [`fpRender.sml`](../../prover/fpRender.sml) renders a proof file as one page, with the proofs folded, the goal of
   each step, and each theorem's oracles, axioms and definitions. TRUST.md is generated (`make trust`, from `TRUST.in.md` and
   the built theories): each theorem it cites is linked where it is, checked to be proved and to rest on no oracle or axiom, and
   printed in full at its end with the definitions its statement uses, linked; `make test` fails if it is out of date. Its claims and its gaps are still written by hand. A HOL4 script
   renders goal by goal too ([`fpScript.sml`](../../prover/fpScript.sml)): its proofs split into steps by HOL4's `TacticParse`, replayed
   with `goalFrag`, and each step shown with its goals in the surface syntax; all 24 of `isolationScript.sml`'s replay to the end.
4. **Leaf automation** that states what it closes, and error messages in the source syntax. Port the VM proofs.
5. **Certificates** and a separate checker: [certificates.md](certificates.md), OpenTheory articles written by HOL4's logging kernel and
   checked by CakeML's proved article reader.
6. **The verified kernel,** option B, if step 2's limits are reached.
7. **Proofs about Fahr programs,** with Fahr's semantics as definitions in the same language.
8. **Rocq proofs,** for the fragment that translates exactly, checked by Rocq's kernel and named in the trust report. HOL4 needs no
   step of its own: it is native under option A, and imported with the certificates of step 5 under option B.

## Problems still open

- **Declarative proofs are longer.** Isar proofs run longer than scripts. Writing the obvious steps costs the writer time and
  saves the reader time. How much automation can fill gaps without making steps unclear is the core design question, and only a
  port of real proofs will answer it.
- **A theorem is not really a function.** In HOL it is a fact, not a value that runs, unlike in Lean. The function shape is how it
  is written, chosen because programmers already read contracts. A programmer may still expect to run a proof, so the prover says
  plainly what runs: the `spec` functions, the programs and their `example`s.
- **Readable is not the same as understood.** A programmer can follow every step of a proof about a definition that does not say
  what they think it says. Executable definitions and checked examples narrow this gap. Nothing closes it.
- **Notation is a trade-off, not a fix.** Keywords read well in statements and badly in long formulas. The mathematical display
  helps specialists, but two views of one term may confuse beginners.
- **The front end's own correctness.** In option A it is untrusted, so a bug in it makes proofs fail, not false. The exception is
  the printer: a printer that misprints a checked statement misleads a reader. That is why its round trip is proved, not tested.
- **Size.** A usable prover is a large project, even over an existing kernel. This page is the reason to start one, not a plan
  that fits in the HOL4 rewrite.
- **The name** is not chosen.
