# A prover a programmer can read

**Status: design, 2026-11-18. Nothing here is decided, and nothing is built.** It comes after the HOL4 rewrite and the first public
Fahr, and its surface syntax waits on Fahr's.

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
Lean 4 has a programming language for definitions and readable error messages. HOL Light and HOL4 have small kernels and the LCF
architecture. Candle is HOL Light's kernel, implemented in CakeML and proved sound. None of them puts all of this in one place,
and none is readable by a programmer as its first design rule.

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

**Definitions are programs.** They are written as functions in a syntax close to Fahr's, so a programmer reads them as code.
They run: a definition can be evaluated, and examples written next to it are checked, the way `theories/Examples.v` pinned down
what `add` computes in the Rocq version (kept under the tag `rocq-c-final`). Examples are part of the specification. A reader who does not follow the definition can still check
that it gives the answers they expect.

**Theorems read as sentences.** Keywords instead of symbols: `for all`, `exists`, `if … then`, `and`, `or`, `not`. No implicit
coercions. A conversion from number to word is a named function call, `to_word64(n)`, visible where it happens. Types are written
where a reader could guess them wrongly, and the elaborator requires them where an operator would otherwise be ambiguous, such as
`<` on words. Mathematical notation (`∀`, `→`) is a display option over the same terms, for readers who prefer it. It is not a
second language.

**Proofs are steps that state their facts.** The main style is declarative: each step says what it establishes, and `by` names
what it uses. The goal between steps is in the text, so the proof reads without the prover. Automation closes the gaps between
steps, and only those. The same `wr_facts` idea, for the register case:

```
definition writable(k, r, m, h, p, a: word64) -> bool =
     a in control_block(k)
  or (exists i: num, i < 16 and a == r + to_word64(i) * 8)
  or ...

theorem not_writable_means_not_a_register:
  for all a: word64,
    if not writable(k, r, m, h, p, a)
    then for all i: num, if i < 16 then a != r + to_word64(i) * 8
proof
  assume not writable(k, r, m, h, p, a)
  take any i: num with i < 16
  suppose a == r + to_word64(i) * 8
  then writable(k, r, m, h, p, a)       by definition of writable, choosing i
  which contradicts the assumption
end
```

Every line says something true and checkable on its own. A programmer who has never seen a prover can follow it. A specialist sees
a natural-deduction proof.

**Tactics still exist, but at the leaves.** Large proofs about the VM need automation that grinds through cases, as `leaf_tac` does
today. That is allowed under one rule: a step closed by automation must state what it proves, and a step it cannot close shows the
remaining goal in the source syntax, at the line that failed. Any proof, scripted or not, can be rendered as its sequence of goals,
in HTML for instance, so a reader can step through it without installing anything.

**Names are words.** The library uses `add_zero`, not `WORD_ADD_0`. Its commands are `simplify`, `cases`, `induction` and `use`,
not `fs`, `gvs` and `irule`. Short aliases may exist for experts typing, but the printer always writes the full name.

**Errors are about the proof.** A failure says which step, what was expected, what was there, and, where it can, what is missing:
"this needs `i < 16`, which is not among the facts here".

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

1. **The surface language:** definitions, statements and declarative proofs, with the grammar written down and the parser and
   printer round-trip proved. Its syntax follows Fahr's, where Fahr's is decided.
2. **The elaborator to HOL4,** checked by HOL4's kernel. Port `isolationScript.sml` and test it on programmers.
3. **Rendering:** folded views, goal-by-goal HTML, and the generated trust report, replacing TRUST.md's hand-kept parts.
4. **Leaf automation** that states what it closes, and error messages in the source syntax. Port the VM proofs.
5. **Certificates** and a separate checker.
6. **The verified kernel,** option B, if step 2's limits are reached.
7. **Proofs about Fahr programs,** with Fahr's semantics as definitions in the same language.
8. **Rocq proofs,** for the fragment that translates exactly, checked by Rocq's kernel and named in the trust report. HOL4 needs no
   step of its own: it is native under option A, and imported with the certificates of step 5 under option B.

## Problems still open

- **Declarative proofs are longer.** Isar proofs run longer than scripts. Writing the obvious steps costs the writer time and
  saves the reader time. How much automation can fill gaps without making steps unclear is the core design question, and only a
  port of real proofs will answer it.
- **Readable is not the same as understood.** A programmer can follow every step of a proof about a definition that does not say
  what they think it says. Executable definitions and checked examples narrow this gap. Nothing closes it.
- **Notation is a trade-off, not a fix.** Keywords read well in statements and badly in long formulas. The mathematical display
  helps specialists, but two views of one term may confuse beginners.
- **The front end's own correctness.** In option A it is untrusted, so a bug in it makes proofs fail, not false. The exception is
  the printer: a printer that misprints a checked statement misleads a reader. That is why its round trip is proved, not tested.
- **Size.** A usable prover is a large project, even over an existing kernel. This page is the reason to start one, not a plan
  that fits in the HOL4 rewrite.
- **The name** is not chosen.
