<h1><img src="../logo/fahr-prover-mark.svg" alt="" height="32"> Certificates: proofs a separate checker can check</h1>

**Status: in progress, 2026-11-21.** Step 5 of [the prover's design](prover.md#order). The writer and the checker are built,
[`certificates/`](../../certificates/) writes an article for every theory of `hol/`, and what is left is the translation of HOL4's
library into OpenTheory's standard names, described below.

The prover's rule is de Bruijn's: trusting a result should mean trusting a checker short enough to read, not the system that
produced it. Today every theorem here is checked by HOL4's kernel as it is proved, and by nothing else. A certificate is the proof
written out, step by primitive step, in a file another program can check on its own.

## The pieces, and where they come from

| | What | Where |
|---|---|---|
| **The format** | OpenTheory articles: a small stack machine whose commands are HOL's primitive inference rules, definitions and axioms. Open, documented, and read by more than one tool | [opentheory.gilith.com](http://www.gilith.com/opentheory/article.html) |
| **The writer** | HOL4 built with its logging kernel, `bin/build --otknl`. Under it, `Logging.start_logging`, `export_thm` and `stop_logging` write an article for the theorems named, every primitive step included | `$HOLDIR/src/opentheory` |
| **The checker** | CakeML's OpenTheory reader: an article checker built on the Candle kernel and compiled by CakeML. `reader_sound` proves that every theorem it reports follows, in HOL's set-theoretic semantics, from the assumptions it reports | `$CAKEMLDIR/examples/opentheory` |

So the checker is not trusted the way HOL4's kernel is: it is proved, down to its machine code, with the same CakeML stack the VM's
runner rests on. What is left to trust is HOL's semantics and CakeML's compiler theorem, both already in TRUST.md.

## What a certificate says, and what it does not

An article proves each exported theorem from the **assumptions** it reports, which are theorems it was not given proofs for. Under
the logging kernel a theorem of an ancestor theory that was not itself logged arrives as an assumption. So the useful certificate
is one whose assumptions are only the axioms and definitions everyone shares: the whole ancestry logged, HOL4's library included,
or the library's own articles checked first and their theorems taken as the next one's assumptions, as OpenTheory packages do.

The report the checker prints is the certificate's meaning: these theorems, with these statements, from these assumptions. The
trust report can then say, for each theorem, "checked by HOL4's kernel" and "checked again by the proved article checker", and
list any assumption that is not an axiom.

## What is built, and what was learned

- **The writer.** HOL4 at the pinned commit, built with `bin/build --otknl` in its own directory, writes a theory's raw article
  with `Holmake ./NAME.art` when its Holmakefile names the target. [`certificates/articles.sh`](../../certificates/articles.sh)
  does that for every theory of `hol/` in a copy of it under `build/certificates/hol`. `isolation.art` is 10 MB: 189,419 primitive
  inferences behind its 31 theorems, written in two minutes.
- **The checker.** CakeML's reader and `reader_sound` build in 22 minutes, and
  [`certificates/reader/`](../../certificates/reader/) compiles it to Arm64 in the logic, through `backend_arm8_cv`, as the runner
  is compiled: `reader_compiled`, in under three minutes.
- **The reader starts from almost nothing:** the types `bool`, `ind` and functions, the constants `=` and `@`, and HOL's three axioms.
  Every other constant, the connectives included, must be defined by an article, under OpenTheory's standard names. It checks
  OpenTheory's own `bool-def` article, and prints its context: exactly the three axioms.
- **So HOL4's articles need translating** into those names: HOL4's constants renamed through its interpretation, `hol4.int`, and
  HOL4's own definitions of the connectives, and its primitive `==>`, matched to the standard ones. HOL4's build does this with the
  `opentheory` tool when built with `--otknl`. Built with Poly/ML, the tool ran for nine hours on the first step without finishing;
  built with MLton, its authors' default, it reads articles more than twice as fast. Whether the translation finishes is the open
  question now.
- **What the chain will be:** OpenTheory's standard library from the three axioms, then HOL4's library translated, then this
  repository's theories, read by the reader as one stream. A short script then checks that every axiom the reader reports is one of
  the three, or a theorem an earlier article proved.

## Order

1. **Build the writer:** a second HOL4, the pinned version, built with `--otknl` in its own directory. The first stays as it is.
2. **One small theory end to end:** log `isolationScript.sml`'s theorems, build CakeML's reader, check the article, and compare the
   statements it reports with HOL4's.
3. **The ancestry:** decide between logging HOL4's library too and checking it as packages, by what the first article's assumptions
   turn out to be.
4. **All of `hol/`, then `hol/vm`:** a `make certificates` that writes and checks every article, and the trust report's column.

## Problems still open

- **Size.** Articles are as large as proofs are long. Automation that rewrites a large term writes every step; the VM's proofs may
  give articles of gigabytes. Checking time grows with them.
- **Names.** OpenTheory names constants by package, and HOL4's `OpenTheoryMap` covers its core library, not this repository's
  constants: they need names of their own, such as `nanofahr.machine.step`.
- **The logging kernel is maintained less than the standard one,** and may not build or may be slow at this HOL4 version. Step 1
  finds out.
