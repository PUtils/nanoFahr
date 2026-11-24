<h1><img src="../logo/fahr-prover-mark.svg" alt="" height="32"> Certificates: proofs a separate checker can check</h1>

**Status: in progress, 2026-11-23.** Step 5 of [the prover's design](prover.md#order). The writer and the checker are built.
HOL4's base library, translated to OpenTheory's names and bridged to OpenTheory's base library, is checked by the proved reader
from HOL's three axioms alone: 31 articles of HOL4, 36 million lines, in 47 seconds. What is left is this repository's theories
and the rest of HOL4's library they rest on: words, integers, reals, floating point. Below.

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
- **The translation, without HOL4's packaging.** HOL4's own route, `opentheory info` over its whole library, ran for over
  ten hours of CPU without finishing. [`certificates/chain.py`](../../certificates/chain.py) does it instead, as one stream for
  the reader: names translated by `hol4.int`; each theorem an article exports kept in the reader's dictionary, and a later
  article's assumption of it turned into a reference to it (or, for an instance, a `subst` step the reader checks); a
  constant's definition that only appears as an assumption made into its definition; HOL Light's construction constants, which
  OpenTheory's packages each define, made local to the article that defines them. Nothing here is trusted: a wrong reference
  makes a later inference fail, never succeed wrongly, and an assumption nothing proves stays an `axiom` command, which the
  reader rejects unless it is one of the three axioms. The reader checks OpenTheory's base library this way in three seconds:
  1,308 theorems from exactly the three axioms.
- **The bridge.** What HOL4's articles assume and neither base nor an earlier article proves, 116 statements for HOL4's base
  library, is proved from base's theorems by [`certificates/bridge.sml`](../../certificates/bridge.sml), run under HOL4's
  logging kernel, so that its proofs are articles too. Most are HOL4's theorems about the connectives, proved by a tautology
  prover that cites base alone, by unfolding base's definitions, or by Metis; thirteen are HOL4's own proofs from
  `prove_base_assums`, adapted ([`bridge-proofs.sml`](../../certificates/bridge-proofs.sml)). Where a proof leans on one of
  boolTheory's theorems, that theorem is the next round's goal; [`bridge.sh`](../../certificates/bridge.sh) runs rounds until
  none is left, three rounds for HOL4's base library.
- **A reader that checks as it reads.** CakeML's reader reads all of its input before it checks any of it, and ran out of a
  3.5 GB heap on that stream. [`certificates/reader/readerStreamProgScript.sml`](../../certificates/reader/readerStreamProgScript.sml)
  is CakeML's reader with that one change: an article named on the command line is read a line at a time, each line checked
  before the next is read. It is proved as the original is, `reader_semantics`, that the program does what the HOL function
  `reader_main` says, so `reader_sound`, proved of `reader_main`, holds of it unchanged. What is new is the proof that checking
  line by line is checking all the lines (`readLines_readLines1`, `readLines1_APPEND`), and that the file is closed again
  however the checking ends (`read_file_spec`). Compiled to Arm64 in the logic as before, it checks the stream in 1.4 GB.
- **What the stream needed besides.** HOL4's own type `itself` and a few of boolTheory's constants are defined by no article;
  the chain defines them before their first use, by definitions the reader checks (`itself` as HOL4 defines it, the
  one-element subset of a type variable). `RES_ABSTRACT`, which HOL4 specifies, the bridge defines.
- **Words, integers and five of `hol/`'s theories, checked.** The stream goes on past HOL4's base library: its words and
  integer theories, each behind a bridge of its own, then `hol/`'s machine, theorems, encoding, isolation and file theories.
  The reader checks it all, 734 MB, in 113 seconds and 3.1 GB, from the three axioms alone, and
  reports 626 theorems. The bridges prove the lemmas those libraries take from code HOL4 runs as it loads: the ring
  normalizer's semiring lemma, by induction on the exponent, and Omega's two negated division lemmas.
  Still to come are reals and floating point (`floatSpec`, `floatRound`, `floatWord` and what uses them), which need
  OpenTheory's real package and a bridge of their own.
- **What the chain will be:** OpenTheory's standard library from the three axioms, then the bridge, then HOL4's library, then
  this repository's theories, read by the reader as one stream, with the reader's context showing only the three axioms.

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
