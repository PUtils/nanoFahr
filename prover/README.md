<h1><img src="../docs/logo/fahr-prover-mark.svg" alt="" height="32"> The prover, first slice</h1>

The readable proof language of [the design](../docs/design/prover.md), built as its option A: a front end that elaborates to
HOL4 terms and tactics, so every theorem is made by HOL4's kernel. This slice is steps 1 and 2 of the design's order: the
surface language, its parser and printer, and the elaborator, tested by porting one real theory.

```
theorem host_unreachable_without_capability(floatops fo, hosts<'a> h1, hosts<'a> h2, prog p, state s, 'a w)
    requires not granted_host_call(p, s)
    ensures  step(fo, h1, p, s, w) == step(fo, h2, p, s, w)
{
    match (fetch(p, s.pc)) {
        None => { by rewrite(step); }
        Some(i) => {
            // Whatever i is, it is not a call through a granted capability.
            exec_host_free(fo, h1, h2, p, s with { fuel = s.fuel - step_cost(p, s.pc) }, w, i)    by use(granted_host_call);
            by rewrite(step);
        }
    }
}
```

## What is here

| File | What it is |
|---|---|
| [`grammar.md`](grammar.md) | **The grammar,** and what of it the elaborator takes |
| [`fpSyntax.sml`](fpSyntax.sml) | The syntax tree, lexer, parser and printer. Knows nothing of HOL |
| [`fpElab.sml`](fpElab.sml) | **The elaborator:** types, names, terms, definitions, and proofs as tactics; and the printer from HOL terms back to the surface |
| [`isolation.fp`](isolation.fp) | **[`hol/isolationScript.sml`](../hol/isolationScript.sml), written in the surface language:** all 27 theorems and 5 definitions |
| [`isolationFpScript.sml`](isolationFpScript.sml) | Hands `isolation.fp` to the elaborator, as the theory `isolationFp`, and renders it as `../build/prover/isolation.html` |
| [`fpScript.sml`](fpScript.sml), [`isolationPageScript.sml`](isolationPageScript.sml) | **A HOL4 script read goal by goal:** each `Theorem`'s proof split into its steps by HOL4's `TacticParse`, replayed with `goalFrag` from the built theory, and rendered with the goal before each step, in the surface syntax. `isolationPageScript.sml` writes `../build/prover/isolationScript.html` |
| [`pages/`](pages/) | **Every script of `hol/` read goal by goal**, each in a build of its own: `python3 gen.py && Holmake holIndexTheory` there writes `../build/prover/hol/`, with an index. It needs `hol/` built. 303 of its 304 proofs replay to the end |
| [`fpRender.sml`](fpRender.sml) | **A proof file as a page to read** (and, with `write_program`, a program with its proofs, as microFahr's `make proofs` writes for each program), one HTML file with no scripts: what is claimed first, each theorem with what it rests on and the definitions its statement uses, then the proofs folded, each step showing the goal it was given as the proof ran |
| [`isolationFpCheckScript.sml`](isolationFpCheckScript.sml) | **Fails the build unless the port states exactly what the original states,** compared as HOL terms, and rests on no oracle or axiom |
| [`roundtrip.md`](roundtrip.md) | **The round trip of the printer and the parser, proved:** what is proved, how, and what it leaves |
| [`proof/`](proof/) | The syntax tree, lexer, printer and parser as HOL definitions, and the proof that `parse_file (print_file f) = SOME f` |
| [`test/sameScript.sml`](test/sameScript.sml) | **Fails the build unless `fpSyntax.sml` prints and parses as the proved functions do,** on random trees and both `.fp` files |
| [`test/roundtripScript.sml`](test/roundtripScript.sml) | The printer and parser: files, random trees, and every checked statement printed and read back |
| [`test/errorsScript.sml`](test/errorsScript.sml) | Seventeen wrong files, each refused at the right line for the right reason |
| [`test/syntax.fp`](test/syntax.fp) | The design's examples, sets, arrays and loop invariants included, in this grammar |
| [`test.sh`](test.sh) | Builds all of it from clean and runs every test, in about four minutes |

```
HOLDIR=/path/to/HOL ./test.sh
```

It needs `hol/`'s theories built (`cd ../hol && Holmake isolationTheory`, under a minute).

## What is proved, what is checked, what is tested

- **Proved, by HOL4's kernel:** the 27 theorems of `isolation.fp`. The elaborator builds each goal and a tactic, and HOL4 runs
  the tactic; nothing the elaborator does can make a false theorem. No `cheat`, and the check fails the build if any theorem
  rests on an oracle or an axiom.
- **Checked, on every build:** each statement of the port is the same HOL term as the original's, up to bound variable names
  and which outer variables are quantified (the port quantifies every parameter; the original leaves some free, which HOL reads
  the same way). Definitions are compared clause by clause, up to renaming the variables HOL names itself. A port that
  proves a different statement, even an equivalent one, fails: swapping two `requires` was tried, and was caught.
- **Proved, by HOL4's kernel:** that the printer and the parser round-trip. For every tree the printer prints,
  `parse_file (print_file f) = SOME f`, of the printer, lexer and parser written as HOL definitions in [`proof/`](proof/); see
  [`roundtrip.md`](roundtrip.md). The proof found two things the printer printed that did not read back, an assignment to a `match`
  or an `if` and a name that is not a name, and the printer now refuses them.
- **Tested, on every build:** that `fpSyntax.sml` is those definitions. It is the code that runs, and is not extracted from HOL: 80
  random files, every item of `isolation.fp` and `syntax.fp`, and `syntax.fp` as written are printed and parsed by both, and must
  agree. And the third round trip, which the proof does not cover: every statement of `isolation`, `theorems` and `encoding`, and
  111 of `machine`'s 115, prints in the surface syntax and elaborates back to the same HOL term. That test found a real bug: HOL's
  `strip_pair` flattens `((a, b), c)`, and the printer, using it, printed a different statement. The tests of before still run too:
  `isolation.fp` and `syntax.fp` parse, print and parse to the same tree, and 3000 random trees print and parse back to themselves.
- **Not yet elaborated:** programs, loops and their invariants (parsed and printed only: that is step 7), `in`, `subset`,
  sets, arrays, nested patterns. The four `machine` definitions that do not read back need patterns, `let` of a function, and typed
  conversions such as `resize` to a named size; they are listed by the test.

## How it is built

**The surface follows the design.** `spec` functions, `theorem name(params) requires ... ensures ... { }`, `have X by Y;`,
lemmas used as calls, `if` and `match` as case splits, induction as a call to itself with `decreases`, `example { assert ...; }`
checked by evaluation. `and`, `or`, `not`, `implies` are words, and library names are words (`Some`, `first`, `to_num`, `element`).

**Statements are elaborated literally.** Types are inferred by unification, and each operator becomes one HOL constant chosen by
the types of its operands. What would be ambiguous is refused: `<` on words (signed or unsigned?), a word whose size nothing
fixes. While writing this, HOL's own parser read `0` and `+` in one of the elaborator's internal lemmas as integers, because
`intLib` was loaded: the kind of silent reading the design is about. The surface language cannot do that.

**Proofs are tactics, but stated.** Each `have` states its fact, each call states which lemma and arguments, and each `by`
names its facts and methods. A step that fails reports its line and the goal left, printed in the surface syntax:

```
isolation.fp:377: by rewrite(step), cases(x), rewrite(exec, is_float) did not finish. What is left:
      have   not is_float(FBin(f, n, n0, n1))
      ...
      to show goto(p, set_reg(s.regs, n, fbin_eval(f1, f, ...)), ...) == goto(p, set_reg(s.regs, n, fbin_eval(f2, f, ...)), ...)
```

**Ready for option B.** The syntax, parser and printer know nothing of HOL. The elaborator uses only HOL's kernel terms and types
and a handful of tactics (`gvs`, `rw`, `metis_tac`, `irule`, case splits); a Candle-style kernel in CakeML has the same logic, so
moving to it replaces those calls and leaves every `.fp` file as it is.

## What the port shows, and what it does not

The short proofs stay one line, as in the original, but say which facts they use. The longer ones read as steps: `read_confinement`
is now four case splits a reader can follow, where the original was `TRY (gvs[agree_def] >> NO_TAC)`, twice, around a `CASE_TAC`.
The design's first test, showing the port to a programmer who has never used a prover, has not been done.

**Leaf automation, the start of step 4.** `exec_agree` says that one instruction run on two states that agree leaves them
agreeing. It was a method pipeline run over all twenty instructions at once, and read no better than the script it replaced:

```
    have forall num a, num n where a + n <= p.mem_size implies load_le(s1.mem, a, n) == load_le(s2.mem, a, n)
        by strip, apply(load_le_agree), simplify(agree);
    have forall num a, num n where a + n <= p.mem_size implies read_bytes(s1.mem, a, n) == read_bytes(s2.mem, a, n)
        by strip, apply(read_bytes_agree), simplify(agree);
    // The rest is one case per instruction.
    by simplify(agree), cases(i), simplify(exec), rewrite(), simplify(in_bounds), split_pairs,
       simplify(goto, mem_write, write_bytes), rewrite(), simplify();
```

Now an arm of a `match` may name several cases, and is proved once for each, so the twenty instructions fall into groups that
hold for one reason, and each group's `by` names the facts of that reason. The automation still closes every leaf; the text now
says which leaf and with what:

```
    match (i) {
        // Halting changes the status only.
        Halt => { by simplify(exec, agree); }
        // These change registers and the pc, and keep memory as it is, so the two still agree.
        Li | Mov | Ext | Alu | FBin | FCmp | FUn | Jmp | Bnz | Jal | Jr => { by simplify(exec, goto_agree); }
        // Division traps on the same zero divisor in both, and otherwise is one of the above.
        Divu | Remu | Divs | Rems => { by simplify(exec), split_ifs, simplify(agree, goto_agree); }
        // A load inside the block reads bytes on which the two memories agree.
        Load(wd, a, b, imm) => {
            let ea = to_num(s1.regs(b) + sign_extend(imm));
            if (in_bounds(p, ea, width_bytes(wd))) {
                load_le_agree(width_bytes(wd), s1.mem, s2.mem, ea)    by arith(in_bounds);
                by simplify(exec, goto_agree);
            } else {
                by simplify(exec, agree);
            }
        }
        // A store writes the same bytes at the same place in both.
        Store => { by simplify(exec), split_ifs, simplify(agree, goto_agree, mem_write); }
        ...
    }
```

The groups were found with the elaborator itself: a block that fails for one case of its arm says which, `in the case
Store(...): ... did not finish. What is left: ...`, so a wrong grouping points at the instruction that does not fit. Each fact a
`by` names must also be needed: the elaborator runs the step again without each one, and refuses a fact it can do without.
That found two in `isolation.fp`, `element` in `read_bytes_exact` and `charged` in `module_off_traps`, now gone. What is not
done: the VM proofs, which step 4 also names, are not ported; and microFahr's `mfc --proofs` still writes one fixed list of
facts for every loop check, so its proofs fail this check until it writes the facts each loop needs.

## Limits of this slice

- A HOL4 script's page replays the script in order, from its built theory and ancestors: its own SML declarations run, and each
  theorem is replayed where it stands and bound under its name for the proofs after it, a `[local]` one from its statement. A `TRY`,
  `ORELSE`, `FIRST`, repeat or `>| [...]` is one step, with the goal before it, not the goals inside it. All 24 of
  `isolationScript.sml`'s proofs replay to the end, with no goal left, and `test.sh` fails if one does not; over all of `hol/`, 303
  of 304 do. The one that does not, `serialize_parse` in `fileScript.sml`, stops at a `suffices_by` whose tactic splits the goal,
  and its page says so.
- The page shows the goal before each step and, inside the `k + 1` case of a proof with `decreases`, the claim for `k` above it,
  marked "by induction". The trust report is per file: what each theorem rests on, and the definitions its statement uses.

- Calls with arguments take a theorem of the same file in its declared order, and one of an imported theory in the order of its
  outer `forall`, which its statement shows but does not name.
- `decreases` takes a `num` parameter, and the proof is one `match` on it with arms `0` and `k + 1`.
- The type variable is `'a`, not `'w`, because the original's statements use `'a` and the comparison is exact.

## Used by microFahr

microFahr's `mfc --proofs` writes the `spec`, `theorem` and `example` items of a `.mfahr` file to a `.fp` file, line for line, with
the functions inside its semantics' slice as data, and its `make proofs` hands that file to this elaborator, importing the slice's
theories. The first program proved that way is `examples/sum_to.mfahr`, a loop summing 1 to n. Its proof is what added
`have exists` naming its witnesses, calls of imported theorems with arguments, and the `arith(facts)` and `algebra` methods.
