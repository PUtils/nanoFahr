# The prover, first slice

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
| [`fpRender.sml`](fpRender.sml) | **A proof file as a page to read,** one HTML file with no scripts: what is claimed first, each theorem with what it rests on and the definitions its statement uses, then the proofs folded, each step showing the goal it was given as the proof ran |
| [`isolationFpCheckScript.sml`](isolationFpCheckScript.sml) | **Fails the build unless the port states exactly what the original states,** compared as HOL terms, and rests on no oracle or axiom |
| [`vmStep.fp`](vmStep.fp), [`vmHost.fp`](vmHost.fp), [`vm/`](vm/) | **[`hol/vm/vmStepScript.sml`](../hol/vm/vmStepScript.sml) and [`vmHostScript.sml`](../hol/vm/vmHostScript.sml), written in the surface language,** their theories and their checks, as for `isolation`; they need CakeML's heap, so they build in their own directory |
| [`roundtrip.md`](roundtrip.md) | **The round trip of the printer and the parser, proved:** what is proved, how, and what it leaves |
| [`proof/`](proof/) | The syntax tree, lexer, printer and parser as HOL definitions, and the proof that `parse_file (print_file f) = SOME f` |
| [`test/sameScript.sml`](test/sameScript.sml) | **Fails the build unless `fpSyntax.sml` prints and parses as the proved functions do,** on random trees and both `.fp` files |
| [`test/roundtripScript.sml`](test/roundtripScript.sml) | The printer and parser: files, random trees, and every checked statement printed and read back |
| [`test/errorsScript.sml`](test/errorsScript.sml) | Twenty-four wrong files, each refused at the right line for the right reason |
| [`test/syntax.fp`](test/syntax.fp) | The design's examples, sets, arrays and loop invariants included, in this grammar |
| [`test.sh`](test.sh) | Builds all of it from clean and runs every test: about four minutes without the VM port, an hour and a half with it on a loaded 16 GB machine, most of it the needed-facts check rerunning the VM's code |

```
HOLDIR=/path/to/HOL ./test.sh
```

It needs `hol/`'s theories built (`cd ../hol && Holmake isolationTheory`, under a minute), and for the VM port `CAKEMLDIR` and
`hol/vm`'s (`cd ../hol/vm && Holmake vmStepTheory`, about twenty minutes).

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
That found two in `isolation.fp`, `element` in `read_bytes_exact` and `charged` in `module_off_traps`, now gone. microFahr's
`mfc --proofs` still writes one fixed list of facts for every loop check, so its proofs fail this check until it writes the
facts each loop needs.

## The VM port, the rest of step 4

[`vmStep.fp`](vmStep.fp) is [`hol/vm/vmStepScript.sml`](../hol/vm/vmStepScript.sml), the first of the VM's theories: one pass of
`vm_step` against one machine step, when the machine has stopped, has no fuel or has a pc past the code, and the lemmas about
addresses, stores and loads that the per-instruction theories use. [`vm/vmStepFpCheckScript.sml`](vm/vmStepFpCheckScript.sml)
fails the build unless every one of the original's 70 theorems and definitions, 31 of them those HOL generates for its record
`hblk`, is the same HOL term in the port, with the port's types and constants renamed to the original's; and unless no theorem
rests on an oracle or an axiom. The port proves nine theorems more: five the original keeps local (`shl3`, `load_st`,
`readable_st_byte`, `dec1`, `nums`) and four it keeps inside a tactic (`not_written`, `frame_update`, `rep_set_status`,
`rep_set_fuel`). The original's four local lemmas about flags and addresses (`flag`, `addr_ne`, `and01`, `or01b`) are not
needed: the check of each `by` found the VM's code runs without them.

The design page's own example of an unreadable proof is in it. `wr_facts` says that a word the step does not write is none of
the words it writes. This was the proof:

```
  rw[wr_def] >> CCONTR_TAC >> gvs[] >>
  FIRST [qpat_x_assum `!i. _ = _ + _ ==> _` (qspec_then `0` mp_tac) >> simp[] >> NO_TAC,
         qpat_x_assum `!i. _ = _ + _ ==> _` (qspec_then `i` mp_tac) >> fs[] >> NO_TAC,
         qpat_x_assum `!j. _ = byte_align (n2w j + h.sb) ==> _` (qspec_then `j` mp_tac) >> fs[] >> NO_TAC,
         ...
```

This is the port's:

```
    have not (a in ctrl(k))    by use(wr);
    have forall num i where i < 16 implies a != r + shift_left(to_word(i), 3)    by use(wr);
    have a != r    by at(0), simplify();
    have forall num j where j < p.mem_size implies byte_align(m + to_word(j)) != a    by use(wr);
    have forall num j where j < 24 + p.io_cap implies byte_align(h.sb + to_word(j)) != a    by use(wr);
    have forall num j where j < 16 + p.io_cap implies byte_align(h.ob + to_word(j)) != a    by use(wr);
    // The first 24 and the first 8 bytes of the buffers are among those.
    by arith();
```

Each line states one of the words the step writes and says it is not `a`, by the definition of `wr`; `at(0)` is the register
`r + 0`. Where the original hid an idea in a tactic, the port names it: the three VM steps are each the machine's step stated,
the facts of the control block the VM reads, the VM's code run (`run_vm`), and then two lemmas the original did not have,
`rep_set_status` and `rep_set_fuel` (writing one control word keeps `rep`, for the state with that field changed), with
`frame_update` for what changed. `stores_load` is three cases a reader can follow, where the original was a nest of
`qpat_x_assum` and `Cases_on` over goals the text never shows.

**What the language needed, and got.** A record declaration, `struct hblk { ... }`, as microFahr writes one. String literals,
for CakeML's `«host»`. Numbers as type arguments, `word_lab<64>`. These three changed the syntax tree, and
[`proof/`](proof/) proves the round trip with them. And, in the elaborator only: `x in l` of a list; `-x` on words; a theory's name
before a name two theories define, `ffi.ExtCall`, `panSem.Return`; type names chosen by their number of arguments, so `state`
is the machine's and `state<64, 'a>` Pancake's; `to_word64(n)` and `resize_to_word64(w)`, the design's named conversions; library
names (`shift_left`, `power`, `uncurry`, `arbitrary`, `map_update`, ...) and library facts named as words; the methods `bits`,
`compute`, `at`, `substitute`, `split_cases`; and methods and facts a theory adds for its own goals.
[`vm/vmStepFpScript.sml`](vm/vmStepFpScript.sml) adds `run_vm`, which is [`hol/vm/vmTacsLib.sml`](../hol/vm/vmTacsLib.sml)'s
`run_tac`, the automation the original uses, with `funs`' call lemmas; and it adds two CakeML lemmas on bytes at 64 bits.

**What it cost.** One long session, most of it on three things. Plain rewriting, which `substitute` is, cannot use a negated
`exists`: HOL turns `not (exists i where P)` into a rule about `P`, which never matches the `exists` in an `if`. Stating the
condition as `(exists i where P) == true` does. The simplifier reorders sums, `mb + ea + k` into `ea + mb + k`, so a lemma about
the first stops applying; `use`, which does not reorder, does. And HOL proves the last case of a split first and builds each
case's theorem as soon as it closes, so a slow `have` can look like a slow step after it; the elaborator's `verbose` switch,
which prints each step and each rerun of the needed-facts check with its time, found that. And the needed-facts check is slow
on a VM step: `run_vm` without a fact it needs splits at every `if` of the VM's code. Run again without a fact, it is bounded in
rounds, twice what the step took and twenty more, so the check takes minutes, not hours, and gives the same answer on every
machine; a bound can only keep a fact, never refuse one. The check also caught a statement that was equivalent and not the same:
HOL's `‖` groups to the right, and the port's `imm_word` grouped it to the left.

**What it does not show.** The three VM steps read as steps, but their middle, the VM's code run, is one `run_vm` whose facts
are named and checked as needed and whose work is not shown: a reader learns which facts the run uses, not what the code does.
The call lemmas it applies are fixed in the method, not named in the `by`. The host's record is built as `arbitrary with
{ h_word = ..., h_bytes = ... }`, which is HOL's `<| ... |>` but reads as less than it is. A few facts keep HOL's names, as
`state_component_equality`. No programmer has read this port. The per-instruction theories, `vmOpT*`, `vmHostIo` and the rest, are
not ported.

### vmHost

[`vmHost.fp`](vmHost.fp) is [`hol/vm/vmHostScript.sml`](../hol/vm/vmHostScript.sml): calling `has_cap`, `copy` and `zero` from
`vm_step`, the byte arrays a foreign call reads and writes, and the foreign call itself.
[`vm/vmHostFpCheckScript.sml`](vm/vmHostFpCheckScript.sml) checks all 20 of the original's theorems the same way, with `vmStepFp`
renamed to `vmStep`. The port proves 16 more: ten the original keeps local, `add_offset` in place of its `off_add`,
`write_bytearray_cons`, and an `_n` lemma under each of the four `write_bytearray` theorems. The language and the elaborator
are as they were for vmStep, except for one fix the user approved: a number used as a word whose size is a type variable is
`n2w` of it.

`host_word_bytes` says a byte outside the scratch words reads the same after the word call. This was the proof:

```
  DEP_REWRITE_TAC [write_bytearray_other, stores_other] >> simp[readable_stores] >> rpt conj_tac >> rpt strip_tac >>
  FIRST [qpat_x_assum `!j. j < 8 ==> _ <> NONE` (qspec_then `i` mp_tac) >> fs[] >> NO_TAC,
         ...
         qpat_x_assum `!j. j < 24 ==> u <> _` (qspec_then `i + 16` mp_tac) >> fs[off_add] >> ONCE_REWRITE_TAC [WORD_ADD_COMM] >> simp[] >> NO_TAC]
```

This is the port's, after it names the four stores `S1` to `S4`:

```
    write_bytearray_other(bs, ob, u, S4, dm, be)    by simplify(readable_stores);
    stores_other(0, 8, S3, dm, be, ob, 0, u)    by simplify(readable_stores);
    // The third and second stores write bytes 16 to 23 and 8 to 15 of the scratch block.
    have forall num i where i < 8 implies mem_load_byte(M, dm, be, sb + to_word(i + 16)) != None    by strip, at(i + 16), arith();
    have forall num i where i < 8 implies u != sb + to_word(i + 16)    by strip, at(i + 16), arith();
    stores_other(0, 8, S2, dm, be, sb + 16, v3, u)    by substitute(add_offset), simplify(readable_stores);
    ...
```

Each store and the answer is one lemma call, peeled from the outside in, and each instance the original found with a
`FIRST` over the hypotheses is a `have` that says which bytes it is about.

**What it does not show.** The four `write_bytearray` theorems are by induction on a list, and `decreases` takes only a `num`.
So each is proved as an `_n` lemma, by induction on the length, followed by a one-line theorem. Induction on a list
(`decreases bs`, with arms `NIL` and `CONS(b, rest)`) would read better. It would be new syntax, so it is left for the user to
decide. `simplify` with a definition did not rewrite the `SUC n` that `cases(n)` leaves, so `rb_num` and `stores_n` use a
`match` with a `k + 1` arm; why is not yet known. `vmHostIo` is not ported.

## Limits of this slice

- The page shows the goal before each step. The induction hypothesis of a proof with `decreases` is not among its `have`s, because
  it is held for calls, not as a fact, so a step that calls the theorem on `k` does not show it. The trust report is per file: what
  each theorem rests on, and the definitions its statement uses. It does not yet replace TRUST.md's hand-kept parts.

- Calls with arguments take a theorem of the same file in its declared order, and one of an imported theory in the order of its
  outer `forall`, which its statement shows but does not name.
- `decreases` takes a `num` parameter, and the proof is one `match` on it with arms `0` and `k + 1`.
- The type variable is `'a`, not `'w`, because the original's statements use `'a` and the comparison is exact.

## Used by microFahr

microFahr's `mfc --proofs` writes the `spec`, `theorem` and `example` items of a `.mfahr` file to a `.fp` file, line for line, with
the functions inside its semantics' slice as data, and its `make proofs` hands that file to this elaborator, importing the slice's
theories. The first program proved that way is `examples/sum_to.mfahr`, a loop summing 1 to n. Its proof is what added
`have exists` naming its witnesses, calls of imported theorems with arguments, and the `arith(facts)` and `algebra` methods.
