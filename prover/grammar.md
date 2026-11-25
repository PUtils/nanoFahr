<h1><img src="../docs/logo/fahr-prover-mark.svg" alt="" height="32"> The grammar</h1>

What [`fpSyntax.sml`](fpSyntax.sml) parses and prints. `{ x }` is zero or more `x`, `[ x ]` is an optional `x`, `a | b` is a choice,
and quoted text is literal. "Parsed" and "elaborated" are different: everything below parses and prints, and the last section
says what the elaborator takes.

## Words

```
name      = letter_or_ _ { letter | digit | _ } { ' }       not a keyword; w' is a name
tyvar     = ' letter { letter | digit | _ }                  'a
number    = digit { digit }
string    = " { any character but " and a line break } "      "host"; no escapes
comment   = // to the end of the line  |  /* ... */
```

Keywords: `spec theorem example assert requires ensures decreases invariant have by if else match return let in forall exists
where and or not implies true false with fn import for while contradiction read write subset struct`.

The `//` lines just above an item are its comment, and are kept by the printer. Other comments are dropped.

The printer prints a tree only if it reads back as that tree, which is [proved](roundtrip.md): it refuses names that are not
names, and an assignment or increment of anything but a name, a field or an element, as well as the forms the grammar cannot
write, such as a tuple of one.

## Files and items

```
file      = { item }
item      = "import" name { "," name } ";"
          | "spec" type name params block
          | "theorem" name params { clause } block
          | "example" block
          | "struct" name "{" { type name ";" } "}"                         a record: struct hblk { word64 tb; list<word64> caps; }
          | type name params { "requires" expr | "ensures" expr } block      a program function
clause    = "requires" expr | "decreases" expr | "ensures" expr              one ensures and at most one decreases
params    = "(" [ param { "," param } ] ")"
param     = { "read" | "write" } type name
```

## Types

```
type      = tyvar
          | name [ "<" type { "," type } ">" ] { "[" expr "]" }           num, word64, list<word8>, hosts<'a>, u8[H][W]
          | "fn" "(" [ type { "," type } ] ")" "->" type                  fn(num) -> word8; fn(a, b) -> c is fn(a) -> fn(b) -> c
          | "(" type "," type { "," type } ")"                            (word64, 'a)
          | number                                                        a numeric type: word_lab<64>, state<64, 'ffi>
```

## Expressions

Loosest first. Every binary operator but the comparisons groups as shown; comparisons do not chain.

| Level | Forms | Groups |
|---|---|---|
| 1 | `a implies b` | right |
| 2 | `a or b` | right |
| 3 | `a and b` | right |
| 4 | `not a` | prefix |
| 5 | `==  !=  <  <=  >  >=  in  subset` | none |
| 6 | `+  -` | left |
| 7 | `*  /  %` | left |
| 8 | `-a` | prefix |
| 9 | `f(a, b)`, `e.field`, `e[i]`, `e with { field = v, ... }` | postfix |

```
atom      = name | number | string | "true" | "false"
          | "(" expr ")" | "(" expr "," expr { "," expr } ")"            a tuple
          | "[" [ expr { "," expr } ] "]"                                  a list
          | "{" expr "|" expr "}"                                          a set
          | "match" "(" expr ")" "{" [ pat "=>" expr { "," pat "=>" expr } ] "}"
          | "if" "(" expr ")" expr "else" expr
          | "let" pat "=" expr "in" expr
          | ( "forall" | "exists" ) type name { "," type name } "where" expr
          | "fn" "(" type name { "," type name } ")" "=>" expr             a function
pat       = "_" | name | name "(" [ pat { "," pat } ] ")" | "(" pat "," pat { "," pat } ")"
          | number | name "+" "1"
```

The last five forms reach as far right as they can, so `forall num x where a implies b` is `forall num x where (a implies b)`. The
printer brackets them anywhere but at the top of an expression. Inside the bound expression of a `let`, `in` ends it; write
`(a in s)` there.

## Statements

Proofs and programs share one statement syntax; which statements are allowed depends on where they are.

```
block     = "{" { stmt } "}"
stmt      = "have" expr [ "by" reasons ] ";"          a fact, proved here, known afterwards
          | name "(" [ expr { "," expr } ] ")" [ "by" reasons ] ";"
                                                      a lemma used: its requires proved here, its ensures known afterwards
          | "by" reasons ";"                          the goal follows: last in its block
          | "contradiction" ";"                       the facts contradict each other: last in its block
          | "let" name "=" expr ";"                   a name for an expression
          | "if" "(" expr ")" block [ "else" ( block | if ) ]
          | "match" "(" expr ")" "{" { arm "=>" block } "}"
          | "assert" expr ";"                         in an example
          | "return" expr ";"
          | "while" "(" expr ")" loop block
          | "for" "(" simple ";" expr ";" simple ")" loop block
          | simple ";"
arm       = pat { "|" pat }                           Halt | Li | Mov: one block for several cases
simple    = type name "=" expr | expr ( "=" | "+=" | "-=" ) expr | expr ( "++" | "--" ) | name "(" [ expr { "," expr } ] ")"
loop      = { "invariant" expr } [ "decreases" expr ]
reasons   = reason { "," reason }
reason    = name                                      a fact (a theorem, or a definition by its name), or a method with no arguments
          | name "(" [ expr { "," expr } ] ")"        a method, given facts or a term
          | "with" expr                               the value for an exists
```

## What the elaborator takes

- **Items:** `import`, `spec`, `theorem`, `example`, `struct` (a HOL record type, by `Datatype`, its fields in order). A program function parses and prints, and the elaborator refuses it: proofs
  about programs are step 7 of [the design](../docs/design/prover.md).
- **Types:** `num`, `bool`, `int`, `word8` to `word64` (any `wordN`), `word<t>`, a number as a numeric type (`word_lab<64>`),
  `list<t>`, `option<t>`, `set<t>`, `fn`, tuples, and any
  datatype or record of an imported theory. Arrays are not elaborated yet.
- **Expressions:** all but `subset`, `e[i]` and `{ e | c }`. `x in l` of a list is that `x` is one of its items (`MEM`), and
  `x in s` of a set that `x` is a member. `-x` is on `int`, or on a word where what it is used as says a word. A string is a
  HOL `string` or a CakeML `mlstring` (`«host»`), by where it is used. Each operator is one HOL constant, chosen by the type of its
  operands, which must be known: `+` on `num` is `+`, on a word `word_add`. `<`, `/` and `%` on words are refused, as they could
  be signed or unsigned: write `unsigned_less`, `signed_less`, `unsigned_div`, `unsigned_mod`. A number takes its type from where
  it is used, and is a `num` if nothing says otherwise; a word whose size nothing fixes is refused. A `match` has one arm per
  constructor, or `_` for the rest, with names for the arguments. `r with { f = v }` of a base whose type nothing says, as
  `arbitrary` (HOL's `ARB`) is, is of the one record type in scope that has all these fields.
- **Names:** a parameter or bound name first, then the file's own definitions, then the imported theories, then the library.
  Library names are words: `Some`, `None`, `first`, `second`, `length`, `element`, `cons`, `to_num`, `to_word`, `bit`,
  `sign_extend`, `resize`, `update` (`update(x, v, f)` is `f` with `x` mapped to `v`), `to_int` (a `num` as an `int`), and
  the word comparisons above, `unsigned_greater`, `unsigned_greater_eq`, `shift_left`, `bit_and`, `bit_or`, `power`, `append`,
  `replicate`, `genlist`, `every`, `unwrap` (`THE`), `uncurry` (`fn (a x, b y) => e` of a pair, as HOL's `\(x, y). e`),
  `arbitrary`, `empty_map`, `map_update`, `map_lookup`. `to_word64(n)` and `resize_to_word64(w)`, for any size, are the
  conversions to a word of that size, for where nothing else fixes it. A name two imported theories define is refused; write
  the theory's, `ffi.ExtCall`. A type name is chosen among those in scope with as many arguments as it is given, so
  `state<64, 'a>` is Pancake's and `state` the machine's.
- **A `spec`** is lets, then one `return`. If the return is a `match` on a parameter, each arm is one clause of the definition.
- **A `theorem`** claims: for all its parameters, its requires (joined with `and`) imply its ensures. Every parameter must be
  used. With `decreases n`, the proof is one `match (n)` with arms `0` and `k + 1`, and a call of the theorem to itself, passing
  `k` for `n`, is the induction hypothesis.
- **Facts** are known from where they are proved on, one for each part of an `and`. An `exists` names its witnesses as written:
  after `have exists int t where P;`, `t` is a name, and `P` is known of it. The same holds for what a lemma call ensures.
- **Cases in a proof.** A `match` in a proof has one arm per constructor, or `_` for the rest. An arm may name several
  constructors, `Halt | Li | Mov => { ... }`, and a constructor's bare name stands for it with any arguments, unnamed. The
  block is proved once for each case it covers, so an arm groups the cases that hold for one reason and its `by` says which
  facts that reason is: the automation is used at the leaves, one group at a time, and the source states what each use closes.
  A failure in an arm for several cases, or in `_`, names the case, `in the case Load(wd, a, b, imm): ...`, before the goal
  left. Each pattern of an arm must be a case of what is matched, named once in the whole match.
- **A lemma call** passes its arguments in the order of the lemma's parameters. A theorem of an imported theory takes them in
  the order of its outer `forall`, and an implication under it is its requires.
- **Methods:** `simplify` (HOL's `gvs`, with the facts here), `rewrite` (`rw`, which also splits cases), `use` (`metis_tac`),
  `apply(L)` (`irule`), `forward(L)` (`drule_all`), `cases(e)`, `split_case`, `split_ifs` (every `if` in the goal into its
  cases, and nothing if there is none), `split_pairs`, `strip`, `arith` (`simplify` deciding
  linear arithmetic on `num` and `int` as it goes, then HOL's decision procedures), `algebra` (an equation of `int` polynomials
  that follows from the `int` equations here, by `INT_RING_TAC`; a goal that is not one is left as it is), `by_contradiction`,
  `bits` (a statement about words decided by its bits, `BBLAST_TAC`), `compute` (by evaluation), `at(e)` (each fact here that
  holds for all values, at `e`, simplified on its own), `substitute(facts)` (each left side by its right side, and nothing
  else), `split_cases` (every `if` and `match`, in the goal and in the facts). A `by` list runs its methods in order,
  each given the list's facts; a list of facts only is `simplify`. A block with nothing to close it ends with `simplify()`,
  then `use()`. The library facts `update` evaluates `update(x, v, f)(y)`; `if_true` and `if_false` decide an `if` whose
  condition is known; the rest name word facts (`to_word_plus`, `shift_left_is_times`, ...: `fpElab.sml`'s `library_facts`).
  A library name's definition is named by it: `by simplify(resize)` is by `w2w`'s. A theory may add methods and facts of its
  own, for its kind of goal (`fpElab.add_method`, `fpElab.add_fact`), as `vm/vmStepFpScript.sml` adds `run_vm`, which runs the
  VM's Pancake code, and two CakeML lemmas on bytes: they are named in the theory script, and their facts are checked as needed
  like any others.
- **Each fact a `by` names is needed.** After a step closes, it is run again without each of its facts in turn (a fact alone in
  the list, or one given to `simplify`, `rewrite`, `use`, `arith`, `split_pairs`, `substitute` or a theory's method), and it must fail without it. A `by` run for
  several goals, as in an arm for several cases, needs a fact if one of those goals does. A fact never needed refuses the
  theorem, at the line of the `by`: `charged is not needed here: the step closes without it`. So a `by` list is what the step
  uses, and a reader can trust it as that. The lemma of `apply` and `forward` is not checked, nor are methods.
