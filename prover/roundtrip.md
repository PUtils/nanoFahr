<h1><img src="../docs/logo/fahr-prover-mark.svg" alt="" height="32"> The round trip, proved</h1>

**Proved by HOL4's kernel,** in [`proof/fpPrintOkScript.sml`](proof/fpPrintOkScript.sml), with no `cheat`, oracle or axiom:

```
parse_print:  ⊢ ∀f. wf_file f ⇒ parse_file (print_file f) = SOME f
```

`print_file` is the printer, from a file's syntax tree to text; `parse_file` is the lexer and the parser, from text back to a
tree; `wf_file f` is when the printer prints `f`. All three are HOL definitions in [`proof/`](proof/), written to be
[`fpSyntax.sml`](fpSyntax.sml)'s functions, which are the ones that run. So for every tree the printer prints, the parser reads the
printed text as that tree, and nothing else: printed text has one reading, and two different trees never print alike.

**Decision (2026-11-20): the HOL functions are proved, and `fpSyntax.sml` is tested equal to them.** It is not extracted from HOL:
this HOL has no extraction to SML that would keep `fpSyntax.sml`'s speed and its error messages with line numbers, and replacing the
parser the elaborator uses is a larger change than this one. [`test/sameScript.sml`](test/sameScript.sml) checks, on every build,
that the two are the same functions, by evaluating the HOL ones.

## How it is proved

| Theory | What it holds |
|---|---|
| [`fpAst`](proof/fpAstScript.sml) | The tree, the printer and `wf`. The printer prints pieces, tokens and the white space between them; `render` joins them into the text `fpSyntax.sml` prints |
| [`fpLex`](proof/fpLexScript.sml) | The lexer, and `lex_render`: pieces in which no two tokens printed next to each other run together lex as their tokens |
| [`fpParse`](proof/fpParseScript.sml), [`fpParseItems`](proof/fpParseItemsScript.sml) | The parser: types, patterns and expressions; statements, items and files |
| [`fpRoundtrip`](proof/fpRoundtripScript.sml) | The parser reads the tokens of a printed type, pattern or expression as it, at every precedence level and whatever follows that does not continue it (`expr_rt`) |
| [`fpRoundtripItems`](proof/fpRoundtripItemsScript.sml) | The same for reasons, loop specs, statements (`stmt_rt`), items, and files with their comment lines (`file_rt`) |
| [`fpPrintOk`](proof/fpPrintOkScript.sml) | The printer never puts two tokens together that would run together, so the lexer reads its text as its tokens; and `parse_print` |

The parser is `fpSyntax.sml`'s recursive descent, as functions on token lists that return what they read and what is left. Where
one goes on after reading something, it checks that what is left is shorter than what it started with: that is how HOL knows it
terminates, and it always holds. `fpSyntax.sml` skips comments wherever it looks at the next token and keeps those just above an
item; `parse_file` reads each item with the comments taken out and goes on after the tokens it took, which is the same.

## What `wf` asks: when the printer prints

A tree prints, in `fpSyntax.sml` and in `wf`, when its names are names (a letter or `_`, then letters, digits and `_`, then primes;
not a keyword; not `_` in a pattern), its numbers are digits, a numeric type (`64` in `word_lab<64>`) digits with no arguments, its
strings without a `"` or a line break inside, its type variables `'a`, its operators the sixteen of the grammar, its
quantifiers `forall` or `exists`, its parameter modifiers `read` or `write`, and its comment lines one line each; when tuples have
two parts or more, `with` and `match` and quantifiers at least one field, arm or variable, a `struct` at least one field, an arm of a match statement at least one pattern, `by` and `import` at least one name, an
array is not one of functions, the head of a `for` is two simple statements; and when what is assigned to, or incremented, is a
name, a field or an element.

**Two changes to `fpSyntax.sml`'s printer, both from the proof.** Before, it printed whatever names it was given, so `Id "a b"`
printed as `a b`, which reads as something else; now it refuses them, as it already refused a tuple of one. And it printed an
assignment to any expression: `(match (x) { ... }) = e` printed as `match (x) { ... } = e;`, which reads back as a match statement
and then fails, and `if`, `let` and a few other forms did the same. The random-tree test never generated those, so it did not find
it. The printer now prints an assignment only to a name, a field or an element, which is all a program assigns to.

## What it leaves

- **`fpSyntax.sml` is tested equal to the proved functions, not proved equal.** [`test/sameScript.sml`](test/sameScript.sml): 80
  random files, a quarter with something the printer must refuse, are refused by both or printed alike, character for character,
  and the printed text parses to the same tree; so does every item of `isolation.fp` and `syntax.fp`; and `syntax.fp` as written,
  with its comments and spacing, parses alike. A difference these do not reach is not excluded.
- **Line numbers** are not in the HOL tree. The round trip is stated without them, as the tests always did.
- **Comments inside an item** are skipped by the parser, as before, and so are not part of the tree. Comment lines just above an
  item are, and round-trip.
- **Text the printer did not print,** such as a file someone wrote, is read by the parser, and the theorem says nothing about how,
  beyond the test that `fpSyntax.sml` reads `syntax.fp` as `parse_file` does.
- **The rest of "what you read is what is checked"**: a checked statement is turned into a tree by `fpElab.sml`'s `delab`, printed,
  and read. That the tree read back is the one printed is now proved; that elaborating that tree gives the statement checked is still
  [`test/roundtripScript.sml`](test/roundtripScript.sml)'s third test, every statement of `isolation`, `theorems` and `encoding`, and
  111 of `machine`'s 115.
