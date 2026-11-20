# The round trip, proved

**Decision (2026-11-20).** The syntax tree, the lexer, the printer and the parser are defined again as HOL functions, in
[`proof/`](proof/), close to line for line with [`fpSyntax.sml`](fpSyntax.sml), and the round trip is proved there:

```
parse (print f) = SOME f        for every file f whose names are names and which the printer prints
```

`fpSyntax.sml` stays the code that runs, and is **tested equal** to the HOL functions on every build: the same files and
random trees the round-trip test already uses are printed by both and parsed by both, and the results must be the same.
It is not extracted from HOL, because this HOL has no extraction to SML that would keep `fpSyntax.sml`'s speed and its error
messages with line numbers, and replacing the parser the elaborator uses is a larger change than this one.

So the chain is: the theorem, about the HOL functions; and a test, that the SML functions are those functions. A bug in the SML
that the test's trees do not reach is not excluded by the proof.
