(* The index of hol/'s pages, from the summary each page's own build wrote beside it. Written by gen.py. *)
Theory holIndex
Ancestors
  encodingRead endToEndRead fileRead floatOpsRead floatRoundRead floatSpecRead floatWordRead isolationRead machineRead theoremsRead
Libs
  fpRender

val scripts = ["encoding", "endToEnd", "file", "floatOps", "floatRound", "floatSpec", "floatWord", "isolation", "machine", "theorems"];
fun summary s =
  let val is = TextIO.openIn ("../../build/prover/hol/" ^ s ^ "Script.html.summary")
      val ns = map (valOf o Int.fromString) (String.tokens Char.isSpace (TextIO.inputAll is))
      val _ = TextIO.closeIn is
  in (s, {proofs = List.nth (ns, 0), replayed = List.nth (ns, 1), goals = List.nth (ns, 2)}) end;
val _ = fpRender.write_page "../../build/prover/hol/index.html" (fpRender.index_page "hol/, read goal by goal" (map summary scripts));
