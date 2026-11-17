(* Fails the build unless every theorem of the rewrite is real.

   - No cheat, oracle or axiom. DISK_THM only marks a theorem read back from a stored theory, which is how every ancestor arrives.
   - No free variable named like a constant. HOL4 reads a name it does not know as a variable, so a statement that mentions a constant
     whose theory is not loaded, or a misspelt one, is about an arbitrary function and can be proved while meaning nothing. This happened:
     SORTED in parse_serialize, before sorting was an ancestor. *)
Theory checks
Ancestors
  machine theorems isolation encoding file floatSpec floatRound floatWord floatOps endToEnd sorting

val theories = ["machine", "theorems", "isolation", "encoding", "file", "floatSpec", "floatRound", "floatWord", "floatOps", "endToEnd"];

fun suspicious th =
  List.filter (fn v => let val n = fst (dest_var v) in
                 not (null (Term.decls n)) orelse (size n > 1 andalso Char.isUpper (String.sub (n, 0))) end)
              (HOLset.listItems (FVL (concl th :: hyp th) empty_tmset));

fun problems thy (name, th) =
  let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
      val bad = List.filter (fn t => t <> "DISK_THM") oracles @ axioms
      val vs = map (fst o dest_var) (suspicious th)
  in (if null bad then [] else [thy ^ "." ^ name ^ " rests on " ^ String.concatWith ", " bad]) @
     (if null vs then [] else [thy ^ "." ^ name ^ " has free variables named like constants: " ^ String.concatWith ", " vs])
  end;

val found = List.concat (map (fn thy => List.concat (map (problems thy) (DB.thms thy))) theories);
val count = List.foldl (fn (thy, a) => a + length (DB.thms thy)) 0 theories;
val _ = if null found then print ("checked " ^ Int.toString count ^ " theorems: no oracle, no axiom, no stray free variable\n")
        else raise Fail (String.concatWith "\n" found);
