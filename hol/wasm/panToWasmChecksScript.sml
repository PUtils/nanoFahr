(* Fails the build unless every theorem here is real, as hol/checksScript.sml does for the machine: no cheat, oracle or axiom, and no free
   variable named like a constant, which could be a misspelt name and make a statement mean nothing. The syntax and semantics from CakeML
   are included. The theorems datatype_*, which HOL makes to record a type, list a record's fields as free variables, so only those are
   not asked about names. *)
Theory panToWasmChecks
Ancestors
  wasmLang wasm_sem_common ancillaryOps wasmSem panToWasm panToWasmProof panToWasmMem panToWasmStmt panToWasmModule wasmDecode

val theories = ["wasmLang", "wasm_sem_common", "ancillaryOps", "wasmSem", "panToWasm", "panToWasmProof", "panToWasmMem", "panToWasmStmt",
                "panToWasmModule", "wasmDecode"];

fun suspicious th =
  List.filter (fn v => let val n = fst (dest_var v) in
                 not (null (Term.decls n)) orelse (size n > 1 andalso Char.isUpper (String.sub (n, 0))) end)
              (HOLset.listItems (FVL (concl th :: hyp th) empty_tmset));

fun problems thy (name, th) =
  let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
      val bad = List.filter (fn t => t <> "DISK_THM") oracles @ axioms
      val vs = if String.isPrefix "datatype_" name then [] else map (fst o dest_var) (suspicious th)
  in (if null bad then [] else [thy ^ "." ^ name ^ " rests on " ^ String.concatWith ", " bad]) @
     (if null vs then [] else [thy ^ "." ^ name ^ " has free variables named like constants: " ^ String.concatWith ", " vs])
  end;

val found = List.concat (map (fn thy => List.concat (map (problems thy) (DB.thms thy))) theories);
val count = List.foldl (fn (thy, a) => a + length (DB.thms thy)) 0 theories;
val _ = if null found then print ("checked " ^ Int.toString count ^ " theorems: no oracle, no axiom, no stray free variable\n")
        else raise Fail (String.concatWith "\n" found);
