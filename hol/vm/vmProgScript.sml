(* vm.pnk, parsed by CakeML's own Pancake parser, so the theorems are about the program the compiler gets. Each function becomes a constant
   holding its body, and vm_code the table a Pancake state's code field holds. *)
Theory vmProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble

val src = let val f = TextIO.openIn "vm.pnk" val s = TextIO.inputAll f in TextIO.closeIn f; s end;
val parsed = EVAL “parse_topdecs_to_ast ^(stringSyntax.fromMLstring src)”;
val decls = rhs (concl parsed) |> sumSyntax.dest_inl |> fst |> listSyntax.dest_list |> fst;

fun field fd d =
  let val sel = case fd of "name" => “\d. case d of Function fi => fi.name | _ => ARB”
                         | "body" => “\d. case d of Function fi => fi.body | _ => ARB”
                         | _ => “\d. case d of Function fi => fi.params | _ => ARB”
  in rhs (concl (EVAL (mk_comb (inst [alpha |-> (hd (snd (dest_type (type_of d))))] sel, d)))) end;
val funs = map (fn d => (stringSyntax.fromHOLstring (rhs (concl (EVAL “mlstring$explode ^(field "name" d)”))), d)) decls;

(* One constant per function body, named after the function. *)
val _ = List.app (fn (n, d) =>
  let val body = inst [alpha |-> “:64”] (field "body" d)
      val c = mk_var (n ^ "_body", type_of body)
  in ignore (new_definition (n ^ "_body_def", mk_eq (c, body))) end) funs;

(* What a state's code field holds: each function's parameters, body and result shape. *)
val entries = map (fn (n, d) =>
  let val ps = inst [alpha |-> “:64”] (field "params" d)
      val c = prim_mk_const {Name = n ^ "_body", Thy = "vmProg"}
  in pairSyntax.mk_pair (field "name" d, pairSyntax.list_mk_pair [ps, c, “One”]) end) funs;

Definition vm_code_def:
  vm_code = FEMPTY |++ ^(listSyntax.mk_list (entries, type_of (hd entries)))
End

val _ = print ("parsed " ^ Int.toString (length funs) ^ " functions: " ^ String.concatWith ", " (map fst funs) ^ "\n");
