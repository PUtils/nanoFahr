(* A .pnk file, parsed by CakeML's own Pancake parser, so the theorems are about the program the compiler gets. Each function becomes a
   constant NAME_body holding its body, in the current theory, and define_code returns the code-table entries: name, parameters, body
   and result shape. *)
structure vmParseLib =
struct
open HolKernel Parse boolLib bossLib;

(* The parse and the field lookups are evaluated untraced: only the terms they compute are used, no theorem rests on them, and
   under the logging kernel a traced evaluation of millions of inferences keeps every proof in memory. *)
fun untraced f x =
  let val m = !TraceMode.mode
      val _ = TraceMode.mode := TraceMode.NoTrace
      val r = f x handle e => (TraceMode.mode := m; raise e)
  in TraceMode.mode := m; r end;

fun define_code file =
  let
    val src = let val f = TextIO.openIn file val s = TextIO.inputAll f in TextIO.closeIn f; s end
    val parsed = untraced EVAL “panPtreeConversion$parse_topdecs_to_ast ^(stringSyntax.fromMLstring src)”
    val decls = rhs (concl parsed) |> sumSyntax.dest_inl |> fst |> listSyntax.dest_list |> fst
    fun field fd d =
      let val sel = case fd of "name" => “\d. case d of panLang$Function fi => fi.name | _ => ARB”
                             | "body" => “\d. case d of panLang$Function fi => fi.body | _ => ARB”
                             | _ => “\d. case d of panLang$Function fi => fi.params | _ => ARB”
      in rhs (concl (untraced EVAL (mk_comb (inst [alpha |-> (hd (snd (dest_type (type_of d))))] sel, d)))) end
    val funs = map (fn d => (stringSyntax.fromHOLstring (rhs (concl (untraced EVAL “mlstring$explode ^(field "name" d)”))), d)) decls
    val thy = current_theory ()
    val _ = List.app (fn (n, d) =>
      let val body = inst [alpha |-> “:64”] (field "body" d)
          val c = mk_var (n ^ "_body", type_of body)
      in ignore (new_definition (n ^ "_body_def", mk_eq (c, body))) end) funs
    val entries = map (fn (n, d) =>
      let val ps = inst [alpha |-> “:64”] (field "params" d)
          val c = prim_mk_const {Name = n ^ "_body", Thy = thy}
      in pairSyntax.mk_pair (field "name" d, pairSyntax.list_mk_pair [ps, c, “panLang$One”]) end) funs
    val _ = print ("parsed " ^ Int.toString (length funs) ^ " functions from " ^ file ^ ": " ^ String.concatWith ", " (map fst funs) ^ "\n")
  in listSyntax.mk_list (entries, type_of (hd entries)) end;
end
