(* Fails the build unless isolation.fp states exactly what hol/isolationScript.sml states.

   For every theorem of the original, the port must have one of the same name, and after the port's constants are renamed to
   the original's (charged in isolationFp to charged in isolation, and so on), the two statements must be the same HOL term,
   up to the names of bound variables and to which of the outer variables are quantified. The port quantifies every parameter;
   the original quantifies some and leaves the rest free, which HOL reads the same way. So both are closed over their free
   variables in the order of their names before they are compared. Types are compared exactly, type variables included.

   Definitions are compared clause by clause, up to a renaming of variables, since HOL names the variables of the clauses it
   adds itself (v0, v1, ...) as it likes.

   It also fails if any theorem of the port rests on an oracle or an axiom. *)
Theory isolationFpCheck
Ancestors
  isolation isolationFp

val old_thy = "isolation"
val new_thy = "isolationFp"

fun to_old tm =
  let val cs = HOLset.listItems (HOLset.addList (empty_tmset,
                 find_terms (fn t => is_const t andalso #Thy (dest_thy_const t) = new_thy) tm))
      fun old c = let val {Name, Ty, ...} = dest_thy_const c in mk_thy_const {Name = Name, Thy = old_thy, Ty = Ty} end
  in subst (map (fn c => c |-> old c) cs) tm end

fun closed tm =
  let val body = snd (strip_forall tm)
      val fvs = Listsort.sort (fn (a, b) => String.compare (fst (dest_var a), fst (dest_var b))) (free_vars body)
  in list_mk_forall (fvs, body) end

(* a and b are the same term up to a one-to-one renaming of variables. *)
fun renaming a b =
  let val (tms, tys) = match_term a b
      val res = map #residue tms
  in null tys andalso List.all (is_var o #redex) tms andalso List.all is_var res andalso
     length (HOLset.listItems (HOLset.addList (empty_tmset, res))) = length res
  end handle HOL_ERR _ => false

val olds = DB.thms old_thy
val news = DB.thms new_thy
fun is_def n = String.isSuffix "_def" n orelse String.isSuffix "_ind" n orelse String.isSuffix "_def_primitive" n

fun compare (n, old) =
  case List.find (fn (m, _) => m = n) news of
    NONE => SOME (n ^ ": not in the port")
  | SOME (_, new) =>
      if is_def n then
        let val a = strip_conj (concl old) val b = strip_conj (to_old (concl new)) in
          if length a = length b andalso ListPair.all (fn (x, y) => renaming (snd (strip_forall y)) (snd (strip_forall x))) (a, b) then NONE
          else SOME (n ^ ": the definitions differ\n  original: " ^ term_to_string (concl old) ^
                     "\n  port:     " ^ term_to_string (concl new))
        end
      else if aconv (closed (concl old)) (closed (to_old (concl new))) then NONE
      else SOME (n ^ ": the statements differ\n  original: " ^ term_to_string (concl old) ^
                 "\n  port:     " ^ term_to_string (to_old (concl new)))

val mismatches = List.mapPartial compare olds

val tainted = List.mapPartial (fn (n, th) =>
                let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
                    val bad = List.filter (fn t => t <> "DISK_THM") oracles @ axioms
                in if null bad then NONE else SOME (n ^ " rests on " ^ String.concatWith ", " bad) end) news

val extra = List.filter (fn (n, _) => not (List.exists (fn (m, _) => m = n) olds)) news

val _ =
  if null mismatches andalso null tainted then
    (List.app (fn (n, _) => print ("  same    " ^ n ^ "\n")) olds;
     List.app (fn (n, _) => print ("  extra   " ^ n ^ "\n")) extra;
     print ("isolation.fp states the " ^ Int.toString (length olds) ^ " theorems and definitions of isolationScript.sml " ^
            "exactly, with no oracle or axiom\n"))
  else raise Fail (String.concatWith "\n" (mismatches @ tainted))
