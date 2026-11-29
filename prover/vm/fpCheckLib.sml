(* The exact-statement check, for a port of one theory: what vmHostIoFpCheckScript.sml does, as a function, so that each of the
   per-instruction ports' checks is one call.

   check {old, new, renames, file, source} fails unless, for every theorem of the theory old, the theory new has one of the same
   name whose statement, after the port's constants and types are renamed to the original's by renames (a port's theory to the
   theory it stands for), is the same HOL term, up to the names of bound variables and to which of the outer variables are
   quantified; both are closed over their free variables in the order of their names before they are compared, and types are
   compared exactly. Definitions are compared clause by clause, up to a renaming of variables. It also fails if any theorem of
   the port rests on an oracle or an axiom. file and source name the two in what it prints. *)
structure fpCheckLib =
struct
open HolKernel Parse boolLib bossLib;

fun old_of renames thy = case List.find (fn (n, _) => n = thy) renames of SOME (_, o') => o' | NONE => thy

fun old_ty renames ty =
  if is_vartype ty then ty
  else let val {Thy, Tyop, Args} = dest_thy_type ty
       in mk_thy_type {Thy = old_of renames Thy, Tyop = Tyop, Args = map (old_ty renames) Args} end

fun to_old renames tm =
  if is_var tm then let val (n, ty) = dest_var tm in mk_var (n, old_ty renames ty) end
  else if is_const tm then
    let val {Name, Thy, Ty} = dest_thy_const tm
    in mk_thy_const {Name = Name, Thy = old_of renames Thy, Ty = old_ty renames Ty} end
  else if is_comb tm then mk_comb (to_old renames (rator tm), to_old renames (rand tm))
  else let val (v, b) = dest_abs tm in mk_abs (to_old renames v, to_old renames b) end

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

fun is_def n = String.isSuffix "_def" n orelse String.isSuffix "_ind" n orelse String.isSuffix "_def_primitive" n

fun check {old, new, renames, file, source} =
  let
    val olds = DB.thms old
    val news = DB.thms new
    fun compare (n, oth) =
      case List.find (fn (m, _) => m = n) news of
        NONE => SOME (n ^ ": not in the port")
      | SOME (_, nth) =>
          if is_def n then
            let val a = strip_conj (concl oth) val b = strip_conj (to_old renames (concl nth)) in
              if length a = length b andalso ListPair.all (fn (x, y) => renaming (snd (strip_forall y)) (snd (strip_forall x))) (a, b)
              then NONE
              else SOME (n ^ ": the definitions differ\n  original: " ^ term_to_string (concl oth) ^
                         "\n  port:     " ^ term_to_string (concl nth))
            end
          else if aconv (closed (concl oth)) (closed (to_old renames (concl nth))) then NONE
          else SOME (n ^ ": the statements differ\n  original: " ^ term_to_string (concl oth) ^
                     "\n  port:     " ^ term_to_string (to_old renames (concl nth)))
    val mismatches = List.mapPartial compare olds
    val tainted = List.mapPartial (fn (n, th) =>
                    let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
                        val bad = List.filter (fn t => t <> "DISK_THM") oracles @ axioms
                    in if null bad then NONE else SOME (n ^ " rests on " ^ String.concatWith ", " bad) end) news
    val extra = List.filter (fn (n, _) => not (List.exists (fn (m, _) => m = n) olds)) news
  in
    if null mismatches andalso null tainted then
      (List.app (fn (n, _) => print ("  same    " ^ n ^ "\n")) olds;
       List.app (fn (n, _) => print ("  extra   " ^ n ^ "\n")) extra;
       print (file ^ " states the " ^ Int.toString (length olds) ^ " theorems and definitions of " ^ source ^
              " exactly, with no oracle or axiom\n"))
    else raise Fail (String.concatWith "\n" (mismatches @ tainted))
  end

(* A theory with nothing to compare, the port's own lemmas: only that none rests on an oracle or an axiom. *)
fun untainted {new, file} =
  let val tainted = List.mapPartial (fn (n, th) =>
                      let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
                          val bad = List.filter (fn t => t <> "DISK_THM") oracles @ axioms
                      in if null bad then NONE else SOME (n ^ " rests on " ^ String.concatWith ", " bad) end) (DB.thms new)
  in if null tainted then print (file ^ ": " ^ Int.toString (length (DB.thms new)) ^ " theorems, none resting on an oracle or an axiom\n")
     else raise Fail (String.concatWith "\n" tainted)
  end

end
