(* Tests of the printer and the parser. Fails the build if any fails.

   1. Files: parse, print, parse again; the two parses are the same syntax tree, and printing is stable.
   2. Random syntax trees: print, parse; the result is the tree printed. Tested, not proved.
   3. Checked statements: every theorem of machine, theorems, encoding and isolation is printed in the surface syntax, parsed,
      and elaborated again, and the result is compared with the theorem's statement as HOL terms. This is the claim "what you
      read is what is checked", tested on the statements this repository proves. Any statement the printer cannot print, or
      that comes back different, is listed; for isolation, the theory the port covers, none may. *)
Theory roundtrip
Ancestors
  machine theorems encoding isolation
Libs
  fpSyntax fpElab fpRandom

structure S = fpSyntax

fun same_file path =
  let val a = map S.strip_item (S.parse (S.read_file path))
      val p1 = S.print_file a
      val b = map S.strip_item (S.parse p1)
      val p2 = S.print_file b
  in if a = b andalso p1 = p2 then print ("  file    " ^ path ^ ": " ^ Int.toString (length a) ^ " items round-trip\n")
     else raise Fail (path ^ " does not round-trip")
  end

val _ = same_file "../isolation.fp"
val _ = same_file "syntax.fp"

(* ---- Random trees ---- *)

open fpRandom

val trials = 3000
val skipped = ref 0
fun trial i =
  let val f = many 1 3 item
      val printed = S.print_file f
  in
    (if map S.strip_item (S.parse printed) = f then ()
     else raise Fail ("random tree " ^ Int.toString i ^ " does not round-trip:\n" ^ printed))
    handle S.Syntax (msg, line) =>
      raise Fail ("random tree " ^ Int.toString i ^ " printed as something that does not parse (line " ^ Int.toString line ^
                  ": " ^ msg ^ "):\n" ^ printed)
  end handle S.Unprintable _ => skipped := !skipped + 1

val _ = List.app trial (List.tabulate (trials, fn i => i))
val _ = print ("  random  " ^ Int.toString (trials - !skipped) ^ " random files of up to 3 items round-trip (" ^
               Int.toString (!skipped) ^ " not printable, as designed)\n")

(* ---- Checked statements, printed and read back ---- *)

val _ = fpElab.imports := ["machine", "theorems", "encoding", "isolation"]

fun closed tm =
  let val body = snd (strip_forall tm)
      val fvs = Listsort.sort (fn (a, b) => String.compare (fst (dest_var a), fst (dest_var b))) (free_vars body)
  in list_mk_forall (fvs, body) end

fun back thy (name, th) =
  let
    val printed = S.print_item (fpElab.delab_statement name (concl th))
    val parsed = case S.parse printed of
                   [S.Item (l, _, S.Theorem {params, requires, ensures, ...})] => (l, params, requires, ensures)
                 | _ => raise Fail "not one theorem"
    val (l, params, requires, ensures) = parsed
    val (_, _, goal) = fpElab.statement l params requires ensures
  in
    if aconv (closed goal) (closed (concl th)) then NONE else SOME (thy ^ "." ^ name ^ ": reads back as a different term")
  end
  handle fpElab.Undelab what => SOME (thy ^ "." ^ name ^ ": the printer does not print " ^ what)
       | fpElab.Elab (msg, _) => SOME (thy ^ "." ^ name ^ ": printed, but does not elaborate: " ^ msg)
       | S.Syntax (msg, _) => SOME (thy ^ "." ^ name ^ ": printed, but does not parse: " ^ msg)
       | S.Unprintable what => SOME (thy ^ "." ^ name ^ ": the printer does not print " ^ what)
       | e => SOME (thy ^ "." ^ name ^ ": " ^ General.exnMessage e)

fun is_generated n = List.exists (fn s => String.isSuffix s n) ["_ind", "_def_primitive", "_size_def", "_case_def",
                                                                 "_case_cong", "_case_eq", "_nchotomy", "_Axiom",
                                                                 "_induction", "_11", "_distinct", "_component_equality",
                                                                 "_accessors", "_fn_updates", "_updates_eq_literal",
                                                                 "_literal_11", "_literal_nchotomy", "_fupdcanon",
                                                                 "_fupdcanon_comp", "_fupdfupds", "_fupdfupds_comp",
                                                                 "_accfupds", "_fupdcanon", "_EQ"]
                       orelse String.isPrefix "FORALL_" n orelse String.isPrefix "EXISTS_" n
                       orelse String.isPrefix "recordtype_" n orelse String.isSuffix "_TY_DEF" n

fun theory thy required =
  let val ths = List.filter (fn (n, _) => not (is_generated n)) (DB.thms thy)
      val bad = List.mapPartial (back thy) ths
      val good = length ths - length bad
  in
    print ("  read    " ^ thy ^ ": " ^ Int.toString good ^ " of " ^ Int.toString (length ths) ^
           " statements print, parse and elaborate back to the same term\n");
    List.app (fn b => print ("          " ^ b ^ "\n")) bad;
    if required andalso not (null bad) then raise Fail ("statements of " ^ thy ^ " do not read back") else ()
  end

val _ = theory "isolation" true
val _ = theory "theorems" false
val _ = theory "encoding" false
val _ = theory "machine" false
