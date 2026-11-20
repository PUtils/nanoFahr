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
  fpSyntax fpElab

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

val seed = ref 20261119
fun rand n = (seed := (!seed * 1103515245 + 12345) mod 2147483648; (!seed div 65536) mod n)
fun pick xs = List.nth (xs, rand (length xs))
fun many lo hi f = List.tabulate (lo + rand (hi - lo + 1), fn _ => f ())

val names = ["a", "b", "x", "s", "p", "step_cost", "w'", "n2", "Running", "f_x"]
val fields = ["pc", "regs", "fuel", "mem"]
val tynames = ["num", "bool", "state", "word64", "hosts"]

fun ty d : S.ty =
  case (if d = 0 then rand 2 else rand 6) of
    0 => S.TCon (pick tynames, [])
  | 1 => S.TVar (pick ["'a", "'w"])
  | 2 => S.TCon ("list", [ty (d - 1)])
  | 3 => S.TFun (many 0 2 (fn () => ty (d - 1)), ty (d - 1))
  | 4 => S.TTuple (many 2 3 (fn () => ty (d - 1)))
  | _ => S.TArray (S.TCon (pick tynames, []), expr 0)

and pat d : S.pat =
  case (if d = 0 then rand 3 else rand 6) of
    0 => S.PWild
  | 1 => S.PVar (pick names)
  | 2 => S.PNum (Int.toString (rand 3))
  | 3 => S.PSucc (pick names)
  | 4 => S.PCon (pick ["Some", "FBin", "C"], many 0 3 (fn () => pat (d - 1)))
  | _ => S.PTuple (many 2 3 (fn () => pat (d - 1)))

and expr d : S.expr =
  if d = 0 then
    case rand 3 of 0 => S.Id (pick names) | 1 => S.Num (Int.toString (rand 100)) | _ => S.Bool (rand 2 = 0)
  else
    let fun e () = expr (d - 1) in
      case rand 19 of
        0 => S.Id (pick names)
      | 1 => S.Call (e (), many 0 3 e)
      | 2 => S.Field (e (), pick fields)
      | 3 => S.Index (e (), e ())
      | 4 => S.With (e (), many 1 2 (fn () => (pick fields, e ())))
      | 5 => S.Not (e ())
      | 6 => S.Neg (e ())
      | 7 => S.Bin (pick ["implies", "or", "and", "==", "!=", "<", "<=", ">", ">=", "in", "subset", "+", "-", "*", "/", "%"],
                    e (), e ())
      | 8 => S.If (e (), e (), e ())
      | 9 => S.Match (e (), many 1 3 (fn () => (pat 1, e ())))
      | 10 => S.Let (pick [S.PVar (pick names), S.PTuple [S.PVar "a", S.PVar "b"]], e (), e ())
      | 11 => S.Tuple (many 2 3 e)
      | 12 => S.ListLit (many 0 3 e)
      | 13 => S.Quant (pick ["forall", "exists"], many 1 2 (fn () => (ty 1, pick names)), e ())
      | 14 => S.Lambda (many 1 2 (fn () => (ty 1, pick names)), e ())
      | 15 => S.SetOf (e (), e ())
      | 16 => S.Bin (pick ["and", "or", "implies"], e (), S.Bin (pick ["and", "or", "implies"], e (), e ()))
      | 17 => S.Bin (pick ["+", "-", "*"], S.Bin (pick ["+", "-", "*"], e (), e ()), e ())
      | _ => S.Num (Int.toString (rand 1000))
    end

fun reason d : S.reason =
  case rand 3 of
    0 => S.RName (pick names)
  | 1 => S.RCall (pick ["simplify", "cases", "use"], many 0 2 (fn () => expr d))
  | _ => S.RWith (expr d)

fun simple d : S.stmt' =
  case rand 4 of
    0 => S.Decl (ty 1, pick names, expr d)
  | 1 => S.Assign (pick [S.Id (pick names), S.Field (S.Id "s", "pc"), S.Index (S.Id "a", expr 1)], pick ["=", "+=", "-="], expr d)
  | 2 => S.Incr (S.Id (pick names), pick ["++", "--"])
  | _ => S.CallS (pick names, many 0 2 (fn () => expr d), if rand 2 = 0 then [] else many 1 2 (fn () => reason 1))

fun loopspec () = {invariants = many 0 2 (fn () => expr 2), decreases = if rand 2 = 0 then NONE else SOME (expr 1)}

fun stmt d : S.stmt =
  S.St (0,
    case (if d = 0 then rand 7 else rand 13) of
      0 => S.Have (expr 3, if rand 2 = 0 then [] else many 1 3 (fn () => reason 2))
    | 1 => S.By (many 1 3 (fn () => reason 2))
    | 2 => S.Contradiction
    | 3 => S.LetS (pick names, expr 2)
    | 4 => S.Assert (expr 3)
    | 5 => S.Return (expr 2)
    | 6 => simple 2
    | 7 => S.IfS (expr 2, block (d - 1), if rand 2 = 0 then NONE else SOME (block (d - 1)))
    | 8 => S.IfS (expr 2, block (d - 1), SOME [stmt (d - 1)])
    | 9 => S.MatchS (expr 2, many 0 3 (fn () => (pat 1, block (d - 1))))
    | 10 => S.While (expr 2, loopspec (), block (d - 1))
    | 11 => S.For (S.St (0, simple 1), expr 2, S.St (0, simple 1), loopspec (), block (d - 1))
    | _ => simple 2)

and block d = many 0 3 (fn () => stmt d)

fun param () = (many 0 1 (fn () => pick ["read", "write"]), ty 2, pick names)

fun item () : S.item =
  S.Item (0, many 0 2 (fn () => pick ["", "a comment", "  indented", "with // inside"]),
    case rand 5 of
      0 => S.Import (many 1 3 (fn () => pick names))
    | 1 => S.Spec {name = pick names, ret = ty 2, params = many 0 3 param, body = block 2}
    | 2 => S.Theorem {name = pick names, params = many 0 3 param, requires = many 0 3 (fn () => expr 3),
                      decreases = if rand 2 = 0 then NONE else SOME (expr 1), ensures = expr 4, body = block 3,
                      lines = []}
    | 3 => S.Example (block 1)
    | _ => S.Func {name = pick names, ret = ty 2, params = many 0 3 param, requires = many 0 2 (fn () => expr 2),
                   ensures = many 0 2 (fn () => expr 2), body = block 3})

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
