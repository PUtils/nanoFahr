(* Random syntax trees, for the tests of the printer and the parser. With bad := true, some names are not names, some
   operators not operators, and the like, so that the printer has trees to refuse. *)
structure fpRandom =
struct

structure S = fpSyntax

val bad = ref false

val seed = ref 20261119
fun rand n = (seed := (!seed * 1103515245 + 12345) mod 2147483648; (!seed div 65536) mod n)
fun pick xs = List.nth (xs, rand (length xs))
fun many lo hi f = List.tabulate (lo + rand (hi - lo + 1), fn _ => f ())

val good_names = ["a", "b", "x", "s", "p", "step_cost", "w'", "n2", "Running", "f_x"]
val bad_names = ["not", "a b", "_", "1x", "", "x'y", "with"]
fun nm () = if !bad andalso rand 40 = 0 then pick bad_names else pick good_names
val fields = ["pc", "regs", "fuel", "mem"]
val tynames = ["num", "bool", "state", "word64", "hosts"]

(* A number is a numeric type, word_lab<64>; one that is not all digits, or one given arguments, is for the printer to refuse. *)
fun numty () =
  if !bad andalso rand 10 = 0 then pick [S.TCon ("6x", []), S.TCon ("64", [S.TCon ("num", [])])]
  else S.TCon (pick ["64", "8", "0"], [])

(* A string literal; one with a quote or a line break in it is for the printer to refuse. *)
fun strlit () = if !bad andalso rand 10 = 0 then pick ["a\"b", "two\nlines"] else pick ["host", "", "a b", "x // y", "{ }"]

fun ty d : S.ty =
  case (if d = 0 then rand 3 else rand 8) of
    0 => S.TCon (pick tynames, [])
  | 2 => numty ()
  | 6 => S.TCon (pick ["word_lab", "state"], many 1 2 (fn () => if rand 2 = 0 then numty () else ty (d - 1)))
  | 1 => S.TVar (pick ["'a", "'w"])
  | 7 => S.TCon ("list", [ty (d - 1)])
  | 3 => S.TFun (many 0 2 (fn () => ty (d - 1)), ty (d - 1))
  | 4 => S.TTuple (many 2 3 (fn () => ty (d - 1)))
  | _ => S.TArray (S.TCon (pick tynames, []), expr 0)

and pat d : S.pat =
  case (if d = 0 then rand 3 else rand 6) of
    0 => S.PWild
  | 1 => S.PVar (nm ())
  | 2 => S.PNum (Int.toString (rand 3))
  | 3 => S.PSucc (nm ())
  | 4 => S.PCon (pick ["Some", "FBin", "C"], many 0 3 (fn () => pat (d - 1)))
  | _ => S.PTuple (many 2 3 (fn () => pat (d - 1)))

and expr d : S.expr =
  if d = 0 then
    case rand 4 of 0 => S.Id (nm ()) | 1 => S.Num (Int.toString (rand 100)) | 2 => S.Str (strlit ()) | _ => S.Bool (rand 2 = 0)
  else
    let fun e () = expr (d - 1) in
      case rand 20 of
        0 => S.Id (nm ())
      | 1 => S.Call (e (), many 0 3 e)
      | 2 => S.Field (e (), pick fields)
      | 3 => S.Index (e (), e ())
      | 4 => S.With (e (), many 1 2 (fn () => (pick fields, e ())))
      | 5 => S.Not (e ())
      | 6 => S.Neg (e ())
      | 7 => S.Bin (if !bad andalso rand 30 = 0 then "frob" else pick ["implies", "or", "and", "==", "!=", "<", "<=", ">", ">=", "in", "subset", "+", "-", "*", "/", "%"],
                    e (), e ())
      | 8 => S.If (e (), e (), e ())
      | 9 => S.Match (e (), many 1 3 (fn () => (pat 1, e ())))
      | 10 => S.Let (pick [S.PVar (nm ()), S.PTuple [S.PVar "a", S.PVar "b"]], e (), e ())
      | 11 => S.Tuple (many 2 3 e)
      | 12 => S.ListLit (many 0 3 e)
      | 13 => S.Quant (pick ["forall", "exists"], many 1 2 (fn () => (ty 1, nm ())), e ())
      | 14 => S.Lambda (many 1 2 (fn () => (ty 1, nm ())), e ())
      | 15 => S.SetOf (e (), e ())
      | 16 => S.Bin (pick ["and", "or", "implies"], e (), S.Bin (pick ["and", "or", "implies"], e (), e ()))
      | 17 => S.Bin (pick ["+", "-", "*"], S.Bin (pick ["+", "-", "*"], e (), e ()), e ())
      | 18 => S.Call (S.Id "ExtCall", [S.Str (strlit ())])
      | _ => S.Num (Int.toString (rand 1000))
    end

fun reason d : S.reason =
  case rand 3 of
    0 => S.RName (nm ())
  | 1 => S.RCall (pick ["simplify", "cases", "use"], many 0 2 (fn () => expr d))
  | _ => S.RWith (expr d)

fun simple d : S.stmt' =
  case rand 4 of
    0 => S.Decl (ty 1, nm (), expr d)
  | 1 => S.Assign (if !bad andalso rand 10 = 0 then S.Call (S.Id "f", []) else
                    pick [S.Id (nm ()), S.Field (S.Id "s", "pc"), S.Index (S.Id "a", expr 1)], pick ["=", "+=", "-="], expr d)
  | 2 => S.Incr (S.Id (nm ()), pick ["++", "--"])
  | _ => S.CallS (nm (), many 0 2 (fn () => expr d), if rand 2 = 0 then [] else many 1 2 (fn () => reason 1))

fun loopspec () = {invariants = many 0 2 (fn () => expr 2), decreases = if rand 2 = 0 then NONE else SOME (expr 1)}

fun stmt d : S.stmt =
  S.St (0,
    case (if d = 0 then rand 7 else rand 13) of
      0 => S.Have (expr 3, if rand 2 = 0 then [] else many 1 3 (fn () => reason 2))
    | 1 => S.By (many 1 3 (fn () => reason 2))
    | 2 => S.Contradiction
    | 3 => S.LetS (nm (), expr 2)
    | 4 => S.Assert (expr 3)
    | 5 => S.Return (expr 2)
    | 6 => simple 2
    | 7 => S.IfS (expr 2, block (d - 1), if rand 2 = 0 then NONE else SOME (block (d - 1)))
    | 8 => S.IfS (expr 2, block (d - 1), SOME [stmt (d - 1)])
    | 9 => S.MatchS (expr 2, many 0 3 (fn () => (arm_pats (), block (d - 1))))
    | 10 => S.While (expr 2, loopspec (), block (d - 1))
    | 11 => S.For (S.St (0, simple 1), expr 2, S.St (0, simple 1), loopspec (), block (d - 1))
    | _ => simple 2)

and block d = many 0 3 (fn () => stmt d)

(* An arm of a match in a proof may name several cases; one with none is for the printer to refuse. *)
and arm_pats () = if !bad andalso rand 20 = 0 then [] else if rand 3 = 0 then many 2 3 (fn () => pat 1) else [pat 1]

fun param () = (many 0 1 (fn () => pick ["read", "write"]), ty 2, nm ())

fun item () : S.item =
  S.Item (0, many 0 2 (fn () => if !bad andalso rand 20 = 0 then "two\nlines" else pick ["", "a comment", "  indented", "with // inside"]),
    case rand 6 of
      5 => S.Struct {name = nm (), fields = if !bad andalso rand 5 = 0 then [] else many 1 3 (fn () => (ty 2, pick fields))}
    | 0 => S.Import (many 1 3 (fn () => nm ()))
    | 1 => S.Spec {name = nm (), ret = ty 2, params = many 0 3 param, body = block 2}
    | 2 => S.Theorem {name = nm (), params = many 0 3 param, requires = many 0 3 (fn () => expr 3),
                      decreases = if rand 2 = 0 then NONE else SOME (expr 1), ensures = expr 4, body = block 3,
                      lines = []}
    | 3 => S.Example (block 1)
    | _ => S.Func {name = nm (), ret = ty 2, params = many 0 3 param, requires = many 0 2 (fn () => expr 2),
                   ensures = many 0 2 (fn () => expr 2), body = block 3})


end
