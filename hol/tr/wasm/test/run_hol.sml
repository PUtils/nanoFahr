(* Runs the functions in hol_tests.sml under wasmCore, by EVAL, and prints one line per test in run.mjs's format.
   Used by run.sh as: hol < run_hol.sml, from a directory holding hol_tests.sml, with wasmCoreTheory on the load path. *)
load "wasmCoreTheory"; load "wordsLib"; load "intLib"; load "Timeout";
open wasmCoreTheory;

(* EVAL's integer rules have no case for 0 divided by a negative numeral. *)
val zero_quot_rem = prove (
  ``!n. (0i quot int_neg (&(NUMERAL (BIT1 n))) = 0) /\ (0i quot int_neg (&(NUMERAL (BIT2 n))) = 0) /\
        (0i rem int_neg (&(NUMERAL (BIT1 n))) = 0) /\ (0i rem int_neg (&(NUMERAL (BIT2 n))) = 0)``,
  gen_tac >> rpt conj_tac >> (irule integerTheory.INT_QUOT_0 ORELSE irule integerTheory.INT_REM0) >>
  rewrite_tac [integerTheory.INT_NEG_EQ0, integerTheory.INT_INJ, arithmeticTheory.NUMERAL_DEF,
               arithmeticTheory.BIT1, arithmeticTheory.BIT2] >> DECIDE_TAC);
val _ = computeLib.add_funs [zero_quot_rem];

Definition wrun_def:
  wrun imports (hf : 'h hostfn) (n : num) x =
    if n = 0 then x else case wstep imports hf x of NONE => x | SOME y => wrun imports hf (n - 1) y
End

val imps = ``[<| params := [T_i64; T_i64]; results := [T_i64] |>]``;
val hf = ``\(x:num) (args:value list) (m:word8 list) (h:unit).
             if x = 0 then (case args of [I64 a; I64 b] => SOME (m, h, SOME [I64 ((a * 3w + b) ?? 0x5555w)]) | _ => NONE)
             else NONE``;

use "hol_tests.sml";

fun num_of t = Arbnum.toString (numSyntax.dest_numeral t);
fun byte_hex t =
  let val s = Arbnum.toHexString (numSyntax.dest_numeral t)
  in if String.size s = 1 then "0" ^ s else String.map Char.toLower s end;
fun hexs t = String.concat (map byte_hex (fst (listSyntax.dest_list t)));

fun run1 (k, body, args) =
  let
    val f = ``<| ftype := <| params := [T_i64; T_i64; T_i32]; results := [T_i64] |>;
                 flocals := [T_i64; T_i64; T_i32; T_i32; T_i32; T_i32; T_i32]; fbody := ^body |>``
    val tm = ``let (c, es) = wrun ^imps ^hf 1000000 (invoke ^f ^args (REPLICATE 65536 0w) ())
               in (es, MAP w2n (TAKE 128 c.mem), MAP w2n (DROP 65408 c.mem))``
    val r = rhs (concl (Timeout.apply (Time.fromSeconds 600) EVAL tm))
    val (es, rest) = pairSyntax.dest_pair r
    val (lo, hi) = pairSyntax.dest_pair rest
    val out =
      case fst (listSyntax.dest_list es) of
        [e] => if aconv e ``Trap`` then "trap"
               else (case strip_comb e of
                       (_, [v]) => (case strip_comb v of (_, [w]) => "val " ^ num_of (rhs (concl (EVAL (mk_comb (``w2n : word64 -> num``, w))))) | _ => "other " ^ term_to_string es)
                     | _ => "other " ^ term_to_string es)
      | _ => "other " ^ term_to_string es
  in
    print (Int.toString k ^ " " ^ out ^ " " ^ hexs lo ^ " " ^ hexs hi ^ "\n")
  end handle e => print (Int.toString k ^ " error " ^ General.exnMessage e ^ "\n");

val _ = app run1 tests;
