(* One file through the translator and CakeML's compiler, in the logic: its translation, tr_decls, is evaluated and compiled to Arm64 as
   nfrun is (panCompileLib).

   compile {name = "x", block = L, bytes = h} defines x_file, the .nfb file whose bytes h gives in hexadecimal, and saves what
   panCompileLib.compile does for tr_decls L x_file. A block covers up to L + 1 instructions. It writes x.nfb, the file's bytes, and
   x_compiled.S, the assembly of the bytes trFiles' theorem for x is about. *)
structure trFileLib :> trFileLib =
struct
open preamble panCompileLib;

(* As in nfrunCompile. *)
val _ = Feedback.set_trace "TheoryPP.include_html_docs" 0;

val _ = computeLib.del_consts [prim_mk_const {Name = "blk_len", Thy = "ntlPan"}, prim_mk_const {Name = "blk_code", Thy = "ntlPan"}];
val _ = computeLib.add_funs [trCodeTheory.blk_len_compute, trCodeTheory.blk_code_compute];
val _ = add_bodies ["vmProg", "vmFloatProg", "nfrunProg"];

fun hex s =
  let
    fun go [] = []
      | go (a :: b :: r) = valOf (StringCvt.scanString (Int.scan StringCvt.HEX) (String.implode [a, b])) :: go r
      | go _ = raise Fail "trFileLib: an odd number of digits"
  in go (String.explode s) end;

fun compile {name, block, bytes} =
  let
    val ints = List.concat (map hex bytes)
    val lit = listSyntax.mk_list (map (fn i => wordsSyntax.mk_wordii (i, 8)) ints, wordsSyntax.mk_int_word_type 8)
    val file = name ^ "_file"
    val _ = new_definition (file ^ "_def", mk_eq (mk_var (file, type_of lit), lit))
    val _ = computeLib.add_persistent_funs [file ^ "_def"]
    val decls = list_mk_comb (prim_mk_const {Name = "tr_decls", Thy = "trCode"},
                              [numSyntax.term_of_int block, prim_mk_const {Name = file, Thy = current_theory ()}])
    val _ = panCompileLib.compile {name = name, decls = decls, file = name ^ "_compiled.S", exports = NONE, faithful = false}
    val f = BinIO.openOut (name ^ ".nfb")
  in List.app (fn i => BinIO.output1 (f, Word8.fromInt i)) ints; BinIO.closeOut f end;
end
