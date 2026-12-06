(* trFileLib for another target: one file through the translator and CakeML's x64 or RISC-V compiler, in the logic (panTargetLib).

   compile {target = t, name = "x", block = L, bytes = h} defines x_t_file, the .nfb file whose bytes h gives in hexadecimal, and saves
   what panTargetLib.compile does for tr_decls L x_t_file, under names that begin x_t (x_t_bytes, x_t_oracle and so on). It writes
   x.nfb, the file's bytes, and x_compiled_t.S, the assembly of the bytes the file's theorem for t is about. *)
structure trTargetFileLib :> trTargetFileLib =
struct
open preamble panTargetLib;

(* As in trFileLib. *)
val _ = Feedback.set_trace "TheoryPP.include_html_docs" 0;

val _ = computeLib.del_consts [prim_mk_const {Name = "blk_len", Thy = "ntlPan"}, prim_mk_const {Name = "blk_code", Thy = "ntlPan"}];
val _ = computeLib.add_funs [trCodeTheory.blk_len_compute, trCodeTheory.blk_code_compute];
val _ = add_bodies ["vmProg", "vmFloatProg", "nfrunProg"];

fun hex s =
  let
    fun go [] = []
      | go (a :: b :: r) = valOf (StringCvt.scanString (Int.scan StringCvt.HEX) (String.implode [a, b])) :: go r
      | go _ = raise Fail "trTargetFileLib: an odd number of digits"
  in go (String.explode s) end;

fun compile {target, name, block, bytes} =
  let
    val ints = List.concat (map hex bytes)
    val lit = listSyntax.mk_list (map (fn i => wordsSyntax.mk_wordii (i, 8)) ints, wordsSyntax.mk_int_word_type 8)
    val nm = name ^ "_" ^ target
    val file = nm ^ "_file"
    val _ = new_definition (file ^ "_def", mk_eq (mk_var (file, type_of lit), lit))
    val _ = computeLib.add_persistent_funs [file ^ "_def"]
    val decls = list_mk_comb (prim_mk_const {Name = "tr_decls", Thy = "trCode"},
                              [numSyntax.term_of_int block, prim_mk_const {Name = file, Thy = current_theory ()}])
    val _ = panTargetLib.compile {target = target, name = nm, decls = decls, file = name ^ "_compiled_" ^ target ^ ".S"}
    val f = BinIO.openOut (name ^ ".nfb")
  in List.app (fn i => BinIO.output1 (f, Word8.fromInt i)) ints; BinIO.closeOut f end;
end
