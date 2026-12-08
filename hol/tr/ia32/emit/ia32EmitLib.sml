(* The function's bytes for a .nfb file, as ia32Emit's ia32_image_eval gives them, evaluated in the logic: the bytes written are the
   right side of a theorem whose left side is ia32_image (loaded_prog f im), where parse accepts f as im. *)
structure ia32EmitLib :> ia32EmitLib =
struct
open HolKernel boolLib bossLib wordsLib fileTheory ia32EmitTheory;

val lims = ``<| max_code := 2 ** 64 ; max_mem := 2 ** 64 ; max_io := 2 ** 64 ; max_caps := 2 ** 64 ; allow_modules := 1w |> : limits``;

fun image_thm ints =
  let
    val fb = listSyntax.mk_list (map (fn i => wordsSyntax.mk_wordii (i, 8)) ints, ``:word8``)
    val pth = EVAL ``parse ^lims ^fb``
    val (c, im) = dest_comb (rhs (concl pth))
    val _ = (is_const c andalso fst (dest_const c) = "Accepted") orelse raise Fail ("ia32EmitLib: the file is refused: " ^ term_to_string (rhs (concl pth)))
    val ith = CONV_RULE (RAND_CONV EVAL) (INST [``p : prog`` |-> ``loaded_prog ^fb ^im``] ia32_image_eval)
    val _ = listSyntax.is_list (rhs (concl ith)) andalso null (hyp ith) orelse raise Fail "ia32EmitLib: no image"
  in (pth, ith) end;

fun emit (nfb, out) =
  let
    val f = BinIO.openIn nfb
    val ints = map Word8.toInt (Word8Vector.foldr (op ::) [] (BinIO.inputAll f))
    val _ = BinIO.closeIn f
    val (_, ith) = image_thm ints
    val bs = map (Word8.fromInt o wordsSyntax.uint_of_word) (fst (listSyntax.dest_list (rhs (concl ith))))
    val g = BinIO.openOut out
  in BinIO.output (g, Word8Vector.fromList bs); BinIO.closeOut g end;
end
