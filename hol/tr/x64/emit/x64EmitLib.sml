(* The function's bytes for a .nfb file, as x64Emit's x64_bytes_eval gives them, evaluated in the logic: the bytes written are the right
   side of a theorem whose left side is x64_bytes T x64_vloc (K cov) (loaded_prog f im), where parse accepts f as im. *)
structure x64EmitLib :> x64EmitLib =
struct
open HolKernel boolLib bossLib wordsLib fileTheory x64EmitTheory;

val lims = ``<| max_code := 2 ** 64 ; max_mem := 2 ** 64 ; max_io := 2 ** 64 ; max_caps := 2 ** 64 ; allow_modules := 1w |> : limits``;

val () = computeLib.add_funs [x64Theory.encode_def, x64Theory.rex_prefix_def, x64Theory.not_byte_def, x64Theory.is_rax_def, x64Theory.Zsize_width_def, indexedListsTheory.findi_def];
(* ntlLoop's chain has an existential that evaluation leaves stuck; x64Emit's chain_compute is it as a case. The constants whose
   compiled equations took chain's in when their theories were loaded are added again after it. *)
val () = computeLib.del_consts [``ntlLoop$chain``, ``x64Loop$lp_ok``, ``x64Loop$loop_at``, ``x64Loop$lblock``, ``x64Run$blen``];
val () = computeLib.add_funs [x64EmitTheory.chain_compute, x64LoopTheory.lp_ok_def, x64LoopTheory.loop_at_def, x64LoopTheory.lblock_def,
                              x64RunTheory.blen_def];
val () = computeLib.add_funs (map #2 (List.filter (fn (n, _) => String.isPrefix "e_" n) (DB.definitions "x64")));

fun bytes_thm_with vloc cov ints =
  let
    val fb = listSyntax.mk_list (map (fn i => wordsSyntax.mk_wordii (i, 8)) ints, ``:word8``)
    val pth = EVAL ``parse ^lims ^fb``
    val (c, im) = dest_comb (rhs (concl pth))
    val _ = (is_const c andalso fst (dest_const c) = "Accepted") orelse
            raise Fail ("x64EmitLib: the file is refused: " ^ term_to_string (rhs (concl pth)))
    val k = numSyntax.term_of_int cov
    val th = INST [``vloc : num -> loc`` |-> vloc, ``cov : num -> num`` |-> ``K ^k : num -> num``,
                   ``p : prog`` |-> ``loaded_prog ^fb ^im``] x64_bytes_eval
    (* The places of the blocks are evaluated once, before the rest, so that each use of them is a lookup in a list. *)
    val ltm = find_term (fn t => is_comb t andalso (case strip_comb t of (c, [_, _]) => is_const c andalso fst (dest_const c) = "locs" | _ => false))
                        (rhs (concl th))
    val th = PURE_ONCE_REWRITE_RULE [EVAL ltm] th
    val ith = CONV_RULE (RAND_CONV EVAL) th
    val _ = listSyntax.is_list (rhs (concl ith)) andalso null (hyp ith) orelse raise Fail "x64EmitLib: no bytes"
  in (pth, ith) end;

fun bytes_thm cov ints = bytes_thm_with ``x64_vloc`` cov ints;

fun emit_with vloc cov (nfb, out) =
  let
    val f = BinIO.openIn nfb
    val ints = map Word8.toInt (Word8Vector.foldr (op ::) [] (BinIO.inputAll f))
    val _ = BinIO.closeIn f
    val (_, ith) = bytes_thm_with vloc cov ints
    val bs = map (Word8.fromInt o wordsSyntax.uint_of_word) (fst (listSyntax.dest_list (rhs (concl ith))))
    val g = BinIO.openOut out
  in BinIO.output (g, Word8Vector.fromList bs); BinIO.closeOut g end;
fun emit cov (nfb, out) = emit_with ``x64_vloc`` cov (nfb, out);
end
