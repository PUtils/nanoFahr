(* What nftra.sh's theory does around trFileLib or trTargetFileLib, for one file and one target.

   check bytes stops early, before anything is compiled, if file_ok does not hold of the file whose bytes the hexadecimal strings give:
   the loader would refuse it, and tr_file_correct does not apply.

   prove {target, name, block}, after the file's compile in the current theory, puts what the compile saved into the target's
   tr_file_correct and saves the result as name_compiled_correct (Arm64) or name_compiled_correct_t (t = x64 or riscv), as trFiles,
   trFilesX64 and trFilesRiscv do for the benchmarks. It fails if the theorem rests on a cheat or an oracle.

   The target's theories are looked up by name, so this library loads with only the one target's theories as ancestors. *)
structure nftraLib :> nftraLib =
struct
open HolKernel boolLib bossLib;

fun hex s =
  let
    fun go [] = []
      | go (a :: b :: r) = valOf (StringCvt.scanString (Int.scan StringCvt.HEX) (String.implode [a, b])) :: go r
      | go _ = raise Fail "nftraLib: an odd number of digits"
  in go (String.explode s) end;

fun check bytes =
  let
    val lit = listSyntax.mk_list (map (fn i => wordsSyntax.mk_wordii (i, 8)) (List.concat (map hex bytes)),
                                  wordsSyntax.mk_int_word_type 8)
    val ok = rhs (concl (EVAL (mk_comb (prim_mk_const {Name = "file_ok", Thy = "trCompiled"}, lit))))
  in
    if Teq ok then () else raise Fail "nftra: the loader refuses this file (file_ok does not hold), so it is not translated"
  end;

fun prove {target, name, block} =
  let
    val (thy, correct, config, nm, out) =
      case target of
        "arm8" => ("trCompiled", "tr_file_correct", "tr_config_def", name, name ^ "_compiled_correct")
      | "x64" => ("trCompiledX64", "tr_file_correct_x64", "tr_config_x64_def", name ^ "_x64", name ^ "_compiled_correct_x64")
      | "riscv" => ("trCompiledRiscv", "tr_file_correct_riscv", "tr_config_riscv_def", name ^ "_riscv",
                    name ^ "_compiled_correct_riscv")
      | _ => raise Fail ("nftra: no target " ^ target ^ "; the targets are arm8, x64 and riscv")
    val compiled = REWRITE_RULE [GSYM (DB.fetch "-" (nm ^ "_pan_to_word")), GSYM (DB.fetch thy config)]
                                (DB.fetch "-" (nm ^ "_from_word_0"))
    val file = prim_mk_const {Name = nm ^ "_file", Thy = current_theory ()}
    val ok = EQT_ELIM (EVAL (mk_comb (prim_mk_const {Name = "file_ok", Thy = "trCompiled"}, file)))
    val th = MATCH_MP (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] (DB.fetch thy correct)) compiled) ok
    val _ = if numSyntax.int_of_term (List.nth (snd (strip_comb (rand (concl th))), 3)) = block then ()
            else raise Fail "nftra: the theorem is not about the block length asked for"
    val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
    val bad = List.filter (fn t => t <> "DISK_THM") oracles @ axioms
    val _ = if null bad then () else raise Fail (out ^ " rests on " ^ String.concatWith ", " bad)
  in save_thm (out, th) end;
end
