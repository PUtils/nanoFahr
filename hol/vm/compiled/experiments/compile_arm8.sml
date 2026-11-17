(* The compile experiment of docs/design/hol4-compiled-code.md: nfrun_decls to Arm64 bytes in the logic. Run from hol/vm/compiled,
   after nfrunCodeTheory is built: $HOLDIR/bin/hol < experiments/compile_arm8.sml. About two hours and 3.3 GB. *)
load "nfrunCodeTheory"; load "pan_to_wordTheory"; load "backend_arm8_cvTheory"; load "cv_transLib"; load "preamble"; load "parmoveTheory"; load "reg_allocTheory"; load "basicComputeLib";
use (valOf (OS.Process.getEnv "CAKEMLDIR") ^ "/unverified/reg_alloc/reg_alloc.sml");
use (valOf (OS.Process.getEnv "CAKEMLDIR") ^ "/compiler/backend/reg_alloc/reg_allocComputeLib.sml");
open HolKernel boolLib bossLib cv_transLib nfrunCodeTheory preamble;
fun report s = print ("\nREPORT " ^ s ^ " --- " ^ Date.toString (Date.fromTimeLocal (Time.now())) ^ "\n");
val body_defs =
  List.concat (map (fn thy => List.mapPartial (fn (n, th) => if String.isSuffix "_body_def" n then SOME th else NONE)
                                (DB.definitions thy)) ["vmProg", "vmFloatProg", "nfrunProg"]);
val _ = computeLib.add_funs body_defs;
val wth = EVAL ``pan_to_word$compile_prog ARMv8 nfrun_decls``;
val _ = report "pan_to_word EVAL done";
val nf_wprog_def = Feedback.trace ("Theory.allow_rebinds", 1) (mk_abbrev "nf_wprog") (rhs (concl wth));
val _ = cv_trans_deep_embedding EVAL nf_wprog_def;
val _ = report "deep embedding done";
val c = rhs (concl (EVAL ``arm8_config$arm8_backend_config``));
val in1 = ``FST (backend_arm8$to_livesets_0_arm8 (^c, nf_wprog, LN))``;
val graphs_raw = cv_eval_raw in1 |> rconc;
val _ = report "livesets done";
val oracles = reg_allocComputeLib.get_oracle_raw reg_alloc.Irc graphs_raw;
val _ = report "allocation done";
val oracle_def = Feedback.trace ("Theory.allow_rebinds", 1) (mk_abbrev "nf_oracle") oracles;
val _ = cv_trans_deep_embedding EVAL oracle_def;
val in2 = ``backend_arm8$from_word_0_arm8 (backend$set_oracle ^c nf_oracle, nf_wprog, LN)``;
val th = cv_eval_raw in2;
val _ = report "from_word_0 done";
val _ = print_term (rator (rhs (concl th)) handle _ => rhs (concl th));
val _ = print ("\nRESULT SIZE " ^ Int.toString (term_size (rhs (concl th))) ^ "\n");
