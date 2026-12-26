(* nftr-ppc compiled to Arm64 in the logic: the bytes of nftr-ppc.S are computed by CakeML's compiler inside HOL4. The program runs
   on an Arm64 host and writes PowerPC code. *)
Theory ppcNftrCompile
Ancestors
  ppcNftrProg arm8_config
Libs
  preamble eval_cake_compile_arm8Lib

Theorem nftr_compiled =
  eval_cake_compile_arm8 "" nftr_prog_def "nftr-ppc.S";

(* No cheat and no oracle, for every theorem of this theory. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          (DB.thms "-");
