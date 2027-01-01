(* Backend B on x86-64 (docs/design/translator.md): nftr-x64, a .nfb file to the bytes of its x86-64 code, as a function CakeML's
   translator takes.

   nftr_thm: for a file the machine's parse accepts, nftr's output is the bytes of x64_bytes_plain x64_vloc (K 32) for the file's program,
   the code x64_run_correct is about. nftr_accepts: every such file gets an output. *)
Theory x64Nftr
Ancestors
  list rich_list mlstring mlvector machine file x64Run x64Emit x64Fbytes x64Zenc

Definition nftr_def:
  nftr s =
    case s_parse s of
    | INL e => INL (concat [strlit "nftr-x64: this file cannot be translated: "; e; strlit "\n"])
    | INR (n, off, ms, m) =>
        INR (out_bytes (z_bytes (\i. 32) (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n m))
End

(* What nftr-x64 writes, for a file the machine's parse accepts: the bytes of x64_bytes_plain x64_vloc (K 32) for the file's program. *)
Theorem nftr_thm:
  nftr s = INR res ==>
  ?im. parse no_limits (sbytes s) = Accepted im /\ sbytes res = x64_bytes_plain x64_vloc (K 32) (loaded_prog (sbytes s) im)
Proof
  strip_tac >> fs [nftr_def] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> fs [] >> PairCases_on `y` >>
  rename1 `s_parse s = INR (n, off, ms, m)` >> fs [] >> strip_tac >> fs [] >> rw [sbytes_out] >>
  `(\i : num. 32n) = K 32` by simp [FUN_EQ_THM] >> pop_assum SUBST1_TAC >>
  rewrite_tac [z_bytes_thm] >> irule f_bytes_thm >> simp [loaded_prog_def, ft_of_def, length_def, sub_def] >> rw [] >>
  `s_fetch s (code_off im) ms i = machine$fetch (loaded_prog (sbytes s) im) i` by (irule s_fetch_thm >> simp []) >>
  fs [loaded_prog_def]
QED

(* nftr-x64 translates every file the machine's parse accepts. *)
Theorem nftr_accepts:
  parse no_limits (sbytes s) = Accepted im ==> ?res. nftr s = INR res
Proof
  strip_tac >> simp [nftr_def] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> simp [] >> PairCases_on `y` >> simp []
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("nftr_thm", nftr_thm), ("nftr_accepts", nftr_accepts)];
