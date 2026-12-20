(* Backend T (docs/design/translator-thumb.md): nftr-thumb, a .nfb file to the bytes of its Thumb code, as a function CakeML's
   translator takes.

   nftr_thm: for a file the machine's parse accepts, nftr's output is thumb_bytes of the file's program, the code thumb_call_correct
   is about. nftr_accepts: every such file gets an output. *)
Theory thumbNftr
Ancestors
  list rich_list mlstring mlvector machine file thumbEmit thumbFbytes

Definition nftr_def:
  nftr s =
    case s_parse s of
    | INL e => INL (concat [strlit "nftr-thumb: this file cannot be translated: "; e; strlit "\n"])
    | INR (n, off, ms, m) => INR (out_bytes (f_bytes (ft_of (Vector (GENLIST (s_fetch s off ms) n))) n))
End

(* What nftr-thumb writes, for a file the machine's parse accepts: thumb_bytes of the file's program. *)
Theorem nftr_thm:
  nftr s = INR res ==>
  ?im. parse no_limits (sbytes s) = Accepted im /\ sbytes res = thumb_bytes (loaded_prog (sbytes s) im)
Proof
  strip_tac >> fs [nftr_def] >> mp_tac s_parse_thm >> Cases_on `s_parse s` >> fs [] >> PairCases_on `y` >>
  rename1 `s_parse s = INR (n, off, ms, m)` >> fs [] >> strip_tac >> fs [] >> rw [sbytes_out] >>
  irule f_bytes_thm >> simp [loaded_prog_def, ft_of_def, length_def, sub_def] >> rw [] >>
  `s_fetch s (code_off im) ms i = machine$fetch (loaded_prog (sbytes s) im) i` by (irule s_fetch_thm >> simp []) >>
  fs [loaded_prog_def]
QED

(* nftr-thumb translates every file the machine's parse accepts. *)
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
