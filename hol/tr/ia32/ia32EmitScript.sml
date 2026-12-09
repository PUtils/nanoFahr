(* NTL to IA-32 (docs/design/translator-ia32.md): the bytes of the function for a program, to be written out and run.

   ia32_image p is the function's code, fcode p, then the jr table: the offset of each pc's block, a little-endian word each, where
   ia32_run_correct's layout puts it (tb). ia32_image_eval is the same with the offsets of the blocks computed once (locs), so that
   evaluating it for a program costs about one pass over its blocks; emit/ia32EmitLib.sml evaluates it for a .nfb file. *)
Theory ia32Emit
Ancestors
  list rich_list machine ia32Ins ia32Data ia32Block ia32Func ia32Main
Libs
  wordsLib

Definition locs_def:
  locs (a : num) [] = [a] /\ locs a (x :: xs) = a :: locs (a + x) xs
End
Theorem locs_len:
  !xs a. LENGTH (locs a xs) = LENGTH xs + 1
Proof
  Induct >> simp [locs_def]
QED
Theorem locs_el:
  !xs a i. i <= LENGTH xs ==> EL i (locs a xs) = a + SUM (TAKE i xs)
Proof
  Induct >> simp [locs_def] >> rpt strip_tac >> Cases_on `i` >> simp [locs_def]
QED
Definition locf_def:
  locf p l i = if i < LENGTH l then EL i l else loc p i
End
Theorem locf_loc:
  locf p (locs 92 (GENLIST (blen p) p.code_len)) = loc p
Proof
  simp [FUN_EQ_THM, locf_def, locs_len] >> rpt strip_tac >> rw [] >>
  `x <= p.code_len` by decide_tac >> simp [locs_el, loc_def, listTheory.TAKE_GENLIST, arithmeticTheory.MIN_DEF] >>
  Cases_on `x < p.code_len` >> simp [] >> `x = p.code_len` by decide_tac >> simp []
QED
Definition ia32_image_def:
  ia32_image p = bytes (fcode p) ++ FLAT (GENLIST (\i. word2bytes 4 (n2w (loc p i) : word32)) p.code_len)
End
Theorem ia32_image_eval:
  ia32_image p =
    let l = locf p (locs 92 (GENLIST (blen p) p.code_len)) in
      bytes (entry_code ++ (res_code 0 p.code_len (l p.code_len) 68 ++ jp_code (l p.code_len + 11) ++ hp_code ++ call_code ++
                            ret_code 0 81) ++ FLAT (GENLIST (\i. block l 57 42 p (l i) i) p.code_len) ++ leave_code) ++
      FLAT (GENLIST (\i. word2bytes 4 (n2w (l i) : word32)) p.code_len)
Proof
  rewrite_tac [locf_loc, LET_THM] >> BETA_TAC >>
  rewrite_tac [ia32_image_def, fcode_def, body_def, shared_def, blocks_def, listTheory.APPEND_ASSOC]
QED
