(* The loader's view of a kernel is chan_step's: its decoder (dkernel) is dec_kernel, which checks the barriers after decoding where
   the loader checks them as it goes, and its counts (scells, snr, sdepth) are stmt_cells, stmt_regs_n and frames_n. So load_correct
   and prep_correct speak of the kernel chan_step loads and of the room it counts. *)
Theory chanLoad
Ancestors
  gpuMachine gpuRep gpuLoad gpuChannel
Libs
  preamble

Theorem dexp_eq:
  !n ws. dexp n ws = dec_exp n ws
Proof
  Induct >> simp[dexp_def, dec_exp_def] >> rpt gen_tac >> Cases_on `ws` >> simp[] >> rw[] >>
  rpt (CASE_TAC >> fs[])
QED

Theorem dstmt_eq:
  !n f ws. dstmt n f ws =
    case dec_stmt n ws of
      NONE => NONE
    | SOME (s, r) => if (if f then barrier_free s else kernel_ok_stmt s) then SOME (s, r) else NONE
Proof
  Induct >> simp[dstmt_def, dec_stmt_def] >> rpt gen_tac >> Cases_on `ws` >> simp[] >>
  simp[dexp_eq, dsp_def, dec_space_def] >> rw[barrier_free_def, kernel_ok_stmt_def] >>
  rpt (CASE_TAC >> gvs[barrier_free_def, kernel_ok_stmt_def])
QED

Theorem dkernel_eq:
  dkernel ws = dec_kernel ws
Proof
  rw[dkernel_def, dec_kernel_def, dstmt_eq, kernel_ok_def] >> rpt (CASE_TAC >> fs[])
QED

Theorem ecells_eq:
  !e. ecells e = exp_cells e
Proof
  Induct >> simp[ecells_def, exp_cells_def]
QED

Theorem scells_eq:
  !s. scells s = stmt_cells s
Proof
  Induct >> simp[scells_def, stmt_cells_def, ecells_eq]
QED

Theorem enr_eq:
  !e. enr e = exp_regs_n e
Proof
  Induct >> simp[enr_def, exp_regs_n_def]
QED

Theorem snr_eq:
  !s. snr s = stmt_regs_n s
Proof
  Induct >> simp[snr_def, stmt_regs_n_def, enr_eq]
QED

Theorem sdepth_eq:
  !s. sdepth s = frames_n s
Proof
  Induct >> simp[sdepth_def, frames_n_def]
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "chanLoad");
