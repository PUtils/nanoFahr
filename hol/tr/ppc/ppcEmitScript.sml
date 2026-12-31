(* Backend P, NTL to 32-bit PowerPC (docs/design/translator-ppc.md): the bytes of the function for a program, to be written out and run.

   The function is a prologue, the body (ppc_words, the code ppc_run_correct is about) and an epilogue, each word big-endian. The
   prologue makes a frame of 80 bytes under the SysV ABI, saves the link register in the caller's frame and r14 to r31 in its own;
   the epilogue restores them and returns. Neither is in the model, which has no stwu, stmw or lmw: they are fixed words, the same
   for every program. The body starts with the control block in r3 and vm_step's address in r4, which the prologue leaves as the
   caller passed them, and leaves by a branch to the word after it, the epilogue's first. *)
Theory ppcEmit
Ancestors
  list rich_list ppcEnc ppcRun

(* A word's bytes, most significant first. *)
Definition be4_def:
  be4 (w : word32) = [w2w (w >>> 24); w2w (w >>> 16); w2w (w >>> 8); w2w w] : word8 list
End

(* mflr r0; stwu r1,-80(r1); stw r0,84(r1); stmw r14,8(r1) *)
Definition pro_words_def:
  pro_words = [0x7C0802A6w; 0x9421FFB0w; 0x90010054w; 0xBDC10008w] : word32 list
End

(* lmw r14,8(r1); lwz r0,84(r1); mtlr r0; addi r1,r1,80; blr *)
Definition epi_words_def:
  epi_words = [0xB9C10008w; 0x80010054w; 0x7C0803A6w; 0x38210050w; 0x4E800020w] : word32 list
End

Definition ppc_bytes_def:
  ppc_bytes p = FLAT (MAP be4 (pro_words ++ ppc_words p ++ epi_words))
End

(* The body is at byte 16, each of its words in four bytes. *)
Theorem ppc_bytes_body:
  ppc_bytes p = FLAT (MAP be4 pro_words) ++ FLAT (MAP be4 (ppc_words p)) ++ FLAT (MAP be4 epi_words) /\
  LENGTH (FLAT (MAP be4 pro_words)) = 16 /\ LENGTH (FLAT (MAP be4 (ppc_words p))) = 4 * LENGTH (ppc_words p)
Proof
  simp [ppc_bytes_def, FLAT_APPEND, pro_words_def, be4_def] >>
  `!ws. LENGTH (FLAT (MAP be4 ws)) = 4 * LENGTH ws` by (Induct >> simp [be4_def]) >> simp []
QED

(* No cheat and no oracle, for every theorem of this theory. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          (DB.thms "-");
