(* sel. The else register rides in the immediate, which decode takes only below 16: the VM tests it a byte at a time, so the machine's
   use of it is stated on the bytes too, in place of imm_forms. *)
Theory vmOpT40
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStep
Libs
  preamble vmOpsLib

val byte_lt = prove(``w2n (b:word8) < 256``, mp_tac (Q.ISPEC `b:word8` w2n_lt) >> simp[]);

val imm_sum = prove(``w2n (imm_of_bytes b4 b5 b6 b7) = w2n b4 + 256 * w2n b5 + 65536 * w2n b6 + 16777216 * w2n b7``,
  `w2n b4 < 256 /\ w2n b5 < 256 /\ w2n b6 < 256 /\ w2n b7 < 256` by simp[byte_lt] >>
  simp[imm_of_bytes_def, arithmeticTheory.LESS_MOD]);

val imm_dec = prove(``w2n (imm_of_bytes b4 b5 b6 b7) < 16 <=> w2n b4 < 16 /\ b5 = 0w /\ b6 = 0w /\ b7 = 0w``,
  rewrite_tac[imm_sum, GSYM w2n_eq_0] >> decide_tac);

val imm_val = prove(``b5 = 0w /\ b6 = 0w /\ b7 = 0w ==> w2n (imm_of_bytes b4 b5 b6 b7) = w2n b4``,
  rw[imm_sum]);

val w2n_byte = prove(``w2n (n2w (w2n (b:word8)) : word64) = w2n b``,
  `w2n b < 256` by simp[byte_lt] >> simp[]);

Theorem vm_step_op40 = prove (fst (op_thm 40), setup_tac >> leaf_with [imm_dec, imm_val, w2n_byte]);
