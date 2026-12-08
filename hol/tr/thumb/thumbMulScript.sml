(* Backend T: NAlu Mul, the low 64 bits of a product, from 32-bit muls (thumbLower). x * y is split into the six 32-bit products the
   code makes (mul_split, by ring arithmetic on 64-bit words); with those products as variables, what the code does with them is
   additions, shifts and carries (sum_lo, sum_hi). *)
Theory thumbMul
Ancestors
  machine ntl thumbStep thumbLower
Libs
  wordsLib blastLib dep_rewrite thumbLowerLib

(* A product of two 16-bit values fits in 32 bits. *)
Theorem mul_small[local]:
  !a b : word32. a <+ 65536w /\ b <+ 65536w ==> (w2w (a * b) : word64) = w2w a * w2w b
Proof
  Cases >> Cases >> simp_tac std_ss [wordsTheory.word_lo_n2w, wordsTheory.word_mul_n2w, wordsTheory.w2w_def, wordsTheory.w2n_n2w] >>
  fs [wordsTheory.dimword_def] >> rpt strip_tac >>
  `n * n' < 4294967296` by (`n * n' <= 65535 * 65535` by (irule arithmeticTheory.LESS_MONO_MULT2 >> simp []) >> simp []) >>
  simp [wordsTheory.word_mul_n2w]
QED

(* Shifted up by 32, only a product's low 32 bits are left. *)
Theorem mul_lsl32[local]:
  !a b : word32. (w2w (a * b) : word64) << 32 = (w2w a * w2w b) << 32
Proof
  Cases >> Cases >> simp_tac std_ss [wordsTheory.word_mul_n2w, wordsTheory.w2w_def, wordsTheory.w2n_n2w, wordsTheory.WORD_MUL_LSL] >>
  fs [wordsTheory.dimword_def] >>
  `18446744073709551616 = 4294967296 * 4294967296` by simp [] >> pop_assum SUBST1_TAC >>
  simp [arithmeticTheory.MOD_COMMON_FACTOR]
QED

Theorem split32[local]:
  !x : word64. x = w2w ((63 >< 32) x : word32) << 32 + w2w ((31 >< 0) x : word32)
Proof
  BBLAST_TAC
QED

Theorem split16[local]:
  !x : word32. (w2w x : word64) = w2w (x >>> 16) << 16 + w2w ((x << 16) >>> 16)
Proof
  BBLAST_TAC
QED

Theorem halves_small[local]:
  !x : word32. x >>> 16 <+ 65536w /\ (x << 16) >>> 16 <+ 65536w
Proof
  BBLAST_TAC
QED

Theorem ring_form[local]:
  !A B X1 X0 Y1 Y0 : word64.
    (A << 32 + (X1 << 16 + X0)) * (B << 32 + (Y1 << 16 + Y0)) =
    ((Y1 << 16 + Y0) * A) << 32 + ((X1 << 16 + X0) * B) << 32 + (Y1 * X1) << 32 + ((Y0 * X1) << 16 + (X0 * Y1) << 16) +
    Y0 * X0
Proof
  simp_tac std_ss [wordsTheory.WORD_MUL_LSL] >> CONV_TAC (DEPTH_CONV wordsLib.WORD_ARITH_CONV)
QED

Theorem mul_split0[local]:
  !xh xl yh yl : word32.
    (w2w xh << 32 + w2w xl) * (w2w yh << 32 + w2w yl) : word64 =
    (w2w (yl * xh) + w2w (xl * yh)) << 32 + w2w ((yl >>> 16) * (xl >>> 16)) << 32 +
    (w2w (((yl << 16) >>> 16) * (xl >>> 16)) + w2w (((xl << 16) >>> 16) * (yl >>> 16))) << 16 +
    w2w (((yl << 16) >>> 16) * ((xl << 16) >>> 16))
Proof
  rpt gen_tac >> rewrite_tac [wordsTheory.WORD_ADD_LSL, mul_lsl32] >> DEP_REWRITE_TAC [mul_small] >>
  rewrite_tac [halves_small] >>
  qspec_then `xl` assume_tac split16 >> qspec_then `yl` assume_tac split16 >> once_asm_rewrite_tac [] >>
  MATCH_ACCEPT_TAC ring_form
QED

(* x * y from the six 32-bit products the code makes, in its order of operands. *)
Theorem mul_split:
  !x y : word64.
    x * y =
    (w2w (((31 >< 0) y : word32) * (63 >< 32) x) + w2w (((31 >< 0) x : word32) * (63 >< 32) y)) << 32 +
    w2w ((((31 >< 0) y : word32) >>> 16) * (((31 >< 0) x : word32) >>> 16)) << 32 +
    (w2w (((((31 >< 0) y : word32) << 16) >>> 16) * (((31 >< 0) x : word32) >>> 16)) +
     w2w (((((31 >< 0) x : word32) << 16) >>> 16) * (((31 >< 0) y : word32) >>> 16))) << 16 +
    w2w (((((31 >< 0) y : word32) << 16) >>> 16) * ((((31 >< 0) x : word32) << 16) >>> 16))
Proof
  rpt gen_tac >> CONV_TAC (LHS_CONV (BINOP_CONV (REWR_CONV split32))) >> MATCH_ACCEPT_TAC mul_split0
QED

(* The 64-bit sum of the six partial products, in 32-bit halves. One BBLAST over the whole sum is far too slow (adder
   reordering is hard for SAT), so peel the high products off first. *)
Theorem peel_hi[local]:
  !v : word64 d. (63 >< 32) (v + w2w (d : word32) << 32) = (63 >< 32) v + d : word32
Proof
  BBLAST_TAC
QED

Theorem peel_lo[local]:
  !v : word64 d. (31 >< 0) (v + w2w (d : word32) << 32) = (31 >< 0) v : word32
Proof
  BBLAST_TAC
QED

Theorem lo3[local]:
  !a b c : word32. (31 >< 0) ((w2w a : word64) + w2w b << 16 + w2w c << 16) = b << 16 + c << 16 + a : word32
Proof
  BBLAST_TAC
QED

Theorem hi3[local]:
  !a b c : word32. (63 >< 32) ((w2w a : word64) + w2w b << 16 + w2w c << 16) =
    (if b + c <+ c then 1w else 0w) << 16 + (b + c) >>> 16 + (if b << 16 + c << 16 + a <+ a then 1w else 0w) : word32
Proof
  rpt gen_tac >> rpt (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem sum_lo[local]:
  !(a : word32) (b : word32) (c : word32) (d : word32) (e : word32) (f : word32).
    (31 >< 0) ((w2w a : word64) + w2w b << 16 + w2w c << 16 + w2w d << 32 + w2w e << 32 + w2w f << 32) =
    b << 16 + c << 16 + a : word32
Proof
  rpt gen_tac >> rewrite_tac [peel_lo, lo3]
QED

Theorem sum_hi[local]:
  !(a : word32) (b : word32) (c : word32) (d : word32) (e : word32) (f : word32).
    (63 >< 32) ((w2w a : word64) + w2w b << 16 + w2w c << 16 + w2w d << 32 + w2w e << 32 + w2w f << 32) =
    (if b + c <+ c then 1w else 0w) << 16 + (b + c) >>> 16 + (if b << 16 + c << 16 + a <+ a then 1w else 0w) + d + e + f
Proof
  rpt gen_tac >> rewrite_tac [peel_hi, hi3]
QED

Theorem mul_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c mul_ops) ==>
  op_post s a (alu_eval Mul (s.regs b) (s.regs c)) ts (bin a b c mul_ops)
Proof
  op_tac_v (rewrite_tac [alu_eval_def, mul_split] >> simp awc_rws >> gen_muls >> rpt gen_tac >>
            rewrite_tac [sum_lo, sum_hi] >> rpt (IF_CASES_TAC >> pop_assum mp_tac) >> simp_tac (srw_ss () ++ WORD_ss) [])
    [``a : num``, ``b : num``, ``c : num``]
QED
