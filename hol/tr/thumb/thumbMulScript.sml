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

(* ---- Mulhu: the 64-bit product of two words, umull_ops ---- *)

Theorem umul_split[local]:
  !u v : word32.
    (w2w u * w2w v : word64) =
    w2w ((u >>> 16) * (v >>> 16)) << 32 +
    (w2w ((u >>> 16) * ((v << 16) >>> 16)) + w2w ((v >>> 16) * ((u << 16) >>> 16))) << 16 +
    w2w (((u << 16) >>> 16) * ((v << 16) >>> 16))
Proof
  rpt gen_tac >> rewrite_tac [wordsTheory.WORD_ADD_LSL] >> DEP_REWRITE_TAC [mul_small] >> rewrite_tac [halves_small] >>
  qspec_then `u` assume_tac split16 >> qspec_then `v` assume_tac split16 >> once_asm_rewrite_tac [] >>
  simp_tac std_ss [wordsTheory.WORD_MUL_LSL] >> CONV_TAC (DEPTH_CONV wordsLib.WORD_ARITH_CONV)
QED

(* What umull_ops leaves in its scratch registers and the carry, as functions of r0 and r2 alone. *)
Definition um_st_def:
  um_st (u : word32) (v : word32) =
    <| r := (0w =+ u) ((2w =+ v) (K 0w)) ; r12 := 0w ; mem := K 0w ; c := F ; c_ok := F ; pc := 0w |>
End

Definition um_j_def:
  um_j (k : word3) u v = (trun umull_ops (um_st u v)).r k
End

Definition um_c_def:
  um_c u v = (trun umull_ops (um_st u v)).c
End

Theorem umull_run:
  !ts. trun umull_ops ts =
       ts with <| r := (0w =+ (31 >< 0) (w2w (ts.r 0w) * w2w (ts.r 2w) : word64))
                         ((1w =+ um_j 1w (ts.r 0w) (ts.r 2w)) ((2w =+ um_j 2w (ts.r 0w) (ts.r 2w))
                         ((3w =+ (63 >< 32) (w2w (ts.r 0w) * w2w (ts.r 2w) : word64))
                         ((4w =+ um_j 4w (ts.r 0w) (ts.r 2w)) ts.r)))) ;
                  pc := ts.pc + 44w ; c := um_c (ts.r 0w) (ts.r 2w) ; c_ok := T |>
Proof
  gen_tac >> rewrite_tac [um_j_def, um_c_def, um_st_def, umull_ops_def] >> run_tac >>
  simp_tac run_ss (wordsTheory.n2w_11 :: tstate_component_equality :: run_rws) >>
  simp_tac std_ss [FUN_EQ_THM] >> Cases_word_value >>
  simp_tac run_ss (wordsTheory.n2w_11 :: combinTheory.APPLY_UPDATE_THM :: run_rws) >>
  rewrite_tac [umul_split] >> simp awc_rws >> gen_muls >> rpt gen_tac >>
  rpt (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem umull_truns:
  !ts. truns umull_ops ts <=> code_at ts.mem ts.pc umull_ops
Proof
  gen_tac >> rewrite_tac [umull_ops_def] >> run_tac >> simp_tac run_ss (wordsTheory.n2w_11 :: run_rws)
QED

Theorem trun_append:
  !l1 l2 ts. trun (l1 ++ l2) ts = trun l2 (trun l1 ts)
Proof
  Induct >> rw [trun_def]
QED

Theorem truns_append:
  !l1 l2 ts. truns (l1 ++ l2) ts <=> truns l1 ts /\ truns l2 (trun l1 ts)
Proof
  Induct >> rw [truns_def, trun_def] >> metis_tac []
QED

(* ---- Mulhu: the specification, as the four products ---- *)

(* The high 64 bits of x * y from the 64-bit products of their 32-bit halves; the arithmetic is vm/arithScript.sml's (mulhu_w), whose
   theory is built on another heap. *)
local
open arithmeticTheory wordsTheory bitTheory
in
val expand = prove(``(x1 * E + x0) * (y1 * E + y0) = (x1 * y1) * (E * E) + (x0 * y1) * E + (x1 * y0) * E + x0 * y0:num``,
  simp[LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >> metis_tac[MULT_ASSOC, MULT_COMM, ADD_ASSOC, ADD_COMM]);
val hi_parts = prove(``x0 < 2 ** 32 /\ y0 < 2 ** 32 ==>
  ((x1 * 2 ** 32 + x0) * (y1 * 2 ** 32 + y0)) DIV 2 ** 64 =
  x1 * y1 + (x0 * y1) DIV 2 ** 32 + (x1 * y0) DIV 2 ** 32 +
  ((x0 * y0) DIV 2 ** 32 + (x0 * y1) MOD 2 ** 32 + (x1 * y0) MOD 2 ** 32) DIV 2 ** 32``,
  strip_tac >> rewrite_tac[expand] >>
  qabbrev_tac `P11 = x1 * y1` >> qabbrev_tac `P01 = x0 * y1` >> qabbrev_tac `P10 = x1 * y0` >> qabbrev_tac `P00 = x0 * y0` >>
  qabbrev_tac `Dm = (P00 DIV 2 ** 32 + P01 MOD 2 ** 32 + P10 MOD 2 ** 32)` >>
  `!k:num. k = k DIV 2 ** 32 * 2 ** 32 + k MOD 2 ** 32` by (gen_tac >> irule (CONJUNCT1 (SPEC_ALL (MATCH_MP DIVISION (EQT_ELIM (EVAL ``0n < 2 ** 32``)))))) >>
  `P00 = P00 DIV 2 ** 32 * 2 ** 32 + P00 MOD 2 ** 32 /\ P01 = P01 DIV 2 ** 32 * 2 ** 32 + P01 MOD 2 ** 32 /\
   P10 = P10 DIV 2 ** 32 * 2 ** 32 + P10 MOD 2 ** 32 /\ Dm = Dm DIV 2 ** 32 * 2 ** 32 + Dm MOD 2 ** 32` by metis_tac[] >>
  pop_assum kall_tac >>
  `P00 MOD 2 ** 32 < 2 ** 32 /\ Dm MOD 2 ** 32 < 2 ** 32` by simp[] >>
  irule DIV_UNIQUE >> qexists_tac `Dm MOD 2 ** 32 * 2 ** 32 + P00 MOD 2 ** 32` >>
  qunabbrev_tac `Dm` >>
  qabbrev_tac `a = P00 DIV 2 ** 32` >> qabbrev_tac `b = P00 MOD 2 ** 32` >>
  qabbrev_tac `c = P01 DIV 2 ** 32` >> qabbrev_tac `d = P01 MOD 2 ** 32` >>
  qabbrev_tac `f = P10 DIV 2 ** 32` >> qabbrev_tac `g = P10 MOD 2 ** 32` >>
  qabbrev_tac `h = (a + d + g) DIV 2 ** 32` >> qabbrev_tac `k = (a + d + g) MOD 2 ** 32` >>
  `a + d + g = h * 2 ** 32 + k` by (qunabbrev_tac `h` >> qunabbrev_tac `k` >> first_x_assum (qspec_then `a + d + g` ACCEPT_TAC)) >>
  rpt (qpat_x_assum `_ = _` mp_tac) >> simp[] >> rpt strip_tac >> fs[] >> decide_tac);
val L1 = prove(``!x:word64. x && 4294967295w = n2w (w2n x MOD 2 ** 32)``,
  gen_tac >> Cases_on `x` >> simp[] >> `4294967295w = n2w (2 ** 32 - 1) : word64` by simp[] >> pop_assum SUBST1_TAC >>
  simp[WORD_AND_EXP_SUB1]);
val L2 = prove(``!x:word64. x >>> 32 = n2w (w2n x DIV 2 ** 32)``,
  gen_tac >> `w2n (x >>> 32) = w2n x DIV 2 ** 32` by simp[w2n_lsr] >> metis_tac[n2w_w2n]);
val L1n = prove(``!a. n2w a && 4294967295w = n2w (a MOD 2 ** 32) : word64``,
  gen_tac >> `4294967295w = n2w (2 ** 32 - 1) : word64` by simp[] >> pop_assum SUBST1_TAC >> simp[WORD_AND_EXP_SUB1]);
val L2n = prove(``!a. a < 2 ** 64 ==> n2w a >>> 32 = n2w (a DIV 2 ** 32) : word64``,
  rpt strip_tac >> fs[L2]);
val mul_lt = prove(``!a b:num. a < 2 ** 32 /\ b < 2 ** 32 ==> a * b < 2 ** 64``,
  rpt strip_tac >> `a * b <= 4294967295 * 4294967295` by (irule LESS_MONO_MULT2 >> fs[]) >> fs[]);
val sum3 = prove(``!a b c:num. a < 2 ** 32 /\ b < 2 ** 32 /\ c < 2 ** 32 ==> a + b + c < 2 ** 64``, simp[]);
val nsplit32 = prove(``!k:num. k = k DIV 2 ** 32 * 2 ** 32 + k MOD 2 ** 32``,
  gen_tac >> irule (CONJUNCT1 (SPEC_ALL (MATCH_MP DIVISION (EQT_ELIM (EVAL ``0n < 2 ** 32``))))));
val mulhu_w = prove(``!x y : word64.
  let x0 = x && 4294967295w in let x1 = x >>> 32 in let y0 = y && 4294967295w in let y1 = y >>> 32 in
  let p00 = x0 * y0 in let p01 = x0 * y1 in let p10 = x1 * y0 in let p11 = x1 * y1 in
  let mid = (p00 >>> 32) + (p01 && 4294967295w) + (p10 && 4294967295w) in
  p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32) = n2w ((w2n x * w2n y) DIV 2 ** 64)``,
  rpt gen_tac >> simp_tac std_ss [LET_THM, L1, L2] >>
  qabbrev_tac `X = w2n x` >> qabbrev_tac `Y = w2n y` >>
  `X < 2 ** 64 /\ Y < 2 ** 64` by (mp_tac (Q.ISPEC `x:word64` w2n_lt) >> mp_tac (Q.ISPEC `y:word64` w2n_lt) >> simp[Abbr`X`, Abbr`Y`]) >>
  `X MOD 2 ** 32 < 2 ** 32 /\ Y MOD 2 ** 32 < 2 ** 32 /\ X DIV 2 ** 32 < 2 ** 32 /\ Y DIV 2 ** 32 < 2 ** 32` by fs[DIV_LT_X] >>
  qabbrev_tac `x0 = X MOD 2 ** 32` >> qabbrev_tac `x1 = X DIV 2 ** 32` >>
  qabbrev_tac `y0 = Y MOD 2 ** 32` >> qabbrev_tac `y1 = Y DIV 2 ** 32` >>
  `x0 * y0 < 2 ** 64 /\ x0 * y1 < 2 ** 64 /\ x1 * y0 < 2 ** 64 /\ x1 * y1 < 2 ** 64` by simp[mul_lt] >>
  `(x0 * y0) DIV 2 ** 32 < 2 ** 32` by fs[DIV_LT_X] >>
  `(x0 * y0) DIV 2 ** 32 + (x0 * y1) MOD 2 ** 32 + (x1 * y0) MOD 2 ** 32 < 2 ** 64` by (
     irule sum3 >> simp[] >> first_assum ACCEPT_TAC) >>
  simp_tac std_ss [word_mul_n2w, word_add_n2w, w2n_n2w, dimword_64] >> fs[] >>
  `X = x1 * 4294967296 + x0 /\ Y = y1 * 4294967296 + y0` by (map_every qunabbrev_tac [`x0`, `x1`, `y0`, `y1`] >> metis_tac[SIMP_RULE std_ss [] nsplit32]) >>
  qpat_x_assum `X = _` (fn th => rewrite_tac[th]) >> qpat_x_assum `Y = _` (fn th => rewrite_tac[th]) >>
  `((x1 * 4294967296 + x0) * (y1 * 4294967296 + y0)) DIV 18446744073709551616 =
     x1 * y1 + (x0 * y1) DIV 4294967296 + (x1 * y0) DIV 4294967296 +
     ((x0 * y0) DIV 4294967296 + (x0 * y1) MOD 4294967296 + (x1 * y0) MOD 4294967296) DIV 4294967296` by (
       mp_tac hi_parts >> simp_tac std_ss [] >> disch_then irule >> simp[]) >>
  pop_assum SUBST1_TAC >> simp[]);

val hi_bound0 = prove (``!(u : word32) (v : word32). ((63 >< 32) (w2w u * w2w v : word64) : word32) <> 0xFFFFFFFFw``,
  Cases >> Cases >> simp_tac std_ss [w2w_def, w2n_n2w, word_mul_n2w, word_extract_n2w, bitTheory.BITS_THM] >> fs [dimword_def] >>
  rpt strip_tac >> `n * n' <= 4294967295 * 4294967295` by (irule LESS_MONO_MULT2 >> simp []) >>
  fs [] >> `n * n' DIV 4294967296 <= 4294967294` by (simp [DIV_LE_X]) >> fs []);
val mulhu_w0 = mulhu_w
end

Theorem lo_w[local]:
  !x : word64. x && 4294967295w = w2w ((31 >< 0) x : word32)
Proof
  BBLAST_TAC
QED

Theorem hi_w[local]:
  !x : word64. x >>> 32 = w2w ((63 >< 32) x : word32)
Proof
  BBLAST_TAC
QED

Theorem mulhu_eq[local]:
  !x y : word64. alu_eval Mulhu x y =
   let x0 = (w2w ((31 >< 0) x : word32) : word64) in let x1 = (w2w ((63 >< 32) x : word32) : word64) in
   let y0 = (w2w ((31 >< 0) y : word32) : word64) in let y1 = (w2w ((63 >< 32) y : word32) : word64) in
   let p00 = x0 * y0 in let p01 = x0 * y1 in let p10 = x1 * y0 in let p11 = x1 * y1 in
   let mid = (p00 >>> 32) + (p01 && 4294967295w) + (p10 && 4294967295w) in
   p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)
Proof
  rpt gen_tac >> simp_tac std_ss [alu_eval_def, LET_THM] >>
  CONV_TAC (LHS_CONV (REWR_CONV (GSYM (SPEC_ALL (SIMP_RULE std_ss [LET_THM] mulhu_w0))))) >>
  simp_tac std_ss [ISPEC ``x : word64`` lo_w, ISPEC ``x : word64`` hi_w, ISPEC ``y : word64`` lo_w, ISPEC ``y : word64`` hi_w]
QED

Theorem p_split[local]:
  !p : word64. ?(h : word32) (l : word32). p = w2w h << 32 + w2w l
Proof
  gen_tac >> qexists_tac `(63 >< 32) p` >> qexists_tac `(31 >< 0) p` >> BBLAST_TAC
QED

Theorem halves_rws[local]:
  !(h : word32) (l : word32).
    (31 >< 0) (w2w h << 32 + w2w l : word64) = l /\ (63 >< 32) (w2w h << 32 + w2w l : word64) = h /\
    (w2w h << 32 + w2w l : word64) >>> 32 = w2w h /\ (w2w h << 32 + w2w l : word64) && 4294967295w = w2w l /\
    4294967295w && (w2w h << 32 + w2w l : word64) = w2w l
Proof
  BBLAST_TAC
QED

(* ---- Mulhu: what the code's additions and carries make of the products' halves ---- *)

Theorem mid_carries[local]:
  !(a : word32) (b : word32) (c : word32). (w2w a + w2w b + w2w c : word64) >>> 32 =
    w2w ((if a + b + c <+ b then 1w else 0w) + (if a + c <+ a then 1w else 0w) : word32)
Proof
  rpt gen_tac >> rpt (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem peel_hl[local]:
  !(X : word64) (H : word32) (L : word32). (63 >< 32) (X + (w2w H << 32 + w2w L)) = (63 >< 32) (X + w2w L) + H : word32
Proof
  BBLAST_TAC
QED

Theorem lo_add[local]:
  !(a : word64) (b : word64). (31 >< 0) (a + b) = (31 >< 0) a + (31 >< 0) b : word32
Proof
  BBLAST_TAC
QED

Theorem lo_w2w[local]:
  !(a : word32). (31 >< 0) (w2w a : word64) = a /\ ((31 >< 0) ((w2w a : word64) << 32) : word32) = 0w
Proof
  BBLAST_TAC
QED

Theorem mulhu_lo[local]:
  !(p : bool) (q : bool) (A : word32) (B : word32) (L : word32) (H : word32).
    (31 >< 0) (w2w ((if p then 1w else 0w) + (if q then 1w else 0w) : word32) + w2w A + w2w B + (w2w H << 32 + w2w L) : word64) =
    (if p then 1w else 0w) + (if q then 1w else 0w) + L + A + B : word32
Proof
  rewrite_tac [lo_add, lo_w2w] >> simp_tac (srw_ss () ++ WORD_ss) []
QED

Theorem carry_in[local]:
  !(X : word64) (L : word32). (63 >< 32) (X + w2w L) = (63 >< 32) X + (if (31 >< 0) X + L <+ L then 1w else 0w) : word32
Proof
  rpt gen_tac >> IF_CASES_TAC >> pop_assum mp_tac >> BBLAST_TAC
QED

Theorem lo3w[local]:
  !(k : word32) (A : word32) (B : word32). (31 >< 0) (w2w k + w2w A + w2w B : word64) = k + A + B : word32
Proof
  BBLAST_TAC
QED

(* T = Ah + the first carry does not overflow, as Ah is at most 2^32 - 2. *)
Theorem hi3w[local]:
  !(p : bool) (q : bool) (A : word32) (B : word32). A <> 0xFFFFFFFFw ==>
    (63 >< 32) (w2w ((if p then 1w else 0w) + (if q then 1w else 0w) : word32) + w2w A + w2w B : word64) =
    (if (if p then (if q then 1w else 0w) + A + B + 1w <=+ B else (if q then 1w else 0w) + A + B <+ B) then 1w else 0w) : word32
Proof
  rpt gen_tac >> Cases_on `p` >> Cases_on `q` >> simp_tac std_ss [] >> rpt (IF_CASES_TAC >> pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem mulhu_hi[local]:
  !(p : bool) (q : bool) (A : word32) (B : word32) (L : word32).
    A <> 0xFFFFFFFFw ==>
    (63 >< 32) (w2w ((if p then 1w else 0w) + (if q then 1w else 0w) : word32) + w2w A + w2w B + w2w L : word64) =
    (if (if p then 1w else 0w) + (if q then 1w else 0w) + L + A + B <+ L then 1w else 0w) +
    (if (if p then (if q then 1w else 0w) + A + B + 1w <=+ B else (if q then 1w else 0w) + A + B <+ B) then 1w else 0w) : word32
Proof
  rpt strip_tac >> once_rewrite_tac [carry_in] >> rewrite_tac [lo3w] >> asm_simp_tac std_ss [hi3w] >>
  simp_tac std_ss [AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]
QED

(* ---- Mulhu: the code ---- *)

(* trun and truns over code with umull_ops blocks in it: each block in one step, by umull_run and umull_truns. *)
fun TRUN2 c tm =
  (REWR_CONV (CONJUNCT1 trun_def) ORELSEC
   (REWR_CONV (CONJUNCT2 trun_def) THENC RAND_CONV c THENC TRUN2 c) ORELSEC
   (REWR_CONV trun_append THENC RAND_CONV (REWR_CONV umull_run THENC c) THENC TRUN2 c)) tm;
fun TRUNS2 c tm =
  (REWR_CONV (CONJUNCT1 truns_def) ORELSEC
   (REWR_CONV (CONJUNCT2 truns_def) THENC RAND_CONV (RAND_CONV (RAND_CONV c THENC TRUNS2 c))) ORELSEC
   (REWR_CONV truns_append THENC LAND_CONV (REWR_CONV umull_truns THENC c) THENC
    RAND_CONV (RAND_CONV (REWR_CONV umull_run THENC c) THENC TRUNS2 c))) tm;
fun RUN2 c tm =
  case strip_comb tm of
    (f, [_, _]) => if same_const f ``trun`` then TRUN2 c tm
                   else if same_const f ``truns`` then TRUNS2 c tm else NO_CONV tm
  | _ => NO_CONV tm;
fun run2_tac (asl, w) =
  CONV_TAC (ONCE_DEPTH_CONV (RUN2 (SIMP_CONV run_ss (wordsTheory.n2w_11 :: run_rws @ map ASSUME asl)))) (asl, w);

fun prods64 w = HOLset.listItems (HOLset.addList (empty_tmset,
                  find_terms (fn t => wordsSyntax.is_word_mul t andalso type_of t = ``:word64``) w));
fun hi_bounds (asl, w) =
  MAP_EVERY (fn m => let val (a, b) = wordsSyntax.dest_word_mul m in assume_tac (ISPECL [rand a, rand b] hi_bound0) end)
    (prods64 w) (asl, w);
fun gen64 (asl, w) = MAP_EVERY (fn m => SPEC_TAC (m, genvar ``:word64``)) (prods64 w) (asl, w);

(* The value: the specification as the four products (mulhu_eq), each product a variable split into its halves, and the code's
   carries against the sums (mid_carries, mulhu_lo, mulhu_hi). *)
val mulhu_vtac =
  rewrite_tac [mulhu_eq] >> simp_tac std_ss [LET_THM] >> simp awc_rws >>
  hi_bounds >> rpt (qpat_x_assum `_ <> _` mp_tac) >> gen64 >> rpt gen_tac >>
  (fn (asl, w) => MAP_EVERY (fn v => qspec_then [ANTIQUOTE v] strip_assume_tac p_split) (free_vars w) (asl, w)) >>
  rpt BasicProvers.VAR_EQ_TAC >> simp_tac std_ss [halves_rws] >> rpt strip_tac >>
  rewrite_tac [mid_carries, peel_hl, mulhu_lo] >> DEP_REWRITE_TAC [mulhu_hi] >> asm_rewrite_tac [];

Theorem mulhu_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (mulhu_ops b c ++ st2 a) ==>
  op_post s a (alu_eval Mulhu (s.regs b) (s.regs c)) ts (mulhu_ops b c ++ st2 a)
Proof
  rpt strip_tac >> full_simp_tac std_ss [op_pre_def] >>
  MAP_EVERY (fn t =>
    `mword ts.mem (ts.r 7w + n2w (8 * ^t)) = (31 >< 0) (s.regs ^t) /\
     mword ts.mem (ts.r 7w + n2w (8 * ^t + 4)) = (63 >< 32) (s.regs ^t) /\
     aligned 2 (ts.r 7w + n2w (8 * ^t)) /\ aligned 2 (ts.r 7w + n2w (8 * ^t + 4))`
      by (rpt conj_tac >> TRY (full_simp_tac std_ss [thumb_regs_def] >> NO_TAC) >> metis_tac [reg_aligned]))
    [``a : num``, ``b : num``, ``c : num``] >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o
    SIMP_RULE std_ss [code_at_def, listTheory.APPEND, st2_def, umull_ops_def, mulhu_ops_def, addr_norm, wordsTheory.word_add_n2w]) >>
  rewrite_tac [op_post_def, mulhu_ops_def, st2_def, GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >> run2_tac >>
  full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >> rpt conj_tac >>
  TRY (rpt strip_tac >> drule_at (Pos last) st2_frame >> asm_simp_tac std_ss [] >> NO_TAC) >>
  irule final_regs >> conj_tac >- asm_simp_tac std_ss [] >> qexists_tac `ts` >>
  asm_simp_tac run_ss [wordsTheory.n2w_11, combinTheory.APPLY_UPDATE_THM] >> irule write2_cong >> mulhu_vtac
QED

(* ---- Blocks, for the operations that use these products (thumbCmul) ---- *)

(* mulhu_ops by itself: the high word of x * y in r0:r1, and nothing written. *)
Theorem mulhu_block:
  b < 16 /\ c < 16 /\ thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ code_at ts.mem ts.pc (mulhu_ops b c) ==>
  ((trun (mulhu_ops b c) ts).r 0w = (31 >< 0) (alu_eval Mulhu (s.regs b) (s.regs c)) /\
   (trun (mulhu_ops b c) ts).r 1w = (63 >< 32) (alu_eval Mulhu (s.regs b) (s.regs c))) /\
  truns (mulhu_ops b c) ts /\ (trun (mulhu_ops b c) ts).r 6w = ts.r 6w /\ (trun (mulhu_ops b c) ts).r 7w = ts.r 7w /\
  (trun (mulhu_ops b c) ts).mem = ts.mem /\ (trun (mulhu_ops b c) ts).pc = ts.pc + 224w
Proof
  strip_tac >>
  MAP_EVERY (fn t =>
    `mword ts.mem (ts.r 7w + n2w (8 * ^t)) = (31 >< 0) (s.regs ^t) /\
     mword ts.mem (ts.r 7w + n2w (8 * ^t + 4)) = (63 >< 32) (s.regs ^t) /\
     aligned 2 (ts.r 7w + n2w (8 * ^t)) /\ aligned 2 (ts.r 7w + n2w (8 * ^t + 4))`
      by (rpt conj_tac >> TRY (full_simp_tac std_ss [thumb_regs_def] >> NO_TAC) >> metis_tac [reg_aligned]))
    [``b : num``, ``c : num``] >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o
    SIMP_RULE std_ss [code_at_def, listTheory.APPEND, umull_ops_def, mulhu_ops_def, addr_norm, wordsTheory.word_add_n2w]) >>
  rewrite_tac [mulhu_ops_def, GSYM listTheory.APPEND_ASSOC, listTheory.APPEND] >> run2_tac >>
  full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >> mulhu_vtac
QED

(* ld2 b 0w 1w ++ ld2 c 2w 3w ++ mul_ops by itself: x * y in r0:r1, r12 and memory as they were. *)
Theorem mul_block:
  b < 16 /\ c < 16 /\ thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ code_at ts.mem ts.pc (mulc_ops b c) ==>
  ((trun (mulc_ops b c) ts).r 0w = (31 >< 0) (s.regs b * s.regs c) /\
   (trun (mulc_ops b c) ts).r 1w = (63 >< 32) (s.regs b * s.regs c)) /\
  truns (mulc_ops b c) ts /\ (trun (mulc_ops b c) ts).r 6w = ts.r 6w /\ (trun (mulc_ops b c) ts).r 7w = ts.r 7w /\
  (trun (mulc_ops b c) ts).r12 = ts.r12 /\
  (trun (mulc_ops b c) ts).mem = ts.mem /\ (trun (mulc_ops b c) ts).pc = ts.pc + 56w
Proof
  strip_tac >>
  MAP_EVERY (fn t =>
    `mword ts.mem (ts.r 7w + n2w (8 * ^t)) = (31 >< 0) (s.regs ^t) /\
     mword ts.mem (ts.r 7w + n2w (8 * ^t + 4)) = (63 >< 32) (s.regs ^t) /\
     aligned 2 (ts.r 7w + n2w (8 * ^t)) /\ aligned 2 (ts.r 7w + n2w (8 * ^t + 4))`
      by (rpt conj_tac >> TRY (full_simp_tac std_ss [thumb_regs_def] >> NO_TAC) >> metis_tac [reg_aligned]))
    [``b : num``, ``c : num``] >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o
    SIMP_RULE std_ss [code_at_def, listTheory.APPEND, mulc_ops_def, ld2_def, mul_ops_def, addr_norm, wordsTheory.word_add_n2w]) >>
  rewrite_tac [mulc_ops_def, ld2_def, mul_ops_def, listTheory.APPEND] >> run_tac >>
  full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
  rewrite_tac [mul_split] >> simp awc_rws >> gen_muls >> rpt gen_tac >>
  rewrite_tac [sum_lo, sum_hi] >> rpt (IF_CASES_TAC >> pop_assum mp_tac) >> simp_tac (srw_ss () ++ WORD_ss) []
QED
