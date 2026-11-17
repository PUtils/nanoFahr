(* IEEE 754 binary64 and binary32 as the machine's float functions, from HOL4's machine_ieee, which is defined from binary_ieee with no
   axioms. Restates theories/FloatSpec.v, which rests on CompCert's floats and their axioms.

   Hardware disagrees about NaN payloads, and binary_ieee leaves the NaN an operation gives unspecified, so any NaN result is replaced by one
   canonical NaN. That is what makes every float instruction's result fully determined. The test is on the bits, as nf_vm.c does it, and
   is proved here to be exactly IEEE's NaN. *)
Theory floatSpec
Ancestors
  machine machine_ieee binary_ieee words
Libs
  wordsLib blastLib

Definition canon64_def:
  canon64 (r:word64) = if 0x7FF0000000000000w <+ (r && 0x7FFFFFFFFFFFFFFFw) then 0x7FF8000000000000w else r
End

Definition canon32_def:
  canon32 (r:word32) = if 0x7F800000w <+ (r && 0x7FFFFFFFw) then 0x7FC00000w else r
End

(* machine_ieee converts between f64 and f32 through the reals, where a zero has no sign: -0 comes out +0, and so does a negative value
   too small for an f32. IEEE 754 keeps the sign, as Rocq's FloatSpec.v and nf_vm.c do; these put it back. Only a zero result can have
   lost it, and every zero result of a negative operand is -0. *)
Definition to_single_def:
  to_single (x:word64) : word32 =
    let r = fp64_to_fp32 roundTiesToEven x in if r = 0w /\ word_msb x then 0x80000000w else r
End

Definition of_single_def:
  of_single (x:word32) : word64 =
    let r = fp32_to_fp64 x in if r = 0w /\ word_msb x then 0x8000000000000000w else r
End

(* The machine's float functions. An f32 is the low 32 bits of a register, with the top 32 zero on output and ignored on input. *)
Definition ieee_ops_def:
  ieee_ops =
    <| f_add := (\x y. canon64 (fp64_add roundTiesToEven x y)) ;
       f_sub := (\x y. canon64 (fp64_sub roundTiesToEven x y)) ;
       f_mul := (\x y. canon64 (fp64_mul roundTiesToEven x y)) ;
       f_div := (\x y. canon64 (fp64_div roundTiesToEven x y)) ;
       f_sqrt := (\x. canon64 (fp64_sqrt roundTiesToEven x)) ;
       f_of_long := (\x. canon64 (int_to_fp64 roundTiesToEven (w2i x))) ;
       f_to_single := (\x. w2w (canon32 (to_single x))) ;
       f_of_single := (\x. canon64 (of_single (w2w x))) |>
End

(* ---- The bit test is IEEE's NaN ---- *)

Theorem nan64_bits:
  fp64_isNan w <=> 0x7FF0000000000000w <+ (w && 0x7FFFFFFFFFFFFFFFw)
Proof
  simp[fp64_isNan_def, float_is_nan_def, fp64_to_float_def, float_value_def] >> rw[] >>
  rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem nan32_bits:
  fp32_isNan w <=> 0x7F800000w <+ (w && 0x7FFFFFFFw)
Proof
  simp[fp32_isNan_def, float_is_nan_def, fp32_to_float_def, float_value_def] >> rw[] >>
  rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

(* The comparison and ftoi of machineScript.sml detect NaN from the bits as a number; it is the same test. *)
Theorem low63_mask[local]:
  w2n (x && 0x7FFFFFFFFFFFFFFFw : word64) = w2n x MOD 2 ** 63
Proof
  `0x7FFFFFFFFFFFFFFFw : word64 = n2w (2 ** 63 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  Cases_on `x` >> simp[wordsTheory.WORD_AND_EXP_SUB1] >> fs[wordsTheory.dimword_64] >>
  `n MOD 9223372036854775808 < 18446744073709551616` by
     (irule arithmeticTheory.LESS_TRANS >> qexists_tac `9223372036854775808` >> simp[]) >> simp[]
QED

Theorem f_is_nan_ieee:
  f_is_nan x <=> fp64_isNan x
Proof
  simp[f_is_nan_def, f_low63_def, nan64_bits, wordsTheory.WORD_LO, low63_mask]
QED

(* ---- Every NaN a float instruction gives is the canonical one ---- *)

Theorem canon64_nan:
  fp64_isNan (canon64 r) ==> canon64 r = 0x7FF8000000000000w
Proof
  rw[canon64_def, nan64_bits] >> gvs[]
QED

Theorem canon64_number:
  ~fp64_isNan r ==> canon64 r = r
Proof
  rw[canon64_def, nan64_bits]
QED

Theorem canon32_nan:
  fp32_isNan (canon32 r) ==> canon32 r = 0x7FC00000w
Proof
  rw[canon32_def, nan32_bits] >> gvs[]
QED

Theorem canon64_canonical:
  fp64_isNan 0x7FF8000000000000w
Proof
  simp[nan64_bits]
QED

(* No float instruction leaves a NaN other than the canonical one. *)
Theorem ieee_ops_canonical:
  (fp64_isNan (ieee_ops.f_add x y) ==> ieee_ops.f_add x y = 0x7FF8000000000000w) /\
  (fp64_isNan (ieee_ops.f_sub x y) ==> ieee_ops.f_sub x y = 0x7FF8000000000000w) /\
  (fp64_isNan (ieee_ops.f_mul x y) ==> ieee_ops.f_mul x y = 0x7FF8000000000000w) /\
  (fp64_isNan (ieee_ops.f_div x y) ==> ieee_ops.f_div x y = 0x7FF8000000000000w) /\
  (fp64_isNan (ieee_ops.f_sqrt x) ==> ieee_ops.f_sqrt x = 0x7FF8000000000000w) /\
  (fp64_isNan (ieee_ops.f_of_long x) ==> ieee_ops.f_of_long x = 0x7FF8000000000000w) /\
  (fp64_isNan (ieee_ops.f_of_single x) ==> ieee_ops.f_of_single x = 0x7FF8000000000000w) /\
  (fp32_isNan (w2w (ieee_ops.f_to_single x)) ==> ieee_ops.f_to_single x = 0x7FC00000w) /\
  (ieee_ops.f_to_single x) >>> 32 = 0w
Proof
  simp[ieee_ops_def] >> rpt conj_tac >> TRY (simp[canon64_nan] >> NO_TAC) >>
  TRY (rw[w2w_w2w] >> `w2w (w2w (canon32 r) : word64) : word32 = canon32 r` by BBLAST_TAC >> NO_TAC) >>
  rw[] >> qmatch_goalsub_abbrev_tac `canon32 r` >>
  TRY (`(w2w (canon32 r) : word64) >>> 32 = 0w` by BBLAST_TAC >> simp[] >> NO_TAC) >>
  `w2w (w2w (canon32 r) : word64) : word32 = canon32 r` by BBLAST_TAC >> gvs[] >>
  drule canon32_nan >> simp[]
QED
