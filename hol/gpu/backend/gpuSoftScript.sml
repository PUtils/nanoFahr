(* FahrGPU's float operations as IR code on 32-bit integers, and the proof that each computes what FahrGPU defines (docs/design/
   graphics.md, "What exactness costs on a GPU").

   GPUs may flush subnormals, fuse a multiplication with an addition, divide and take roots inexactly, and give any NaN. This code uses
   no float instruction, so none of that reaches a result, on any target. A block reads its operands from variables t + 1 and t + 2,
   leaves its result in variable t, and changes only variables t to t + 10. *)
Theory gpuSoft
Ancestors
  gpuMachine gpuLir machine_ieee gpuRound gpuFloat gpuFix gpuHw words arithmetic bit logroot combin
Libs
  wordsLib blastLib

(* ---- Code with no access and no loop, run at once ---- *)

Definition lblk_def:
  lblk env LSkip th = SOME th /\
  lblk env (LSet r e) th = (case leval env th e of NONE => NONE | SOME v => SOME (setvar r v th)) /\
  lblk env (LSeq a b) th = (case lblk env a th of NONE => NONE | SOME th1 => lblk env b th1) /\
  lblk env (LIf e a b) th =
    (case leval env th e of NONE => NONE | SOME v => if v <> 0w then lblk env a th else lblk env b th) /\
  lblk env _ th = NONE
End

(* It sets only variables from lo up to, not including, hi. *)
Definition within_def:
  (within lo hi LSkip <=> T) /\
  (within lo hi (LSet r e) <=> lo <= r /\ r < hi) /\
  (within lo hi (LSeq a b) <=> within lo hi a /\ within lo hi b) /\
  (within lo hi (LIf e a b) <=> within lo hi a /\ within lo hi b) /\
  (within lo hi _ <=> F)
End

Definition same_but_def:
  same_but lo hi th th' <=>
    (!v. v < lo \/ hi <= v ==> th'.vars v = th.vars v) /\ th'.ltid = th.ltid /\ th'.ub = th.ub /\ th'.lcont = th.lcont
End

Theorem within_same:
  !s th th'. within lo hi s /\ lblk env s th = SOME th' ==> same_but lo hi th th'
Proof
  Induct >> rw[within_def, lblk_def, AllCaseEqs()] >> fs[same_but_def]
  >- rw[setvar_def, APPLY_UPDATE_THM]
  >- (res_tac >> metis_tac[])
  >> metis_tac[]
QED

(* ---- The blocks ---- *)

Overload V[local] = ``LVar``
Overload C[local] = ``LConst``

Definition nst_def:
  nst w j m e =
    LIf (LBin LLtU (V m) (C (n2w (2 ** (w - j)))))
        (LSeq (LSet m (LBin LShl (V m) (C (n2w j)))) (LSet e (LBin LSub (V e) (C (n2w j))))) LSkip
End

(* m shifted left until its top bit is bit w - 1, and e reduced by the shift. *)
Definition norm_def:
  norm w m e = LSeq (nst w 16 m e) (LSeq (nst w 8 m e) (LSeq (nst w 4 m e) (LSeq (nst w 2 m e) (nst w 1 m e))))
End

(* A finite magnitude other than 0: its mantissa with bit 23 set, and its exponent plus 64. *)
Definition unpack_def:
  unpack m e =
    LIf (LBin LLtU (V m) (C 0x800000w))
        (LSeq (LSet e (C 65w)) (norm 24 m e))
        (LSeq (LSet e (LBin LAdd (LBin LShrU (V m) (C 23w)) (C 64w)))
              (LSet m (LBin LOr (LBin LAnd (V m) (C 0x7FFFFFw)) (C 0x800000w))))
End

(* A finite magnitude: its mantissa, and its exponent, which is 1 for a subnormal. *)
Definition unfin_def:
  unfin m e =
    LSeq (LSet e (LBin LShrU (V m) (C 23w)))
         (LIf (LBin LEq (V e) (C 0w)) (LSet e (C 1w)) (LSet m (LBin LOr (LBin LAnd (V m) (C 0x7FFFFFw)) (C 0x800000w))))
End

(* The sign t + 3 and the magnitude q * 2 ^ (e - 512), for q in t + 5 and e in t + 6, rounded to nearest even, into t; t + 4 if it
   rounds to zero. q is not 0. *)
Definition rnd_b_def:
  rnd_b t =
    LSeq (norm 32 (t + 5) (t + 6))
   (LSeq (LSet (t + 7) (LSel (LBin LLtU (V (t + 6)) (C 355w)) (LBin LSub (C 362w) (V (t + 6))) (C 7w)))
         (LIf (LBin LLtU (C 31w) (V (t + 7))) (LSet t (V (t + 4)))
   (LSeq (LSet (t + 8) (LBin LShrU (V (t + 5)) (V (t + 7))))
   (LSeq (LSet (t + 9) (LBin LNe (LBin LShl (V (t + 8)) (V (t + 7))) (V (t + 5))))
   (LSeq (LSet (t + 10) (LBin LShrU (V (t + 8)) (C 1w)))
   (LSeq (LSet (t + 8) (LBin LAdd (V (t + 10)) (LBin LAnd (V (t + 8)) (LBin LOr (V (t + 9)) (LBin LAnd (V (t + 10)) (C 1w))))))
   (LSeq (LSet (t + 8) (LBin LAdd (LBin LShl (LBin LSub (LBin LAdd (V (t + 6)) (V (t + 7))) (C 362w)) (C 23w)) (V (t + 8))))
         (LSet t (LSel (LBin LEq (V (t + 8)) (C 0w)) (V (t + 4))
                       (LBin LOr (V (t + 3))
                             (LSel (LBin LLtU (C 0x7F800000w) (V (t + 8))) (C 0x7F800000w) (V (t + 8)))))))))))))
End

(* The sign of a product or quotient into t + 3 and t + 4, the operands' magnitudes into t + 1 and t + 2. *)
Definition mags_def:
  mags t s =
    LSeq (LSet (t + 3) (LBin LAnd (LBin LXor (V (t + 1)) (V (t + 2))) (C 0x80000000w)))
   (LSeq (LSet (t + 4) (V (t + 3)))
   (LSeq (LSet (t + 1) (LBin LAnd (V (t + 1)) (C 0x7FFFFFFFw)))
   (LSeq (LSet (t + 2) (LBin LAnd (V (t + 2)) (C 0x7FFFFFFFw))) s)))
End

Definition infq_def:
  infq a = LBin LLtU (C 0x7F800000w) (V a)
End

Definition eqc_def:
  eqc a w = LBin LEq (V a) (C w)
End

Definition lo16_def:
  lo16 a = LBin LAnd (V a) (C 0xFFFFw)
End

Definition hi16_def:
  hi16 a = LBin LShrU (V a) (C 16w)
End

Definition mulm_def:
  mulm t =
    LSeq (unpack (t + 1) (t + 6))
   (LSeq (unpack (t + 2) (t + 7))
   (LSeq (LSet (t + 8) (LBin LMul (lo16 (t + 1)) (lo16 (t + 2))))
   (LSeq (LSet (t + 5) (LBin LAdd (LBin LShl (LBin LMul (hi16 (t + 1)) (hi16 (t + 2))) (C 16w))
                                  (LBin LAdd (LBin LAdd (LBin LMul (hi16 (t + 1)) (lo16 (t + 2)))
                                                        (LBin LMul (lo16 (t + 1)) (hi16 (t + 2)))) (hi16 (t + 8)))))
   (LSeq (LSet (t + 5) (LBin LOr (V (t + 5)) (LBin LNe (lo16 (t + 8)) (C 0w))))
         (LSet (t + 6) (LBin LAdd (LBin LAdd (V (t + 6)) (V (t + 7))) (C 100w)))))))
End

Definition fmul_b_def:
  fmul_b t =
    mags t
   (LIf (LBin LOr (infq (t + 1)) (infq (t + 2))) (LSet t (C 0x7FC00000w))
   (LIf (LBin LOr (eqc (t + 1) 0x7F800000w) (eqc (t + 2) 0x7F800000w))
        (LSet t (LSel (LBin LOr (eqc (t + 1) 0w) (eqc (t + 2) 0w)) (C 0x7FC00000w) (LBin LOr (V (t + 3)) (C 0x7F800000w))))
   (LIf (LBin LOr (eqc (t + 1) 0w) (eqc (t + 2) 0w)) (LSet t (V (t + 3)))
        (LSeq (mulm t) (rnd_b t)))))
End

(* j more bits of the quotient t + 5, with its remainder t + 1, by t + 2. *)
Definition digit_def:
  digit t j =
    LSeq (LSet (t + 8) (LBin LShl (V (t + 1)) (C (n2w j))))
   (LSeq (LSet (t + 9) (LBin LDivU (V (t + 8)) (V (t + 2))))
   (LSeq (LSet (t + 1) (LBin LSub (V (t + 8)) (LBin LMul (V (t + 9)) (V (t + 2)))))
         (LSet (t + 5) (LBin LAdd (LBin LShl (V (t + 5)) (C (n2w j))) (V (t + 9))))))
End

Definition divm_def:
  divm t =
    LSeq (unpack (t + 1) (t + 6))
   (LSeq (unpack (t + 2) (t + 7))
   (LSeq (LSet (t + 5) (C 0w))
   (LSeq (digit t 0) (LSeq (digit t 8) (LSeq (digit t 8) (LSeq (digit t 8) (LSeq (digit t 6)
   (LSeq (LSet (t + 5) (LBin LOr (V (t + 5)) (LBin LNe (V (t + 1)) (C 0w))))
         (LSet (t + 6) (LBin LSub (LBin LAdd (V (t + 6)) (C 482w)) (V (t + 7))))))))))))
End

Definition fdiv_b_def:
  fdiv_b t =
    mags t
   (LIf (LBin LOr (infq (t + 1)) (infq (t + 2))) (LSet t (C 0x7FC00000w))
   (LIf (eqc (t + 1) 0x7F800000w)
        (LSet t (LSel (eqc (t + 2) 0x7F800000w) (C 0x7FC00000w) (LBin LOr (V (t + 3)) (C 0x7F800000w))))
   (LIf (eqc (t + 2) 0x7F800000w) (LSet t (V (t + 3)))
   (LIf (eqc (t + 2) 0w) (LSet t (LSel (eqc (t + 1) 0w) (C 0x7FC00000w) (LBin LOr (V (t + 3)) (C 0x7F800000w))))
   (LIf (eqc (t + 1) 0w) (LSet t (V (t + 3)))
        (LSeq (divm t) (rnd_b t)))))))
End

(* One more bit of the root t + 5, with its remainder t + 2, of the bits of t + 1 from the top, two at a time. *)
Definition root_def:
  root t =
    LSeq (LSet (t + 2) (LBin LOr (LBin LShl (V (t + 2)) (C 2w)) (LBin LShrU (V (t + 1)) (C 30w))))
   (LSeq (LSet (t + 1) (LBin LShl (V (t + 1)) (C 2w)))
   (LSeq (LSet (t + 8) (LBin LOr (LBin LShl (V (t + 5)) (C 2w)) (C 1w)))
   (LSeq (LSet (t + 5) (LBin LShl (V (t + 5)) (C 1w)))
         (LIf (LBin LLeU (V (t + 8)) (V (t + 2)))
              (LSeq (LSet (t + 2) (LBin LSub (V (t + 2)) (V (t + 8)))) (LSet (t + 5) (LBin LOr (V (t + 5)) (C 1w)))) LSkip))))
End

Definition roots_def:
  roots 0 t s = s /\
  roots (SUC n) t s = LSeq (root t) (roots n t s)
End

Definition sqrtm_def:
  sqrtm t =
    LSeq (unpack (t + 1) (t + 6))
   (LSeq (LSet (t + 1) (LBin LShl (V (t + 1)) (LBin LAdd (C 6w) (LBin LAnd (V (t + 6)) (C 1w)))))
   (LSeq (LSet (t + 2) (C 0w))
   (LSeq (LSet (t + 5) (C 0w))
         (roots 28 t
   (LSeq (LSet (t + 5) (LBin LOr (V (t + 5)) (LBin LNe (V (t + 2)) (C 0w))))
   (LSeq (LSet (t + 6) (LBin LAdd (LBin LShrU (V (t + 6)) (C 1w)) (C 390w)))
   (LSeq (LSet (t + 3) (C 0w)) (LSet (t + 4) (C 0w)))))))))
End

Definition fsqrt_b_def:
  fsqrt_b t =
    LSeq (LSet (t + 2) (LBin LAnd (V (t + 1)) (C 0x7FFFFFFFw)))
   (LIf (infq (t + 2)) (LSet t (C 0x7FC00000w))
   (LIf (eqc (t + 2) 0w) (LSet t (V (t + 1)))
   (LIf (LBin LNe (LBin LAnd (V (t + 1)) (C 0x80000000w)) (C 0w)) (LSet t (C 0x7FC00000w))
   (LIf (eqc (t + 2) 0x7F800000w) (LSet t (V (t + 1)))
        (LSeq (sqrtm t) (rnd_b t))))))
End

Definition addm_def:
  addm t =
    LSeq (LSet t (LBin LAnd (LBin LAnd (V (t + 1)) (V (t + 2))) (C 0x80000000w)))
   (LSeq (LSet (t + 3) (LBin LAnd (LSel (LBin LLtU (V (t + 5)) (V (t + 6))) (V (t + 2)) (V (t + 1))) (C 0x80000000w)))
   (LSeq (LSet (t + 4) (LBin LAnd (LBin LXor (V (t + 1)) (V (t + 2))) (C 0x80000000w)))
   (LSeq (LSet (t + 1) (LSel (LBin LLtU (V (t + 5)) (V (t + 6))) (V (t + 6)) (V (t + 5))))
   (LSeq (LSet (t + 2) (LSel (LBin LLtU (V (t + 5)) (V (t + 6))) (V (t + 5)) (V (t + 6))))
   (LSeq (unfin (t + 1) (t + 6))
   (LSeq (unfin (t + 2) (t + 7))
   (LSeq (LSet (t + 1) (LBin LShl (V (t + 1)) (C 6w)))
   (LSeq (LSet (t + 2) (LBin LShl (V (t + 2)) (C 6w)))
   (LSeq (LSet (t + 7) (LBin LSub (V (t + 6)) (V (t + 7))))
   (LSeq (LSet (t + 8) (LSel (LBin LLtU (C 31w) (V (t + 7))) (C 0w) (LBin LShrU (V (t + 2)) (LBin LAnd (V (t + 7)) (C 31w)))))
   (LSeq (LSet (t + 9) (LBin LNe (LBin LShl (V (t + 8)) (LBin LAnd (V (t + 7)) (C 31w))) (V (t + 2))))
   (LSeq (LSet (t + 5) (LSel (eqc (t + 4) 0w) (LBin LAdd (V (t + 1)) (V (t + 8)))
                             (LBin LSub (LBin LSub (V (t + 1)) (V (t + 8))) (V (t + 9)))))
   (LSeq (LSet (t + 5) (LBin LOr (LBin LShl (V (t + 5)) (C 1w)) (V (t + 9))))
   (LSeq (LSet (t + 6) (LBin LAdd (V (t + 6)) (C 355w)))
         (LSet (t + 4) (C 0w))))))))))))))))
End

Definition fadd_b_def:
  fadd_b t =
    LSeq (LSet (t + 5) (LBin LAnd (V (t + 1)) (C 0x7FFFFFFFw)))
   (LSeq (LSet (t + 6) (LBin LAnd (V (t + 2)) (C 0x7FFFFFFFw)))
   (LIf (LBin LOr (infq (t + 5)) (infq (t + 6))) (LSet t (C 0x7FC00000w))
   (LIf (eqc (t + 5) 0x7F800000w)
        (LSet t (LSel (LBin LAnd (eqc (t + 6) 0x7F800000w) (LBin LNe (V (t + 1)) (V (t + 2)))) (C 0x7FC00000w) (V (t + 1))))
   (LIf (eqc (t + 6) 0x7F800000w) (LSet t (V (t + 2)))
        (LSeq (addm t) (LIf (eqc (t + 5) 0w) LSkip (rnd_b t)))))))
End

Definition fsub_b_def:
  fsub_b t = LSeq (LSet (t + 2) (LBin LXor (V (t + 2)) (C 0x80000000w))) (fadd_b t)
End

Definition ftoi_b_def:
  ftoi_b uns t =
    LSeq (LSet (t + 3) (LBin LAnd (V (t + 1)) (C 0x80000000w)))
   (LSeq (LSet (t + 5) (LBin LAnd (V (t + 1)) (C 0x7FFFFFFFw)))
   (LIf (infq (t + 5)) (LSet t (C 0w))
   (LSeq (unfin (t + 5) (t + 6))
   (LSeq (LSet (t + 4) (LBin LLtU (C 158w) (V (t + 6))))
   (LSeq (LIf (LBin LLtU (V (t + 6)) (C 150w))
              (LSet (t + 5) (LSel (LBin LLtU (V (t + 6)) (C 119w)) (C 0w)
                                  (LBin LShrU (V (t + 5)) (LBin LAnd (LBin LSub (C 150w) (V (t + 6))) (C 31w)))))
              (LSet (t + 5) (LBin LShl (V (t + 5)) (LBin LAnd (LBin LSub (V (t + 6)) (C 150w)) (C 31w)))))
         (if uns then
            LIf (LBin LNe (V (t + 3)) (C 0w)) (LSet t (C 0w)) (LSet t (LSel (V (t + 4)) (C 0xFFFFFFFFw) (V (t + 5))))
          else
            LSet t (LSel (LBin LOr (V (t + 4)) (LBin LLeU (C 0x80000000w) (V (t + 5))))
                         (LSel (V (t + 3)) (C 0x80000000w) (C 0x7FFFFFFFw))
                         (LSel (V (t + 3)) (LBin LSub (C 0w) (V (t + 5))) (V (t + 5))))))))))
End

Definition itof_b_def:
  itof_b uns t =
    LSeq (LSet (t + 3) (if uns then C 0w else LBin LAnd (V (t + 1)) (C 0x80000000w)))
         (LIf (eqc (t + 1) 0w) (LSet t (C 0w))
   (LSeq (LSet (t + 5) (if uns then V (t + 1) else LSel (V (t + 3)) (LBin LSub (C 0w) (V (t + 1))) (V (t + 1))))
   (LSeq (LSet (t + 4) (C 0w))
   (LSeq (LSet (t + 6) (C 512w)) (rnd_b t)))))
End

(* A word whose signed order is the floats', for a float x of magnitude a that is not a NaN. *)
Definition key_def:
  key x a = LSel (LBin LAnd (V x) (C 0x80000000w)) (LBin LSub (C 0w) (V a)) (V a)
End

Definition fcmp_b_def:
  fcmp_b op t =
    LSeq (LSet (t + 3) (LBin LAnd (V (t + 1)) (C 0x7FFFFFFFw)))
   (LSeq (LSet (t + 4) (LBin LAnd (V (t + 2)) (C 0x7FFFFFFFw)))
   (LSeq (LSet (t + 5) (key (t + 1) (t + 3)))
   (LSeq (LSet (t + 6) (key (t + 2) (t + 4)))
         (LSet t (LSel (LBin LOr (infq (t + 3)) (infq (t + 4))) (C 0w) (LBin op (V (t + 5)) (V (t + 6))))))))
End

Definition fsgn_b_def:
  fsgn_b op w t =
    LSeq (LSet (t + 2) (LBin op (V (t + 1)) (C w)))
         (LSet t (LSel (LBin LLtU (C 0x7F800000w) (LBin LAnd (V (t + 2)) (C 0x7FFFFFFFw))) (C 0x7FC00000w) (V (t + 2))))
End

(* ---- The target's own instructions, where the operands keep them exact ----

   For a target whose float instructions are read as gpuHw's rte (gpuLir's LFAdd, LFSub, LFMul), the block tests what gpuHw's hadd_ok,
   hsub_ok and hmul_ok ask of the operands and uses the instruction when they hold, the integer code otherwise. *)

(* The exponent field of variable a is in [lo, lo + n). *)
Definition erng_def:
  erng a lo n = LBin LLtU (LBin LSub (LBin LAnd (LBin LShrU (V a) (C 23w)) (C 255w)) (C lo)) (C n)
End

Definition hadd_b_def:
  hadd_b t =
    LIf (LBin LAnd (LBin LAnd (erng (t + 1) 25w 228w) (erng (t + 2) 25w 228w))
                   (LBin LNe (LBin LXor (V (t + 1)) (V (t + 2))) (C 0x80000000w)))
        (LSet t (LBin LFAdd (V (t + 1)) (V (t + 2)))) (fadd_b t)
End

Definition hsub_b_def:
  hsub_b t =
    LIf (LBin LAnd (LBin LAnd (erng (t + 1) 25w 228w) (erng (t + 2) 25w 228w)) (LBin LNe (V (t + 1)) (V (t + 2))))
        (LSet t (LBin LFSub (V (t + 1)) (V (t + 2)))) (fsub_b t)
End

Definition hmul_b_def:
  hmul_b t =
    LIf (LBin LAnd (erng (t + 1) 64w 126w) (erng (t + 2) 64w 126w)) (LSet t (LBin LFMul (V (t + 1)) (V (t + 2)))) (fmul_b t)
End

Definition soft_un_def:
  soft_un FNeg = SOME (fsgn_b LXor 0x80000000w) /\
  soft_un FAbs = SOME (fsgn_b LAnd 0x7FFFFFFFw) /\
  soft_un FSqrt = SOME fsqrt_b /\
  soft_un FToI = SOME (ftoi_b F) /\
  soft_un FToU = SOME (ftoi_b T) /\
  soft_un IToF = SOME (itof_b F) /\
  soft_un UToF = SOME (itof_b T) /\
  soft_un _ = NONE
End

(* hw: whether the target's own addition, subtraction and multiplication may be used. *)
Definition soft_bin_def:
  soft_bin hw FAdd = SOME (if hw then hadd_b else fadd_b) /\
  soft_bin hw FSub = SOME (if hw then hsub_b else fsub_b) /\
  soft_bin hw FMul = SOME (if hw then hmul_b else fmul_b) /\
  soft_bin hw FDiv = SOME fdiv_b /\
  soft_bin hw FEq = SOME (fcmp_b LEq) /\
  soft_bin hw FLt = SOME (fcmp_b LLtS) /\
  soft_bin hw FLe = SOME (fcmp_b LLeS) /\
  soft_bin hw _ = NONE
End

(* ---- Words as numbers below 2^32 ---- *)

(* Linear arithmetic from the assumptions that match. *)
fun lin_tac pats =
  EVERY (map (fn q => qpat_x_assum q mp_tac) pats) >> rpt (pop_assum kall_tac) >> CONV_TAC (DEPTH_CONV reduceLib.EXP_CONV) >> decide_tac;

val pow_conv = DEPTH_CONV (reduceLib.EXP_CONV ORELSEC reduceLib.SBC_CONV);
val num_tac = RULE_ASSUM_TAC (CONV_RULE pow_conv) >> CONV_TAC pow_conv >> decide_tac;

Theorem b2w_ne0:
  (b2w b <> 0w) = b
Proof
  rw[b2w_def]
QED

Theorem wn_lo:
  a < 4294967296 /\ b < 4294967296 ==>
  ((n2w a : word32) <+ n2w b <=> a < b) /\ ((n2w a : word32) <=+ n2w b <=> a <= b) /\ ((n2w a : word32) = n2w b <=> a = b)
Proof
  rw[WORD_LO, WORD_LS]
QED

Theorem wn_shl:
  (n2w a : word32) << k = n2w (a * 2 ** k)
Proof
  simp[WORD_MUL_LSL, word_mul_n2w]
QED

Theorem wn_shr:
  a < 4294967296 ==> (n2w a : word32) >>> k = n2w (a DIV 2 ** k)
Proof
  strip_tac >> `a DIV 2 ** k <= a` by (irule DIV_LESS_EQ >> rewrite_tac[ZERO_LT_EXP] >> decide_tac) >>
  `a DIV 2 ** k < 4294967296` by decide_tac >>
  rewrite_tac[GSYM w2n_11, w2n_lsr, w2n_n2w, EVAL ``dimword (:32)``] >> asm_simp_tac std_ss [LESS_MOD]
QED

Theorem wn_and:
  (n2w a && n2w (2 ** k - 1) : word32) = n2w (a MOD 2 ** k)
Proof
  rewrite_tac[WORD_AND_EXP_SUB1]
QED

Theorem wn_sub:
  b <= a ==> (n2w a - n2w b : word32) = n2w (a - b)
Proof
  rw[n2w_sub]
QED

Theorem wn_jam:
  a < 4294967296 ==> (n2w a || b2w s : word32) = n2w (jam a s)
Proof
  strip_tac >> Cases_on `s` >> simp[b2w_def, jam_F] >> rw[jam_def] >>
  `a = 2 * (a DIV 2) + a MOD 2` by (`a = a DIV 2 * 2 + a MOD 2` by metis_tac[DIVISION, DECIDE ``0 < 2n``] >> decide_tac) >>
  qabbrev_tac `h = a DIV 2` >> `a MOD 2 < 2` by simp[] >>
  `(n2w a : word32) = n2w h << 1 || n2w (a MOD 2)`
    by (`a MOD 2 = 0 \/ a MOD 2 = 1` by decide_tac >> fs[] >> qpat_x_assum `a = _` SUBST1_TAC >>
        rewrite_tac[GSYM word_add_n2w, GSYM word_mul_n2w] >> BBLAST_TAC) >>
  pop_assum SUBST1_TAC >> `a MOD 2 = 0 \/ a MOD 2 = 1` by decide_tac >> asm_rewrite_tac[] >>
  rewrite_tac[GSYM word_add_n2w, GSYM word_mul_n2w] >> BBLAST_TAC
QED

(* ---- Running code on words written as numbers ---- *)

Theorem wn_id:
  a < 4294967296 ==> w2n (n2w a : word32) = a
Proof
  simp[]
QED

Theorem wn_div:
  a < 4294967296 /\ b < 4294967296 ==> word_div (n2w a : word32) (n2w b) = n2w (a DIV b)
Proof
  simp[word_div_def]
QED

Theorem idx_lits:
  (t + a = t + b <=> a = b:num) /\ (t = t + a <=> a = 0n) /\ (t + a = t <=> a = 0n)
Proof
  simp[]
QED

Theorem setvar_vars:
  (setvar r v th).vars = (r =+ v) th.vars
Proof
  rw[setvar_def]
QED

Theorem and1:
  (n2w a && 1w : word32) = b2w (ODD a)
Proof
  mp_tac (Q.INST [`k` |-> `1`] wn_and) >> simp_tac std_ss [] >> disch_then SUBST1_TAC >>
  rw[b2w_def, ODD_EVEN, EVEN_MOD2] >> `a MOD 2 < 2` by simp[] >> `a MOD 2 = 1` by decide_tac >> simp[]
QED

Theorem b2w_or:
  (b2w a || b2w b) = b2w (a \/ b) /\ (b2w a && b2w b) = b2w (a /\ b)
Proof
  Cases_on `a` >> Cases_on `b` >> EVAL_TAC
QED

Theorem and_b2w:
  (n2w a && b2w c : word32) = b2w (ODD a /\ c)
Proof
  Cases_on `c` >> simp_tac std_ss [b2w_def, and1] >> simp[b2w_def]
QED

Theorem lost_bits:
  q < 4294967296 ==> (((n2w (q DIV 2 ** s) << s) <> (n2w q : word32)) = (q MOD 2 ** s <> 0))
Proof
  strip_tac >> `0 < 2n ** s` by simp[] >> `q = q DIV 2 ** s * 2 ** s + q MOD 2 ** s` by metis_tac[DIVISION] >>
  `q DIV 2 ** s * 2 ** s < 4294967296` by decide_tac >> rewrite_tac[wn_shl] >> asm_simp_tac std_ss [wn_lo] >> decide_tac
QED

Theorem b2w_num:
  b2w c = n2w (if c then 1 else 0)
Proof
  rw[b2w_def]
QED

(* The steps of a block, its variables numbered from t. Word arithmetic stays arithmetic on the numbers. *)
val ex_thms = [lblk_def, leval_def, lbin_def, setvar_vars, APPLY_UPDATE_THM, b2w_ne0, wn_id, wn_lo, wn_shl, wn_div, word_add_n2w,
               word_mul_n2w, idx_lits, optionTheory.option_case_def, optionTheory.SOME_11, pairTheory.pair_case_thm];
fun ex_tac ths = asm_simp_tac std_ss (ths @ ex_thms);
fun inst_tac l th = mp_tac (Q.INST l th);
val acc = first_assum ACCEPT_TAC;
val acc2 = first_assum (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def]);

(* th1 is th but for variables a and b. *)
Definition outside_def:
  outside a b th th1 <=> !v. v <> a /\ v <> b ==> th1.vars v = th.vars v
End

(* ---- The rounder ---- *)

Theorem nst_run:
  m <> e /\ th.vars m = n2w a /\ th.vars e = n2w b /\ a < 2 ** w /\ 0 < a /\ w <= 32 /\ 0 < j /\ j < w /\ j <= b /\ b < 4294967296 ==>
  ?k th1. lblk env (nst w j m e) th = SOME th1 /\ k <= j /\ th1.vars m = n2w (a * 2 ** k) /\ th1.vars e = n2w (b - k) /\
          a * 2 ** k < 2 ** w /\ (2 ** (w - 2 * j) <= a ==> 2 ** (w - j) <= a * 2 ** k) /\ outside m e th th1
Proof
  strip_tac >>
  `2n ** w <= 2 ** 32 /\ 2n ** (w - j) < 2 ** 32` by (simp_tac arith_ss [EXP_BASE_LE_MONO, EXP_BASE_LT_MONO] >> decide_tac) >>
  `a < 4294967296 /\ 2n ** (w - j) < 4294967296` by (conj_tac >> num_tac) >>
  `2n ** (w - j) * 2 ** j = 2 ** w` by (rewrite_tac[GSYM EXP_ADD] >> AP_TERM_TAC >> decide_tac) >>
  `j < 32 /\ j < 4294967296 /\ e <> m` by (fs[] >> decide_tac) >>
  Cases_on `a < 2 ** (w - j)`
  >- (qexists_tac `j` >> ex_tac [nst_def, wn_sub] >> rpt conj_tac
      >- (qpat_x_assum `_ * _ = 2 ** w` (SUBST1_TAC o SYM) >> asm_simp_tac arith_ss [LT_MULT_RCANCEL])
      >- (strip_tac >> irule LESS_EQ_TRANS >> qexists_tac `2 ** (w - 2 * j) * 2 ** j` >> asm_simp_tac arith_ss [LE_MULT_RCANCEL] >>
          rewrite_tac[GSYM EXP_ADD] >> simp_tac arith_ss [EXP_BASE_LE_MONO])
      >> rw[outside_def, setvar_vars, APPLY_UPDATE_THM])
  >> qexists_tac `0` >> ex_tac [nst_def, outside_def] >> decide_tac
QED

Theorem norm_run:
  m <> e /\ th.vars m = n2w a /\ th.vars e = n2w b /\ a < 2 ** w /\ 0 < a /\ 16 < w /\ w <= 32 /\ 31 <= b /\ b < 4294967296 ==>
  ?k th1. lblk env (norm w m e) th = SOME th1 /\ k <= 31 /\ th1.vars m = n2w (a * 2 ** k) /\ th1.vars e = n2w (b - k) /\
          2 ** (w - 1) <= a * 2 ** k /\ a * 2 ** k < 2 ** w /\ outside m e th th1
Proof
  strip_tac >> `w - 2 * 16 = 0` by decide_tac >>
  `!x k. 0 < x ==> 0 < x * 2n ** k` by simp[] >>
  inst_tac [`j` |-> `16`] nst_run >> impl_tac >- (rpt conj_tac >> TRY acc >> decide_tac) >> strip_tac >>
  `0 < a * 2 ** k` by metis_tac[] >> qabbrev_tac `a1 = a * 2 ** k` >>
  inst_tac [`j` |-> `8`, `th` |-> `th1`, `b` |-> `b - k`, `a` |-> `a1`] nst_run >>
  impl_tac >- (rpt conj_tac >> TRY acc >> decide_tac) >> strip_tac >>
  rename1 `lblk env (nst w 8 m e) th1 = SOME th2` >> rename1 `th2.vars e = n2w (b - k - k2)` >>
  `0 < a1 * 2 ** k2` by metis_tac[] >> qabbrev_tac `a2 = a1 * 2 ** k2` >>
  inst_tac [`j` |-> `4`, `th` |-> `th2`, `b` |-> `b - k - k2`, `a` |-> `a2`] nst_run >>
  impl_tac >- (rpt conj_tac >> TRY acc >> decide_tac) >> strip_tac >>
  rename1 `lblk env (nst w 4 m e) th2 = SOME th3` >> rename1 `th3.vars e = n2w (b - k - k2 - k3)` >>
  `0 < a2 * 2 ** k3` by metis_tac[] >> qabbrev_tac `a3 = a2 * 2 ** k3` >>
  inst_tac [`j` |-> `2`, `th` |-> `th3`, `b` |-> `b - k - k2 - k3`, `a` |-> `a3`] nst_run >>
  impl_tac >- (rpt conj_tac >> TRY acc >> decide_tac) >> strip_tac >>
  rename1 `lblk env (nst w 2 m e) th3 = SOME th4` >> rename1 `th4.vars e = n2w (b - k - k2 - k3 - k4)` >>
  `0 < a3 * 2 ** k4` by metis_tac[] >> qabbrev_tac `a4 = a3 * 2 ** k4` >>
  inst_tac [`j` |-> `1`, `th` |-> `th4`, `b` |-> `b - k - k2 - k3 - k4`, `a` |-> `a4`] nst_run >>
  impl_tac >- (rpt conj_tac >> TRY acc >> decide_tac) >> strip_tac >>
  rename1 `lblk env (nst w 1 m e) th4 = SOME th5` >> rename1 `th5.vars e = n2w (b - k - k2 - k3 - k4 - k5)` >>
  `a * 2 ** (k + k2 + k3 + k4 + k5) = a4 * 2 ** k5`
    by (qunabbrev_tac `a4` >> qunabbrev_tac `a3` >> qunabbrev_tac `a2` >> qunabbrev_tac `a1` >> simp_tac std_ss [EXP_ADD, MULT_ASSOC]) >>
  qexistsl_tac [`k + k2 + k3 + k4 + k5`, `th5`] >> asm_rewrite_tac[] >>
  conj_tac >- ex_tac [norm_def] >>
  conj_tac >- lin_tac [`k <= 16`, `k2 <= 8`, `k3 <= 4`, `k4 <= 2`, `k5 <= 1`] >>
  conj_tac >- rewrite_tac[SUB_PLUS] >>
  reverse conj_tac >- (fs[outside_def]) >>
  `w - 2 * 8 = w - 16 /\ w - 2 * 4 = w - 8 /\ w - 2 * 2 = w - 4 /\ w - 2 * 1 = w - 2` by lin_tac [`16 < w`] >>
  `2 ** (w - 2 * 16) <= a` by (qpat_x_assum `w - 2 * 16 = 0` SUBST1_TAC >> lin_tac [`0 < a`]) >>
  RES_TAC >> rpt (qpat_x_assum `w - _ = w - _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]))) >> metis_tac[]
QED

Theorem rnd_run:
  th.vars (t + 5) = n2w q /\ th.vars (t + 6) = n2w e /\ 0 < q /\ q < 4294967296 /\ 93 <= e /\ e <= 800 ==>
  ?th1. lblk env (rnd_b t) th = SOME th1 /\ th1.vars t = rnd_w (th.vars (t + 3)) (th.vars (t + 4)) q F e
Proof
  strip_tac >>
  inst_tac [`w` |-> `32`, `m` |-> `t + 5`, `e` |-> `t + 6`, `b` |-> `e`, `a` |-> `q`] norm_run >>
  impl_tac >- (simp[]) >> strip_tac >>
  `th1.vars (t + 3) = th.vars (t + 3) /\ th1.vars (t + 4) = th.vars (t + 4)` by fs[outside_def] >>
  qabbrev_tac `q1 = q * 2 ** k` >> qabbrev_tac `e1 = e - k` >> qabbrev_tac `s = if e1 < 355 then 362 - e1 else 7` >>
  `62 <= e1 /\ e1 <= 800` by (qunabbrev_tac `e1` >> decide_tac) >>
  `s <= 300 /\ 7 <= s` by (qunabbrev_tac `s` >> Cases_on `e1 < 355` >> asm_rewrite_tac[] >> decide_tac) >>
  `q1 < 4294967296 /\ 2147483648 <= q1` by (fs[]) >>
  `rnd_spec q F e = rnd_spec q1 F e1`
    by (`q1 < 2 ** 63` by lin_tac [`q1 < 4294967296`] >> `62 + k <= e` by lin_tac [`93 <= e`, `k <= 31`] >> qunabbrev_tac `q1` >> qunabbrev_tac `e1` >> irule (GSYM spec_shift) >>
        rpt conj_tac >> acc) >>
  qabbrev_tac `r2 = q1 DIV 2 ** s` >>
  qabbrev_tac `r1 = r2 DIV 2 + if ODD r2 /\ (q1 MOD 2 ** s <> 0 \/ ODD (r2 DIV 2)) then 1 else 0` >>
  `rnd_spec q1 F e1 = if 31 < s then 0 else MIN ((e1 + s - 362) * 2 ** 23 + r1) 2139095040`
    by (inst_tac [`q` |-> `q1`, `e` |-> `e1`] round32 >> impl_tac
        >- (CONV_TAC pow_conv >> rpt conj_tac >> TRY acc2) >> disch_then ACCEPT_TAC) >>
  qabbrev_tac `sg = th.vars (t + 3)` >> qabbrev_tac `zs = th.vars (t + 4)` >>
  `(if e1 < 355 then 362w - n2w e1 else 7w : word32) = n2w s`
    by (qunabbrev_tac `s` >> Cases_on `e1 < 355` >> asm_rewrite_tac[] >> irule wn_sub >> decide_tac) >>
  `s < 4294967296 /\ e1 < 4294967296` by decide_tac >>
  rewrite_tac[rnd_w_def] >> qpat_x_assum `rnd_spec q F e = _` SUBST1_TAC >> qpat_x_assum `rnd_spec q1 F e1 = _` SUBST1_TAC >>
  Cases_on `31 < s` >- ex_tac [rnd_b_def, LET_THM] >>
  `s < 32` by decide_tac >> `0 < 2n ** s` by simp[] >>
  `r2 <= q1` by (qunabbrev_tac `r2` >> irule DIV_LESS_EQ >> acc) >> `r2 < 4294967296` by decide_tac >>
  `r2 < 33554432`
    by (qunabbrev_tac `r2` >> asm_simp_tac std_ss [DIV_LT_X] >> `2n ** 7 <= 2 ** s` by asm_simp_tac arith_ss [EXP_BASE_LE_MONO] >>
        irule LESS_LESS_EQ_TRANS >> qexists_tac `33554432 * 2 ** 7` >> conj_tac >- lin_tac [`q1 < 4294967296`] >>
        rewrite_tac[LE_MULT_LCANCEL] >> disj2_tac >> acc) >>
  `r2 DIV 2 < 16777216` by (simp_tac std_ss [DIV_LT_X] >> acc) >>
  `r1 <= 16777216` by (qunabbrev_tac `r1` >> Cases_on `ODD r2 /\ (q1 MOD 2 ** s <> 0 \/ ODD (r2 DIV 2))` >> asm_rewrite_tac[] >> decide_tac) >>
  `362 <= e1 + s` by (qunabbrev_tac `s` >> Cases_on `e1 < 355` >> fs[]) >>
  qabbrev_tac `N = (e1 + s - 362) * 2 ** 23 + r1` >>
  `N < 4294967296` by (qunabbrev_tac `N` >> lin_tac [`r1 <= 16777216`, `s < 32`, `e1 <= 800`]) >>
  `n2w q1 >>> s = n2w r2 : word32` by (qunabbrev_tac `r2` >> irule wn_shr >> acc) >>
  `((n2w (r2 * 2 ** s) = n2w q1 : word32) = (q1 MOD 2 ** s = 0))`
    by (mp_tac (Q.INST [`q` |-> `q1`] lost_bits) >> impl_tac >- acc >> rewrite_tac[wn_shl] >> qunabbrev_tac `r2` >> metis_tac[]) >>
  `n2w r2 >>> 1 = n2w (r2 DIV 2) : word32` by (inst_tac [`a` |-> `r2`, `k` |-> `1`] wn_shr >> asm_simp_tac std_ss []) >>
  `n2w (e1 + s) - 362w = n2w (e1 + s - 362) : word32` by (irule wn_sub >> acc) >>
  `n2w ((e1 + s - 362) * 8388608) +
   (n2w (r2 DIV 2) + b2w (ODD r2 /\ (q1 MOD 2 ** s = 0 ==> ODD (r2 DIV 2)))) = n2w N : word32`
    by (rewrite_tac[b2w_num, word_add_n2w] >> AP_TERM_TAC >> qunabbrev_tac `N` >> qunabbrev_tac `r1` >>
        `(q1 MOD 2 ** s <> 0 \/ ODD (r2 DIV 2)) = (q1 MOD 2 ** s = 0 ==> ODD (r2 DIV 2))` by metis_tac[] >>
        pop_assum SUBST1_TAC >> simp_tac arith_ss []) >>
  qpat_x_assum `Abbrev (N = _)` kall_tac >> qpat_x_assum `Abbrev (r1 = _)` kall_tac >> qpat_x_assum `Abbrev (r2 = _)` kall_tac >>
  ex_tac [rnd_b_def, and1, b2w_or, and_b2w] >>
  rewrite_tac[LET_THM] >> BETA_TAC >> rewrite_tac[MIN_DEF] >>
  Cases_on `N = 0` >- (pop_assum SUBST_ALL_TAC >> simp_tac std_ss []) >>
  `N < 2139095040 \/ N = 2139095040 \/ 2139095040 < N` by lin_tac [] >> asm_simp_tac arith_ss []
QED

(* ---- Unpacking ---- *)

Theorem or_low2:
  d < 4 ==> (n2w (a * 4) || n2w d : word32) = n2w (a * 4 + d)
Proof
  strip_tac >> `d = 0 \/ d = 1 \/ d = 2 \/ d = 3` by decide_tac >> rw[] >>
  rewrite_tac[GSYM word_add_n2w, GSYM word_mul_n2w] >> BBLAST_TAC
QED

Theorem or_low1:
  (n2w (a * 2) || 1w : word32) = n2w (a * 2 + 1)
Proof
  rewrite_tac[GSYM word_add_n2w, GSYM word_mul_n2w] >> BBLAST_TAC
QED

Theorem set23:
  f < 8388608 ==> (n2w f || 0x800000w : word32) = n2w (8388608 + f)
Proof
  strip_tac >> `(n2w f : word32) <+ 0x800000w` by simp[WORD_LO] >> rewrite_tac[GSYM word_add_n2w] >>
  pop_assum mp_tac >> BBLAST_TAC
QED

Theorem fields_w:
  E < 256 /\ f < 8388608 ==>
  (n2w (E * 8388608 + f) >>> 23 = n2w E : word32) /\ (n2w (E * 8388608 + f) && 0x7FFFFFw = n2w f : word32)
Proof
  strip_tac >> `E * 8388608 + f < 4294967296` by decide_tac >>
  `0x7FFFFFw = n2w (2 ** 23 - 1) : word32` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac[wn_and] >>
  pop_assum (fn th => rewrite_tac[MATCH_MP wn_shr th]) >>
  `(E * 8388608 + f) DIV 2 ** 23 = E` by (irule DIV_UNIQUE >> qexists_tac `f` >> simp[]) >>
  `(E * 8388608 + f) MOD 2 ** 23 = f` by (irule MOD_UNIQUE >> qexists_tac `E` >> simp[]) >> asm_rewrite_tac[]
QED

Theorem nsh_unique:
  0 < m /\ 2 ** 23 <= m * 2 ** k /\ m * 2 ** k < 2 ** 24 ==> k = nsh m
Proof
  strip_tac >> `1 <= 2n ** k` by simp[ONE_LE_EXP] >> `m * 1 <= m * 2 ** k` by simp[] >> `m < 2 ** 24` by decide_tac >>
  `2 ** 23 <= m * 2 ** nsh m /\ m * 2 ** nsh m < 2 ** 24` by metis_tac[nsh_ok] >> qabbrev_tac `j = nsh m` >>
  `!x. m * 2 ** SUC x = 2 * (m * 2 ** x)` by simp_tac arith_ss [EXP] >>
  CCONTR_TAC >> `SUC k <= j \/ SUC j <= k` by decide_tac
  >- (`m * 2 ** SUC k <= m * 2 ** j` by (rewrite_tac[LE_MULT_LCANCEL] >> asm_simp_tac arith_ss [EXP_BASE_LE_MONO]) >>
      pop_assum mp_tac >> asm_rewrite_tac[] >> num_tac)
  >> `m * 2 ** SUC j <= m * 2 ** k` by (rewrite_tac[LE_MULT_LCANCEL] >> asm_simp_tac arith_ss [EXP_BASE_LE_MONO]) >>
  pop_assum mp_tac >> asm_rewrite_tac[] >> num_tac
QED

(* A magnitude's fields, from its word. *)
Theorem mag_word:
  (x && 0x7FFFFFFFw : word32) = n2w (fexp x * 8388608 + ffrac x)
Proof
  rewrite_tac[GSYM (EVAL ``2n ** 23``), GSYM mag_bits, n2w_w2n]
QED

Theorem frac_lt:
  ffrac x < 8388608 /\ fexp x < 256
Proof
  mp_tac (Q.SPEC `x` (GEN_ALL fexp_lt)) >> simp[]
QED

Theorem unpack_run:
  m <> e /\ th.vars m = (x && 0x7FFFFFFFw) /\ fexp x < 255 /\ mant x <> 0 ==>
  ?th1. lblk env (unpack m e) th = SOME th1 /\ th1.vars m = n2w (mant x * 2 ** nsh (mant x)) /\
        th1.vars e = n2w (eexp x + 64 - nsh (mant x)) /\ outside m e th th1
Proof
  rewrite_tac[mag_word] >> strip_tac >> strip_assume_tac frac_lt >> `e <> m` by metis_tac[] >>
  `fexp x * 8388608 + ffrac x < 4294967296` by decide_tac >> Cases_on `fexp x = 0`
  >- (`mant x = ffrac x /\ eexp x = 1` by asm_simp_tac std_ss [mant_def, eexp_def] >>
      qpat_x_assum `mant x = _` SUBST_ALL_TAC >> qpat_x_assum `fexp x = 0` SUBST_ALL_TAC >>
      RULE_ASSUM_TAC (REWRITE_RULE [MULT, ADD]) >>
      inst_tac [`w` |-> `24`, `th` |-> `setvar e 65w th`, `b` |-> `65`, `a` |-> `ffrac x`] norm_run >>
      impl_tac >- (asm_simp_tac std_ss [setvar_vars, APPLY_UPDATE_THM] >> decide_tac) >> strip_tac >>
      `k = nsh (ffrac x)` by (irule nsh_unique >> fs[]) >> qexists_tac `th1` >> ex_tac [unpack_def] >>
      fs[outside_def, setvar_vars, APPLY_UPDATE_THM])
  >> `mant x = 8388608 + ffrac x /\ eexp x = fexp x` by asm_simp_tac std_ss [mant_def, eexp_def] >>
  `nsh (mant x) = 0` by (irule (GSYM nsh_unique) >> asm_simp_tac std_ss [] >> decide_tac) >>
  `~(fexp x * 8388608 + ffrac x < 8388608) /\ fexp x < 4294967296` by decide_tac >>
  ex_tac [unpack_def, fields_w, set23, outside_def]
QED

Theorem unfin_run:
  m <> e /\ th.vars m = (x && 0x7FFFFFFFw) ==>
  ?th1. lblk env (unfin m e) th = SOME th1 /\ th1.vars m = n2w (mant x) /\ th1.vars e = n2w (eexp x) /\ outside m e th th1
Proof
  rewrite_tac[mag_word] >> strip_tac >> strip_assume_tac frac_lt >> `e <> m /\ fexp x < 4294967296` by (metis_tac[] ORELSE decide_tac) >>
  Cases_on `fexp x = 0`
  >- (`mant x = ffrac x /\ eexp x = 1` by asm_simp_tac std_ss [mant_def, eexp_def] >>
      `n2w (fexp x * 8388608 + ffrac x) >>> 23 = n2w 0 : word32` by asm_simp_tac std_ss [fields_w] >>
      qpat_x_assum `fexp x = 0` SUBST_ALL_TAC >> RULE_ASSUM_TAC (REWRITE_RULE [MULT, ADD]) >>
      ex_tac [unfin_def, outside_def])
  >> `mant x = 8388608 + ffrac x /\ eexp x = fexp x` by asm_simp_tac std_ss [mant_def, eexp_def] >>
  ex_tac [unfin_def, fields_w, set23, outside_def]
QED

Theorem rnd_w_cong:
  rnd_spec q sk e = rnd_spec q' sk' e' ==> rnd_w a b q sk e = rnd_w a b q' sk' e'
Proof
  rw[rnd_w_def]
QED

Theorem jam_lt32:
  q < 4294967296 ==> jam q s < 4294967296
Proof
  strip_tac >> irule (cj 3 (SPEC_ALL jam_range)) >> simp[]
QED

(* ---- Multiplication ---- *)

Theorem mul_split[local]:
  (a:num) = a1 * 65536 + a0 /\ b = b1 * 65536 + b0 /\ a0 < 65536 /\ b0 < 65536 ==>
  (a * b) DIV 65536 = a1 * b1 * 65536 + (a1 * b0 + a0 * b1 + (a0 * b0) DIV 65536) /\ (a * b) MOD 65536 = (a0 * b0) MOD 65536 /\
  a0 * b0 < 4294967296
Proof
  strip_tac >>
  `a0 * b0 <= 65535 * 65535` by (irule LESS_MONO_MULT2 >> decide_tac) >>
  `a * b = (a1 * b1 * 65536 + (a1 * b0 + a0 * b1)) * 65536 + a0 * b0`
    by (qpat_x_assum `a = _ + _` SUBST1_TAC >> qpat_x_assum `b = _ + _` SUBST1_TAC >>
        simp_tac arith_ss [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB]) >>
  qabbrev_tac `H = a1 * b1 * 65536 + (a1 * b0 + a0 * b1)` >> qabbrev_tac `lo = a0 * b0` >>
  pop_assum kall_tac >> `0 < 65536n` by decide_tac >>
  asm_simp_tac std_ss [ADD_DIV_ADD_DIV, MOD_TIMES] >> qunabbrev_tac `H` >> decide_tac
QED

Theorem and16:
  (n2w c && 0xFFFFw : word32) = n2w (c MOD 65536)
Proof
  mp_tac (Q.INST [`a` |-> `c`, `k` |-> `16`] wn_and) >> simp[]
QED

Theorem lblk_assoc:
  lblk env (LSeq a (LSeq b c)) th = lblk env (LSeq (LSeq a b) c) th
Proof
  rw[lblk_def] >> Cases_on `lblk env a th` >> rw[]
QED

Theorem lblk_seq:
  lblk env a th = SOME th1 ==> lblk env (LSeq a c) th = lblk env c th1
Proof
  rw[lblk_def]
QED

(* What unpacking two finite operands that are not zeros leaves. *)
Theorem unpack2_run:
  th.vars (t + 1) = (x && 0x7FFFFFFFw) /\ th.vars (t + 2) = (y && 0x7FFFFFFFw) /\ fexp x < 255 /\ fexp y < 255 /\
  mant x <> 0 /\ mant y <> 0 ==>
  ?th1 a b ka kb.
    lblk env (LSeq (unpack (t + 1) (t + 6)) (unpack (t + 2) (t + 7))) th = SOME th1 /\
    a = mant x * 2 ** nsh (mant x) /\ b = mant y * 2 ** nsh (mant y) /\ ka = eexp x + 64 - nsh (mant x) /\ kb = eexp y + 64 - nsh (mant y) /\
    th1.vars (t + 1) = n2w a /\ th1.vars (t + 2) = n2w b /\ th1.vars (t + 6) = n2w ka /\ th1.vars (t + 7) = n2w kb /\
    th1.vars (t + 3) = th.vars (t + 3) /\ th1.vars (t + 4) = th.vars (t + 4) /\
    8388608 <= a /\ a < 16777216 /\ 8388608 <= b /\ b < 16777216 /\ 42 <= ka /\ ka <= 318 /\ 42 <= kb /\ kb <= 318 /\
    nsh (mant x) <= 23 /\ nsh (mant y) <= 23 /\ 1 <= eexp x /\ 1 <= eexp y
Proof
  strip_tac >>
  inst_tac [`m` |-> `t + 1`, `e` |-> `t + 6`] unpack_run >> impl_tac >- (simp[]) >> strip_tac >>
  inst_tac [`x` |-> `y`, `th` |-> `th1`, `m` |-> `t + 2`, `e` |-> `t + 7`] unpack_run >> impl_tac >- (fs[outside_def]) >>
  disch_then (qx_choose_then `th2` strip_assume_tac) >> qexists_tac `th2` >>
  `2 ** 23 <= mant x * 2 ** nsh (mant x) /\ mant x * 2 ** nsh (mant x) < 2 ** 24 /\ nsh (mant x) <= 23`
    by (irule nsh_ok >> rewrite_tac[mant_lt] >> decide_tac) >>
  `2 ** 23 <= mant y * 2 ** nsh (mant y) /\ mant y * 2 ** nsh (mant y) < 2 ** 24 /\ nsh (mant y) <= 23`
    by (irule nsh_ok >> rewrite_tac[mant_lt] >> decide_tac) >>
  `1 <= eexp x /\ eexp x <= 254 /\ 1 <= eexp y /\ eexp y <= 254`
    by (rewrite_tac[eexp_def] >> rpt conj_tac >> rw[] >> decide_tac) >>
  simp_tac std_ss [lblk_def] >> asm_simp_tac std_ss [] >> RULE_ASSUM_TAC (CONV_RULE pow_conv) >> asm_rewrite_tac[] >>
  fs[outside_def]
QED

Theorem mulm_run:
  th.vars (t + 1) = (x && 0x7FFFFFFFw) /\ th.vars (t + 2) = (y && 0x7FFFFFFFw) /\ fexp x < 255 /\ fexp y < 255 /\
  mant x <> 0 /\ mant y <> 0 ==>
  ?th1 q e. lblk env (mulm t) th = SOME th1 /\ th1.vars (t + 5) = n2w q /\ th1.vars (t + 6) = n2w e /\
            th1.vars (t + 3) = th.vars (t + 3) /\ th1.vars (t + 4) = th.vars (t + 4) /\
            0 < q /\ q < 4294967296 /\ 93 <= e /\ e <= 800 /\
            rnd_spec q F e = rnd_spec (mant x * mant y) F (eexp x + eexp y + 212)
Proof
  strip_tac >> mp_tac unpack2_run >> impl_tac >- (rpt conj_tac >> acc) >> disch_then (qx_choosel_then [`th2`, `a`, `b`, `ka`, `kb`] strip_assume_tac) >>
  qabbrev_tac `a1 = a DIV 65536` >> qabbrev_tac `a0 = a MOD 65536` >> qabbrev_tac `b1 = b DIV 65536` >> qabbrev_tac `b0 = b MOD 65536` >>
  mp_tac mul_split >>
  impl_tac >- (qunabbrev_tac `a1` >> qunabbrev_tac `a0` >> qunabbrev_tac `b1` >> qunabbrev_tac `b0` >>
               metis_tac[DIVISION, DECIDE ``0 < 65536n``]) >> strip_tac >>
  `8388608 * 8388608 <= a * b` by (irule LESS_MONO_MULT2 >> conj_tac >> acc) >>
  `a * b <= 16777215 * 16777215` by (irule LESS_MONO_MULT2 >> decide_tac) >>
  qabbrev_tac `P = a * b` >> qabbrev_tac `hi = P DIV 65536` >> qabbrev_tac `low = P MOD 65536` >>
  `P = hi * 65536 + low /\ low < 65536` by metis_tac[DIVISION, DECIDE ``0 < 65536n``] >>
  `1073741824 <= hi /\ hi < 4294967296` by decide_tac >>
  `a < 4294967296 /\ b < 4294967296` by decide_tac >>
  `n2w a >>> 16 = n2w a1 : word32 /\ n2w b >>> 16 = n2w b1 : word32 /\ n2w (a0 * b0) >>> 16 = n2w ((a0 * b0) DIV 65536) : word32`
    by (qunabbrev_tac `a1` >> qunabbrev_tac `b1` >> asm_simp_tac std_ss [wn_shr]) >>
  `(n2w a && 0xFFFFw) = n2w a0 : word32 /\ (n2w b && 0xFFFFw) = n2w b0 : word32 /\ (n2w (a0 * b0) && 0xFFFFw) = n2w low : word32`
    by (rewrite_tac[and16] >> qunabbrev_tac `a0` >> qunabbrev_tac `b0` >> qpat_x_assum `low = _` (fn th => rewrite_tac[GSYM th])) >>
  `(n2w hi || b2w (low <> 0)) = n2w (jam hi (low <> 0)) : word32` by (irule wn_jam >> acc) >>
  `low < 4294967296` by decide_tac >>
  qexistsl_tac [`setvar (t + 6) (n2w (ka + kb + 100)) (setvar (t + 5) (n2w (jam hi (low <> 0)))
                   (setvar (t + 5) (n2w hi) (setvar (t + 8) (n2w (a0 * b0)) th2)))`, `jam hi (low <> 0)`, `ka + kb + 100`] >>
  rpt conj_tac
  >- (rpt (qpat_x_assum `_ = _ * 2 ** _` kall_tac) >> rpt (qpat_x_assum `_ = _ + 64 - _` kall_tac) >>
      qpat_x_assum `hi = _ + _` (assume_tac o GSYM) >> qpat_x_assum `low = _` kall_tac >>
      rewrite_tac[mulm_def] >> ONCE_REWRITE_TAC[lblk_assoc] >> qpat_x_assum `lblk _ _ th = _` (fn th => rewrite_tac[MATCH_MP lblk_seq th]) >>
      ex_tac [lo16_def, hi16_def])
  >- ex_tac []
  >- ex_tac []
  >- ex_tac []
  >- ex_tac []
  >- (assume_tac (Q.INST [`q` |-> `hi`, `s` |-> `low <> 0n`] (cj 1 jam_range)) >> irule LESS_LESS_EQ_TRANS >> qexists_tac `hi` >>
      conj_tac >- (qpat_x_assum `_ <= hi` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >> acc)
  >- (irule jam_lt32 >> acc)
  >- decide_tac
  >- decide_tac
  >> qabbrev_tac `kx = nsh (mant x)` >> qabbrev_tac `ky = nsh (mant y)` >>
  `P = (mant x * mant y) * 2 ** (kx + ky)` by (qunabbrev_tac `P` >> qpat_x_assum `a = _ * _` SUBST1_TAC >> qpat_x_assum `b = _ * _` SUBST1_TAC >>
        simp_tac arith_ss [EXP_ADD]) >>
  irule EQ_TRANS >> qexists_tac `rnd_spec P F (ka + kb + 84)` >> conj_tac
  >- (`ka + kb + 100 = ka + kb + 84 + 16` by decide_tac >> pop_assum SUBST1_TAC >>
      inst_tac [`sk` |-> `F`, `k` |-> `16`, `e` |-> `ka + kb + 84`] spec_fold >>
      impl_tac >- num_tac >> rewrite_tac[] >> CONV_TAC pow_conv >> qpat_x_assum `P = hi * _ + _` (fn th => rewrite_tac[GSYM th])) >>
  `ka + kb + 84 = eexp x + eexp y + 212 - (kx + ky)` by decide_tac >> pop_assum SUBST1_TAC >>
  qpat_assum `P = _ * 2 ** _` SUBST1_TAC >> irule spec_shift >> rpt conj_tac
  >- (rewrite_tac[ZERO_LESS_MULT] >> decide_tac)
  >- (qpat_x_assum `P = _ * 2 ** _` (SUBST1_TAC o SYM) >> lin_tac [`P <= _`])
  >> lin_tac [`kx <= 23`, `ky <= 23`, `1 <= eexp x`, `1 <= eexp y`]
QED

(* A block that leaves q and e, then the rounder. *)
Theorem fin_run:
  lblk env m th = SOME th1 /\ th1.vars (t + 5) = n2w q /\ th1.vars (t + 6) = n2w e /\ 0 < q /\ q < 4294967296 /\ 93 <= e /\ e <= 800 ==>
  ?th2. lblk env (LSeq m (rnd_b t)) th = SOME th2 /\ th2.vars t = rnd_w (th1.vars (t + 3)) (th1.vars (t + 4)) q F e
Proof
  strip_tac >> qpat_x_assum `lblk _ _ _ = _` (fn th => rewrite_tac[MATCH_MP lblk_seq th]) >>
  irule rnd_run >> rpt conj_tac >> acc
QED

Theorem mags_run:
  ?th0. (!s. lblk env (mags t s) th = lblk env s th0) /\ th0.vars (t + 1) = (th.vars (t + 1) && 0x7FFFFFFFw) /\
        th0.vars (t + 2) = (th.vars (t + 2) && 0x7FFFFFFFw) /\
        th0.vars (t + 3) = ((th.vars (t + 1) ?? th.vars (t + 2)) && 0x80000000w) /\
        th0.vars (t + 4) = ((th.vars (t + 1) ?? th.vars (t + 2)) && 0x80000000w)
Proof
  qexists_tac `setvar (t + 2) (th.vars (t + 2) && 0x7FFFFFFFw) (setvar (t + 1) (th.vars (t + 1) && 0x7FFFFFFFw)
    (setvar (t + 4) ((th.vars (t + 1) ?? th.vars (t + 2)) && 0x80000000w)
      (setvar (t + 3) ((th.vars (t + 1) ?? th.vars (t + 2)) && 0x80000000w) th)))` >>
  ex_tac [mags_def]
QED

(* The operands' classes, from their magnitudes. *)
Theorem finite_mag:
  ~(0x7F800000w <+ (x && 0x7FFFFFFFw : word32)) /\ (x && 0x7FFFFFFFw : word32) <> 0x7F800000w ==> fexp x < 255
Proof
  rewrite_tac[mag_cases] >> strip_assume_tac frac_lt >> rpt strip_tac >> `fexp x <> 255` by metis_tac[] >> decide_tac
QED

Theorem zero_mag:
  (x && 0x7FFFFFFFw : word32) <> 0w ==> mant x <> 0
Proof
  rewrite_tac[mag_cases, mant_zero]
QED

Theorem fmul_run:
  th.vars (t + 1) = x /\ th.vars (t + 2) = y ==>
  ?th1. lblk env (fmul_b t) th = SOME th1 /\ th1.vars t = fmul_w x y
Proof
  strip_tac >> strip_assume_tac mags_run >> rewrite_tac[fmul_b_def] >> asm_rewrite_tac[] >> qpat_x_assum `!s. _` kall_tac >>
  rewrite_tac[fmul_w_def] >> simp_tac std_ss [LET_THM] >>
  qabbrev_tac `ax = x && 0x7FFFFFFFw` >> qabbrev_tac `ay = y && 0x7FFFFFFFw` >> qabbrev_tac `sg = (x ?? y) && 0x80000000w` >>
  `th0.vars (t + 1) = ax /\ th0.vars (t + 2) = ay /\ th0.vars (t + 3) = sg /\ th0.vars (t + 4) = sg` by metis_tac[] >>
  Cases_on `0x7F800000w <+ ax \/ 0x7F800000w <+ ay` >- ex_tac [infq_def, b2w_or] >>
  Cases_on `ax = 0x7F800000w \/ ay = 0x7F800000w` >- ex_tac [infq_def, eqc_def, b2w_or] >>
  Cases_on `ax = 0w \/ ay = 0w` >- ex_tac [infq_def, eqc_def, b2w_or] >>
  `fexp x < 255 /\ fexp y < 255 /\ mant x <> 0 /\ mant y <> 0` by metis_tac[finite_mag, zero_mag] >>
  mp_tac (Q.INST [`th` |-> `th0`] mulm_run) >> impl_tac >- (metis_tac[]) >> strip_tac >>
  mp_tac (Q.INST [`m` |-> `mulm t`, `th` |-> `th0`] fin_run) >> impl_tac >- (rpt conj_tac >> acc) >> strip_tac >>
  qexists_tac `th2` >> conj_tac
  >- ex_tac [infq_def, eqc_def, b2w_or]
  >> asm_rewrite_tac[] >> irule rnd_w_cong >> acc
QED

(* ---- Division ---- *)

Theorem div_ext[local]:
  0 < b ==> (a * p) DIV b = (a DIV b) * p + (a MOD b * p) DIV b /\ (a * p) MOD b = (a MOD b * p) MOD b
Proof
  strip_tac >> `a = a DIV b * b + a MOD b` by metis_tac[DIVISION] >> qabbrev_tac `q = a DIV b` >> qabbrev_tac `r = a MOD b` >>
  `a * p = (q * p) * b + r * p` by (qpat_x_assum `a = _` SUBST1_TAC >> simp_tac arith_ss [RIGHT_ADD_DISTRIB]) >>
  pop_assum SUBST1_TAC >> asm_simp_tac std_ss [ADD_DIV_ADD_DIV, MOD_TIMES]
QED

Theorem digit_run:
  th.vars (t + 1) = n2w r /\ th.vars (t + 2) = n2w b /\ th.vars (t + 5) = n2w q /\ r * 2 ** j < 4294967296 /\ 0 < b /\
  b < 4294967296 /\ j < 32 ==>
  ?th1. lblk env (digit t j) th = SOME th1 /\ th1.vars (t + 1) = n2w ((r * 2 ** j) MOD b) /\
        th1.vars (t + 5) = n2w (q * 2 ** j + (r * 2 ** j) DIV b) /\
        !v. v <> t + 1 /\ v <> t + 5 /\ v <> t + 8 /\ v <> t + 9 ==> th1.vars v = th.vars v
Proof
  strip_tac >> qabbrev_tac `n = r * 2 ** j` >> `n = n DIV b * b + n MOD b` by metis_tac[DIVISION] >>
  `n - n DIV b * b = n MOD b /\ n DIV b * b <= n` by (qabbrev_tac `z = n DIV b * b` >> decide_tac) >>
  `n DIV b <= n` by (irule DIV_LESS_EQ >> acc) >> `n DIV b < 4294967296 /\ j < 4294967296 /\ b <> 0` by decide_tac >>
  `n2w n - n2w (n DIV b * b) = n2w (n MOD b) : word32`
    by (qpat_x_assum `n DIV b * b <= n` (fn th => rewrite_tac[MATCH_MP wn_sub th]) >>
        qpat_x_assum `n - _ = _` (fn th => rewrite_tac[th])) >>
  qpat_x_assum `n = _ + _` kall_tac >>
  ex_tac [digit_def]
QED

(* The quotient and remainder of a * 2 ^ s by b, j bits further. *)
Theorem digit_inv:
  th.vars (t + 1) = n2w ((a * 2 ** s) MOD b) /\ th.vars (t + 2) = n2w b /\ th.vars (t + 5) = n2w ((a * 2 ** s) DIV b) /\
  b < 16777216 /\ 0 < b /\ j <= 8 ==>
  ?th1. lblk env (digit t j) th = SOME th1 /\ th1.vars (t + 1) = n2w ((a * 2 ** (s + j)) MOD b) /\
        th1.vars (t + 2) = n2w b /\ th1.vars (t + 5) = n2w ((a * 2 ** (s + j)) DIV b) /\
        !v. v <> t + 1 /\ v <> t + 5 /\ v <> t + 8 /\ v <> t + 9 ==> th1.vars v = th.vars v
Proof
  strip_tac >> `a * 2 ** (s + j) = (a * 2 ** s) * 2 ** j` by rewrite_tac[EXP_ADD, MULT_ASSOC] >> pop_assum SUBST1_TAC >>
  mp_tac (Q.INST [`a` |-> `a * 2 ** s`, `p` |-> `2 ** j`] div_ext) >> impl_tac >- acc >> disch_then (fn th => rewrite_tac[th]) >>
  qabbrev_tac `r = (a * 2 ** s) MOD b` >> `r < b` by (qunabbrev_tac `r` >> irule MOD_LESS >> acc) >>
  `2n ** j <= 2 ** 8` by (rewrite_tac[EXP_BASE_LE_MONO] >> asm_simp_tac arith_ss [EXP_BASE_LE_MONO]) >>
  `r * 2 ** j <= 16777215 * 2 ** 8` by (irule LESS_MONO_MULT2 >> conj_tac >> TRY acc >> decide_tac) >>
  mp_tac (Q.INST [`q` |-> `(a * 2 ** s) DIV b`] digit_run) >>
  impl_tac >- (rpt conj_tac >> TRY acc >- lin_tac [`r * 2 ** j <= _`] >- lin_tac [`b < _`] >> lin_tac [`j <= 8`]) >> strip_tac >>
  qexists_tac `th1` >> asm_rewrite_tac[] >> qpat_x_assum `!v. _` (qspec_then `t + 2` mp_tac) >> simp_tac std_ss [idx_lits] >> asm_rewrite_tac[]
QED

Theorem div_sticky[local]:
  0 < b /\ 0 < p ==> (r <> 0 <=> (r * p) MOD b <> 0 \/ (r * p) DIV b <> 0n)
Proof
  strip_tac >> `r = 0 <=> r * p = 0` by (rewrite_tac[MULT_EQ_0] >> lin_tac [`0 < p`]) >> pop_assum SUBST1_TAC >>
  qabbrev_tac `z = r * p` >> pop_assum kall_tac >> Cases_on `z = 0` >- asm_simp_tac std_ss [ZERO_DIV, ZERO_MOD] >>
  asm_rewrite_tac[] >> CCONTR_TAC >> `z MOD b = 0 /\ z DIV b = 0` by metis_tac[] >>
  `z = z DIV b * b + z MOD b` by metis_tac[DIVISION] >> pop_assum mp_tac >> asm_rewrite_tac[MULT, ADD]
QED

Theorem div_fold[local]:
  8388608 <= a /\ a < 16777216 /\ 8388608 <= b /\ b < 16777216 /\ 42 <= ka /\ ka <= 318 /\ 42 <= kb /\ kb <= 318 ==>
  let ma = (if a < b then 2 * a else a) in let k = (if a < b then ka - 1 else ka) in
  let n = ma * 2 ** 39 in
    rnd_spec (jam ((a * 2 ** 30) DIV b) ((a * 2 ** 30) MOD b <> 0)) F (ka + 482 - kb) =
    rnd_spec (n DIV b) (n MOD b <> 0) (k + 473 - kb)
Proof
  strip_tac >> simp_tac std_ss [LET_THM] >> qabbrev_tac `c = (if a < b then 10 else 9n)` >>
  `(if a < b then 2 * a else a) * 2 ** 39 = (a * 2 ** 30) * 2 ** c` by (qunabbrev_tac `c` >> Cases_on `a < b` >> asm_simp_tac arith_ss []) >>
  RULE_ASSUM_TAC (CONV_RULE pow_conv) >> CONV_TAC pow_conv >> pop_assum SUBST1_TAC >>
  `0 < b` by lin_tac [`8388608 <= b`] >> qabbrev_tac `n = a * 1073741824` >>
  mp_tac (Q.INST [`a` |-> `n`, `p` |-> `2 ** c`] div_ext) >>
  impl_tac >- acc >> disch_then (fn th => rewrite_tac[th]) >>
  `536870912 <= n DIV b` by (asm_simp_tac std_ss [X_LE_DIV] >> qunabbrev_tac `n` >> lin_tac [`8388608 <= a`, `b < 16777216`]) >>
  `n DIV b < 2147483648` by (asm_simp_tac std_ss [DIV_LT_X] >> qunabbrev_tac `n` >> lin_tac [`a < 16777216`, `8388608 <= b`]) >>
  qabbrev_tac `q = n DIV b` >> qabbrev_tac `r = n MOD b` >>
  `r < b` by (qunabbrev_tac `r` >> irule MOD_LESS >> acc) >>
  `ka + 482 - kb = (if a < b then ka - 1 else ka) + 473 - kb + c`
    by (qunabbrev_tac `c` >> Cases_on `a < b` >> asm_rewrite_tac[] >> lin_tac [`42 <= ka`, `kb <= 318`]) >>
  pop_assum SUBST1_TAC >> `0 < 2n ** c /\ 2n ** c <= 1024` by (qunabbrev_tac `c` >> Cases_on `a < b` >> asm_simp_tac std_ss []) >>
  qabbrev_tac `p = 2n ** c` >>
  `r * p < p * b` by (rewrite_tac[Once MULT_COMM] >> asm_simp_tac std_ss [LT_MULT_LCANCEL]) >>
  `(r * p) DIV b < p` by (asm_simp_tac std_ss [DIV_LT_X]) >>
  `r <> 0 <=> (r * p) MOD b <> 0 \/ (r * p) DIV b <> 0`
    by (irule div_sticky >> conj_tac >> acc) >>
  pop_assum SUBST1_TAC >> `2 ** c = p` by (qunabbrev_tac `p` >> rewrite_tac[]) >> inst_tac [`hi` |-> `q`, `low` |-> `(r * p) DIV b`, `sk` |-> `(r * p) MOD b <> 0`, `k` |-> `c`,
    `e` |-> `(if (a:num) < b then ka - 1 else ka) + 473 - kb`] spec_fold >>
  impl_tac >- (
    `q * p <= 2147483647 * 1024` by (irule LESS_MONO_MULT2 >> conj_tac >- lin_tac [`q < _`] >> acc) >> asm_rewrite_tac[] >>
    rpt conj_tac >- lin_tac [`536870912 <= q`] >- lin_tac [`q * p <= _`, `_ DIV b < p`, `p <= 1024`] >- lin_tac [`q < _`] >>
    Cases_on `a < b` >> asm_rewrite_tac[] >> lin_tac [`42 <= ka`, `kb <= 318`]) >>
  asm_rewrite_tac[] >> disch_then ACCEPT_TAC
QED

Theorem divm_run:
  th.vars (t + 1) = (x && 0x7FFFFFFFw) /\ th.vars (t + 2) = (y && 0x7FFFFFFFw) /\ fexp x < 255 /\ fexp y < 255 /\
  mant x <> 0 /\ mant y <> 0 /\ div_parts (mant x) (eexp x) (mant y) (eexp y) = (q0, sk0, e0) ==>
  ?th1 q e. lblk env (divm t) th = SOME th1 /\ th1.vars (t + 5) = n2w q /\ th1.vars (t + 6) = n2w e /\
            th1.vars (t + 3) = th.vars (t + 3) /\ th1.vars (t + 4) = th.vars (t + 4) /\
            0 < q /\ q < 4294967296 /\ 93 <= e /\ e <= 800 /\ rnd_spec q F e = rnd_spec q0 sk0 e0
Proof
  strip_tac >> mp_tac unpack2_run >> impl_tac >- (rpt conj_tac >> acc) >>
  disch_then (qx_choosel_then [`th2`, `a`, `b`, `ka`, `kb`] strip_assume_tac) >>
  `0 < b /\ a < 4294967296 /\ b < 4294967296` by lin_tac [`8388608 <= b`, `a < 16777216`, `b < 16777216`] >>
  rpt (qpat_x_assum `_ = _ * 2 ** _` (assume_tac o GSYM)) >> rpt (qpat_x_assum `_ = _ + 64 - _` (assume_tac o GSYM)) >>
  mp_tac (Q.INST [`th` |-> `setvar (t + 5) 0w th2`, `r` |-> `a`, `q` |-> `0`, `j` |-> `0`] digit_run) >>
  impl_tac >- (ex_tac []) >> simp_tac std_ss [] >> strip_tac >>
  mp_tac (Q.INST [`th` |-> `th1`, `s` |-> `0`, `j` |-> `8`] digit_inv) >>
  impl_tac >- (asm_simp_tac std_ss [] >> qpat_x_assum `!v. _` (qspec_then `t + 2` mp_tac) >> ex_tac []) >>
  simp_tac std_ss [] >> disch_then (qx_choose_then `th3` strip_assume_tac) >>
  mp_tac (Q.INST [`th` |-> `th3`, `s` |-> `8`, `j` |-> `8`] digit_inv) >>
  impl_tac >- (asm_simp_tac std_ss []) >> simp_tac std_ss [] >> disch_then (qx_choose_then `th4` strip_assume_tac) >>
  mp_tac (Q.INST [`th` |-> `th4`, `s` |-> `16`, `j` |-> `8`] digit_inv) >>
  impl_tac >- (asm_simp_tac std_ss []) >> simp_tac std_ss [] >> disch_then (qx_choose_then `th5` strip_assume_tac) >>
  mp_tac (Q.INST [`th` |-> `th5`, `s` |-> `24`, `j` |-> `6`] digit_inv) >>
  impl_tac >- (asm_simp_tac std_ss []) >> simp_tac std_ss [] >> disch_then (qx_choose_then `th6` strip_assume_tac) >>
  `th6.vars (t + 6) = n2w ka /\ th6.vars (t + 7) = n2w kb /\ th6.vars (t + 3) = th.vars (t + 3) /\ th6.vars (t + 4) = th.vars (t + 4)`
    by ex_tac [] >>
  mp_tac div_fold >> impl_tac >- (rpt conj_tac >> acc) >> simp_tac std_ss [LET_THM] >> strip_tac >>
  qabbrev_tac `n = a * 1073741824` >>
  `536870912 <= n DIV b` by (asm_simp_tac std_ss [X_LE_DIV] >> qunabbrev_tac `n` >> lin_tac [`8388608 <= a`, `b < 16777216`]) >>
  `n DIV b < 2147483648` by (asm_simp_tac std_ss [DIV_LT_X] >> qunabbrev_tac `n` >> lin_tac [`a < 16777216`, `8388608 <= b`]) >>
  `n MOD b < b` by (irule MOD_LESS >> acc) >> `n MOD b < 4294967296 /\ n DIV b < 4294967296` by lin_tac [`n MOD b < b`, `b < 4294967296`, `n DIV b < _`] >>
  `(n2w (n DIV b) || b2w (n MOD b <> 0)) = n2w (jam (n DIV b) (n MOD b <> 0)) : word32` by (irule wn_jam >> acc) >>
  `n2w (ka + 482) - n2w kb = n2w (ka + 482 - kb) : word32` by (irule wn_sub >> lin_tac [`kb <= 318`]) >>
  qexistsl_tac [`setvar (t + 6) (n2w (ka + 482 - kb)) (setvar (t + 5) (n2w (jam (n DIV b) (n MOD b <> 0))) th6)`,
                `jam (n DIV b) (n MOD b <> 0)`, `ka + 482 - kb`] >>
  rpt conj_tac
  >- (rewrite_tac[divm_def] >> ONCE_REWRITE_TAC[lblk_assoc] >>
      qpat_x_assum `lblk _ (LSeq _ _) th = _` (fn th => rewrite_tac[MATCH_MP lblk_seq th]) >>
      `lblk env (LSet (t + 5) (LConst 0w)) th2 = SOME (setvar (t + 5) 0w th2)` by simp_tac std_ss [lblk_def, leval_def, optionTheory.option_case_def] >>
      pop_assum (fn th => rewrite_tac[MATCH_MP lblk_seq th]) >>
      ex_tac [])
  >- ex_tac []
  >- ex_tac []
  >- ex_tac []
  >- ex_tac []
  >- (assume_tac (Q.INST [`q` |-> `n DIV b`, `s` |-> `n MOD b <> 0n`] (cj 1 jam_range)) >> lin_tac [`536870912 <= n DIV b`, `n DIV b <= _`])
  >- (irule jam_lt32 >> acc)
  >- lin_tac [`42 <= ka`, `kb <= 318`]
  >- lin_tac [`ka <= 318`, `42 <= kb`]
  >> qpat_x_assum `div_parts _ _ _ _ = _` mp_tac >> simp_tac std_ss [div_parts_def, LET_THM] >>
  rpt (qpat_x_assum `_ * 2 ** _ = _` (fn th => rewrite_tac[th])) >> rpt (qpat_x_assum `_ + 64 - _ = _` (fn th => rewrite_tac[th])) >>
  strip_tac >> qpat_x_assum `rnd_spec _ _ _ = rnd_spec _ _ _` SUBST1_TAC >> asm_rewrite_tac[]
QED

Theorem fdiv_run:
  th.vars (t + 1) = x /\ th.vars (t + 2) = y ==>
  ?th1. lblk env (fdiv_b t) th = SOME th1 /\ th1.vars t = fdiv_w x y
Proof
  strip_tac >> strip_assume_tac mags_run >> rewrite_tac[fdiv_b_def] >> asm_rewrite_tac[] >> qpat_x_assum `!s. _` kall_tac >>
  rewrite_tac[fdiv_w_def] >> simp_tac std_ss [LET_THM] >>
  qabbrev_tac `ax = x && 0x7FFFFFFFw` >> qabbrev_tac `ay = y && 0x7FFFFFFFw` >> qabbrev_tac `sg = (x ?? y) && 0x80000000w` >>
  `th0.vars (t + 1) = ax /\ th0.vars (t + 2) = ay /\ th0.vars (t + 3) = sg /\ th0.vars (t + 4) = sg` by metis_tac[] >>
  Cases_on `0x7F800000w <+ ax \/ 0x7F800000w <+ ay` >- ex_tac [infq_def, b2w_or] >>
  qpat_x_assum `~(_ \/ _)` (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
  Cases_on `ax = 0x7F800000w` >- ex_tac [infq_def, eqc_def, b2w_or] >>
  Cases_on `ay = 0x7F800000w` >- ex_tac [infq_def, eqc_def, b2w_or] >>
  Cases_on `ay = 0w` >- ex_tac [infq_def, eqc_def, b2w_or] >>
  Cases_on `ax = 0w` >- ex_tac [infq_def, eqc_def, b2w_or] >>
  `fexp x < 255 /\ fexp y < 255 /\ mant x <> 0 /\ mant y <> 0` by metis_tac[finite_mag, zero_mag] >>
  `?q0 sk0 e0. div_parts (mant x) (eexp x) (mant y) (eexp y) = (q0, sk0, e0)` by metis_tac[pairTheory.PAIR] >>
  mp_tac (Q.INST [`th` |-> `th0`] divm_run) >> impl_tac >- (metis_tac[]) >> strip_tac >>
  mp_tac (Q.INST [`m` |-> `divm t`, `th` |-> `th0`] fin_run) >> impl_tac >- (rpt conj_tac >> acc) >> strip_tac >>
  qexists_tac `th2` >> conj_tac >- ex_tac [infq_def, eqc_def, b2w_or] >>
  asm_simp_tac std_ss [] >> irule rnd_w_cong >> acc
QED

(* ---- Square root ---- *)

(* M holds the bits taken from the top of the radicand so far, s its root and r what is left; reg has the bits still to take. *)
Definition rinv_def:
  rinv R i M s r reg <=>
    M * 4294967296 + reg = R * 4 ** i /\ reg < 4294967296 /\ s * s + r = M /\ r <= 2 * s /\ R < 4294967296 /\ i <= 28n
End

Theorem rinv_bound:
  rinv R i M s r reg ==> s < 2 ** i /\ r <= 2 * 2 ** i
Proof
  rewrite_tac[rinv_def] >> strip_tac >>
  `R * 4 ** i < 4294967296 * 4 ** i` by (rewrite_tac[LT_MULT_RCANCEL] >> asm_rewrite_tac[ZERO_LT_EXP] >> decide_tac) >>
  `M < 4 ** i` by (qabbrev_tac `P = 4n ** i` >> qabbrev_tac `RP = R * P` >> lin_tac [`M * _ + _ = _`, `RP < _`]) >>
  `4n ** i = 2 ** i * 2 ** i` by (rewrite_tac[GSYM EXP_BASE_MULT] >> simp_tac std_ss []) >>
  sg `s < 2 ** i`
  >- (CCONTR_TAC >> `2 ** i <= s` by (pop_assum mp_tac >> rewrite_tac[NOT_LESS]) >>
      `2 ** i * 2 ** i <= s * s` by (irule LESS_MONO_MULT2 >> conj_tac >> acc) >>
      qabbrev_tac `ss = s * s` >> qabbrev_tac `pp = 2n ** i * 2 ** i` >> qpat_x_assum `4 ** i = pp` SUBST_ALL_TAC >>
      lin_tac [`M < pp`, `pp <= ss`, `ss + r = M`])
  >> lin_tac [`r <= 2 * s`, `s < 2 ** i`]
QED

Theorem square4[local]:
  (s * 2 + 1) * (s * 2 + 1) = (s * s) * 4 + s * 4 + 1 /\ (s * 2) * (s * 2) = (s * s) * 4n
Proof
  simp_tac arith_ss [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB]
QED

Theorem root_num[local]:
  rinv R i M s r reg /\ i < 28 ==>
  rinv R (i + 1) (M * 4 + reg DIV 1073741824)
       (if s * 4 + 1 <= r * 4 + reg DIV 1073741824 then s * 2 + 1 else s * 2)
       (if s * 4 + 1 <= r * 4 + reg DIV 1073741824 then r * 4 + reg DIV 1073741824 - (s * 4 + 1) else r * 4 + reg DIV 1073741824)
       ((reg * 4) MOD 4294967296) /\ reg DIV 1073741824 < 4
Proof
  rewrite_tac[rinv_def] >> strip_tac >>
  `reg = reg DIV 1073741824 * 1073741824 + reg MOD 1073741824 /\ reg MOD 1073741824 < 1073741824`
    by metis_tac[DIVISION, DECIDE ``0 < 1073741824n``] >>
  qabbrev_tac `d = reg DIV 1073741824` >> qabbrev_tac `m = reg MOD 1073741824` >>
  `d < 4` by lin_tac [`reg = _`, `reg < _`] >>
  `(reg * 4) MOD 4294967296 = m * 4`
    by (irule MOD_UNIQUE >> qexists_tac `d` >> conj_tac >> lin_tac [`m < _`, `reg = _`]) >>
  `4n ** (i + 1) = 4 ** i * 4` by simp_tac std_ss [EXP_ADD] >> asm_rewrite_tac[] >>
  qabbrev_tac `P = 4n ** i` >>
  conj_tac >- (rewrite_tac[MULT_ASSOC] >> qabbrev_tac `RP = R * P` >> lin_tac [`M * _ + _ = _`, `reg = _`]) >>
  conj_tac >- lin_tac [`m < _`] >>
  reverse conj_tac
  >- (Cases_on `s * 4 + 1 <= r * 4 + d`
      >- (asm_rewrite_tac[] >> lin_tac [`r <= 2 * s`, `d < 4`, `i < 28`, `_ <= r * 4 + d`])
      >> asm_rewrite_tac[] >> lin_tac [`~(_ <= r * 4 + d)`, `i < 28`]) >>
  Cases_on `s * 4 + 1 <= r * 4 + d`
  >- (asm_rewrite_tac[square4] >> qabbrev_tac `s2 = s * s` >> lin_tac [`s2 + r = M`, `_ <= r * 4 + d`])
  >> asm_rewrite_tac[square4] >> qabbrev_tac `s2 = s * s` >> lin_tac [`s2 + r = M`]
QED

Theorem root_run:
  th.vars (t + 1) = n2w reg /\ th.vars (t + 2) = n2w r /\ th.vars (t + 5) = n2w s /\ rinv R i M s r reg /\ i < 28 ==>
  ?th1 M1 s1 r1 reg1.
    lblk env (root t) th = SOME th1 /\ th1.vars (t + 1) = n2w reg1 /\ th1.vars (t + 2) = n2w r1 /\ th1.vars (t + 5) = n2w s1 /\
    rinv R (i + 1) M1 s1 r1 reg1 /\ !v. v <> t + 1 /\ v <> t + 2 /\ v <> t + 5 /\ v <> t + 8 ==> th1.vars v = th.vars v
Proof
  strip_tac >> imp_res_tac rinv_bound >>
  `2n ** i <= 2 ** 27` by (asm_simp_tac arith_ss [EXP_BASE_LE_MONO]) >>
  `reg < 4294967296` by (qpat_x_assum `rinv _ _ _ _ _ _` mp_tac >> rewrite_tac[rinv_def] >> strip_tac) >>
  `s < 134217728 /\ r <= 268435456` by (conj_tac >| [lin_tac [`s < 2 ** i`, `2 ** i <= _`], lin_tac [`r <= _`, `2 ** i <= _`]]) >>
  mp_tac root_num >> impl_tac >- (conj_tac >> acc) >>
  qabbrev_tac `d = reg DIV 1073741824` >> qabbrev_tac `r2 = r * 4 + d` >> qabbrev_tac `tr = s * 4 + 1` >> strip_tac >>
  `r2 < 4294967296 /\ tr < 4294967296`
    by (qunabbrev_tac `r2` >> qunabbrev_tac `tr` >> conj_tac >| [lin_tac [`r <= _`, `d < 4`], lin_tac [`s < 134217728`]]) >>
  `(n2w (r * 4) || n2w d : word32) = n2w r2` by (qunabbrev_tac `r2` >> irule or_low2 >> acc) >>
  `(n2w (s * 4) || 1w : word32) = n2w tr` by (qunabbrev_tac `tr` >> irule or_low2 >> decide_tac) >>
  `n2w reg >>> 30 = n2w d : word32` by (qunabbrev_tac `d` >> inst_tac [`a` |-> `reg`, `k` |-> `30`] wn_shr >> asm_simp_tac std_ss []) >>
  `(n2w (reg * 4) : word32) = n2w ((reg * 4) MOD 4294967296)` by simp[] >>
  qexistsl_tac [`THE (lblk env (root t) th)`, `M * 4 + d`, `if tr <= r2 then s * 2 + 1 else s * 2`, `if tr <= r2 then r2 - tr else r2`,
                `(reg * 4) MOD 4294967296`] >>
  qpat_x_assum `(n2w (reg * 4) : word32) = _` (fn th => rewrite_tac[GSYM th]) >>
  Cases_on `tr <= r2`
  >- (`n2w r2 - n2w tr = n2w (r2 - tr) : word32` by (irule wn_sub >> acc) >> ex_tac [root_def, or_low1, optionTheory.THE_DEF])
  >> ex_tac [root_def, or_low1, optionTheory.THE_DEF]
QED

Theorem roots_run:
  !n i th M s r reg.
    th.vars (t + 1) = n2w reg /\ th.vars (t + 2) = n2w r /\ th.vars (t + 5) = n2w s /\ rinv R i M s r reg /\ n + i = 28 ==>
    ?th1 M1 s1 r1 reg1.
      (!z. lblk env (roots n t z) th = lblk env z th1) /\ th1.vars (t + 2) = n2w r1 /\ th1.vars (t + 5) = n2w s1 /\
      rinv R 28 M1 s1 r1 reg1 /\ !v. v <> t + 1 /\ v <> t + 2 /\ v <> t + 5 /\ v <> t + 8 ==> th1.vars v = th.vars v
Proof
  Induct >> rpt strip_tac
  >- (`i = 28` by decide_tac >> qpat_x_assum `i = 28` SUBST_ALL_TAC >> qexistsl_tac [`th`, `M`, `s`, `r`, `reg`] >>
      asm_simp_tac std_ss [roots_def])
  >> `i < 28` by decide_tac >> mp_tac root_run >> impl_tac >- (rpt conj_tac >> acc) >> strip_tac >>
  first_x_assum (qspecl_then [`i + 1`, `th1`, `M1`, `s1`, `r1`, `reg1`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> TRY acc >> decide_tac) >>
  disch_then (qx_choosel_then [`th2`, `M2`, `s2`, `r2`, `reg2`] strip_assume_tac) >>
  qexistsl_tac [`th2`, `M2`, `s2`, `r2`, `reg2`] >> asm_simp_tac std_ss [roots_def] >>
  qpat_x_assum `lblk _ (root _) _ = _` (fn th => rewrite_tac[MATCH_MP lblk_seq th]) >> asm_rewrite_tac[]
QED

(* After 28 steps the radicand is R * 2^24. *)
Theorem rinv_end:
  rinv R 28 M s r reg ==> s = ROOT 2 (R * 16777216) /\ (r <> 0 <=> s * s <> R * 16777216) /\ s * s + r = R * 16777216 /\ r <= 2 * s
Proof
  rewrite_tac[rinv_def] >> CONV_TAC pow_conv >> strip_tac >> `M = R * 16777216` by lin_tac [`M * _ + _ = _`, `reg < _`] >>
  qpat_x_assum `M = _` SUBST_ALL_TAC >> asm_rewrite_tac[] >> qabbrev_tac `mm = R * 16777216` >>
  conj_tac
  >- (CONV_TAC SYM_CONV >> irule logrootTheory.ROOT_UNIQUE >> rewrite_tac[EXP_2, ADD1, LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >>
      qabbrev_tac `ss = s * s` >> conj_tac >> lin_tac [`ss + r = mm`, `r <= 2 * s`])
  >> qabbrev_tac `ss = s * s` >> lin_tac [`ss + r = mm`]
QED

Theorem sqrtm_run:
  th.vars (t + 1) = (x && 0x7FFFFFFFw) /\ fexp x < 255 /\ mant x <> 0 /\ sqrt_parts (mant x) (eexp x) = (q0, sk0, e0) ==>
  ?th1 q e. lblk env (sqrtm t) th = SOME th1 /\ th1.vars (t + 5) = n2w q /\ th1.vars (t + 6) = n2w e /\
            th1.vars (t + 3) = 0w /\ th1.vars (t + 4) = 0w /\
            0 < q /\ q < 4294967296 /\ 93 <= e /\ e <= 800 /\ rnd_spec q F e = rnd_spec q0 sk0 e0
Proof
  strip_tac >> inst_tac [`m` |-> `t + 1`, `e` |-> `t + 6`] unpack_run >>
  impl_tac >- (rpt conj_tac >> TRY acc >> decide_tac) >> strip_tac >>
  `2 ** 23 <= mant x * 2 ** nsh (mant x) /\ mant x * 2 ** nsh (mant x) < 2 ** 24 /\ nsh (mant x) <= 23`
    by (irule nsh_ok >> rewrite_tac[mant_lt] >> decide_tac) >>
  `1 <= eexp x /\ eexp x <= 254` by (rewrite_tac[eexp_def] >> rpt conj_tac >> rw[] >> decide_tac) >>
  qabbrev_tac `kx = nsh (mant x)` >> qabbrev_tac `a = mant x * 2 ** kx` >> qabbrev_tac `ka = eexp x + 64 - kx` >>
  `42 <= ka /\ ka <= 318 /\ eexp x + 200 - kx = ka + 136` by (qunabbrev_tac `ka` >> lin_tac [`kx <= 23`, `1 <= eexp x`, `eexp x <= 254`]) >>
  qabbrev_tac `o2 = if ODD ka then 1 else 0n` >> `o2 <= 1` by (qunabbrev_tac `o2` >> Cases_on `ODD ka` >> asm_simp_tac std_ss []) >>
  qabbrev_tac `R = a * 2 ** (6 + o2)` >>
  `536870912 <= R /\ R < 2147483648`
    by (qunabbrev_tac `R` >> `o2 = 0 \/ o2 = 1` by lin_tac [`o2 <= 1`] >> asm_simp_tac std_ss [] >>
        lin_tac [`2 ** 23 <= a`, `a < 2 ** 24`]) >>
  qabbrev_tac `th2 = setvar (t + 5) 0w (setvar (t + 2) 0w (setvar (t + 1) (n2w R) th1))` >>
  `th2.vars (t + 1) = n2w R /\ th2.vars (t + 2) = n2w 0 /\ th2.vars (t + 5) = n2w 0 /\ th2.vars (t + 6) = n2w ka`
    by (qunabbrev_tac `th2` >> ex_tac []) >>
  `rinv R 0 0 0 0 R` by (rewrite_tac[rinv_def] >> simp_tac std_ss [] >> lin_tac [`R < _`]) >>
  qspecl_then [`28`, `0`, `th2`, `0`, `0`, `0`, `R`] mp_tac roots_run >> impl_tac >- (rpt conj_tac >> TRY acc >> decide_tac) >>
  disch_then (qx_choosel_then [`th3`, `M1`, `s1`, `r1`, `reg1`] strip_assume_tac) >>
  `th3.vars (t + 6) = n2w ka` by ex_tac [] >>
  `s1 < 2 ** 28 /\ r1 <= 2 * 2 ** 28` by (irule rinv_bound >> metis_tac[]) >> imp_res_tac rinv_end >>
  `67108864 <= s1`
    by (CCONTR_TAC >> `s1 <= 67108863` by lin_tac [`~(67108864 <= s1)`] >>
        `s1 * s1 <= 67108863 * 67108863` by (irule LESS_MONO_MULT2 >> conj_tac >> acc) >> qabbrev_tac `ss = s1 * s1` >>
        lin_tac [`ss <= _`, `ss + r1 = _`, `r1 <= 2 * s1`, `s1 <= _`, `536870912 <= R`]) >>
  `s1 < 4294967296 /\ r1 < 4294967296` by lin_tac [`s1 < _`, `r1 <= 2 * 2 ** 28`] >>
  `(n2w s1 || b2w (r1 <> 0)) = n2w (jam s1 (r1 <> 0)) : word32` by (irule wn_jam >> acc) >>
  `ka < 4294967296 /\ a < 4294967296` by lin_tac [`ka <= _`, `a < _`] >>
  `n2w ka >>> 1 = n2w (ka DIV 2) : word32` by (inst_tac [`a` |-> `ka`, `k` |-> `1`] wn_shr >> asm_simp_tac std_ss []) >>
  `2 * (ka DIV 2) + o2 = ka` by (qunabbrev_tac `o2` >> rewrite_tac[GSYM odd_split]) >>
  qexistsl_tac [`setvar (t + 4) 0w (setvar (t + 3) 0w (setvar (t + 6) (n2w (ka DIV 2 + 390)) (setvar (t + 5) (n2w (jam s1 (r1 <> 0))) th3)))`,
                `jam s1 (r1 <> 0)`, `ka DIV 2 + 390`] >>
  rpt conj_tac
  >- (rewrite_tac[sqrtm_def] >> qpat_x_assum `lblk _ (unpack _ _) th = _` (fn th => rewrite_tac[MATCH_MP lblk_seq th]) >>
      `lblk env (LSet (t + 1) (LBin LShl (LVar (t + 1)) (LBin LAdd (LConst 6w) (LBin LAnd (LVar (t + 6)) (LConst 1w))))) th1 =
       SOME (setvar (t + 1) (n2w R) th1)`
        by (`6 + o2 < 32 /\ 6 + o2 < 4294967296` by lin_tac [`o2 <= 1`] >> ex_tac [and1, b2w_num] >> qunabbrev_tac `R` >> rewrite_tac[]) >>
      pop_assum (fn th => rewrite_tac[MATCH_MP lblk_seq th]) >>
      `lblk env (LSet (t + 2) (LConst 0w)) (setvar (t + 1) (n2w R) th1) = SOME (setvar (t + 2) 0w (setvar (t + 1) (n2w R) th1))`
        by simp_tac std_ss [lblk_def, leval_def, optionTheory.option_case_def] >>
      pop_assum (fn th => rewrite_tac[MATCH_MP lblk_seq th]) >>
      `lblk env (LSet (t + 5) (LConst 0w)) (setvar (t + 2) 0w (setvar (t + 1) (n2w R) th1)) = SOME th2`
        by (qunabbrev_tac `th2` >> simp_tac std_ss [lblk_def, leval_def, optionTheory.option_case_def]) >>
      pop_assum (fn th => rewrite_tac[MATCH_MP lblk_seq th]) >>
      qpat_x_assum `!z. _` (fn th => rewrite_tac[th]) >>
      qpat_x_assum `s1 = _` kall_tac >> qpat_x_assum `r1 <> 0 <=> _` kall_tac >> ex_tac [])
  >- ex_tac []
  >- ex_tac []
  >- ex_tac []
  >- ex_tac []
  >- (assume_tac (Q.INST [`q` |-> `s1`, `s` |-> `r1 <> 0n`] (cj 1 jam_range)) >> lin_tac [`67108864 <= s1`, `s1 <= _`])
  >- (irule jam_lt32 >> acc)
  >- decide_tac
  >- lin_tac [`_ = ka`, `ka <= _`]
  >> `nsh (mant x) = kx /\ mant x * 2 ** kx = a` by (qunabbrev_tac `a` >> qunabbrev_tac `kx` >> rewrite_tac[]) >>
  `ODD (ka + 136) = ODD ka` by simp_tac std_ss [ODD_ADD] >>
  `(if ODD ka then 2 * a else a) * 1073741824 = R * 16777216`
    by (qunabbrev_tac `R` >> qunabbrev_tac `o2` >> rpt (pop_assum kall_tac) >> Cases_on `ODD ka` >> asm_simp_tac arith_ss []) >>
  `(if ODD ka then ka + 136 - 1 else ka + 136) = (ka DIV 2 + 68) * 2`
    by (qpat_x_assum `_ = ka` mp_tac >> qunabbrev_tac `o2` >> qabbrev_tac `h = ka DIV 2` >> rpt (pop_assum kall_tac) >>
        Cases_on `ODD ka` >> asm_rewrite_tac[] >> decide_tac) >>
  `sqrt_parts (mant x) (eexp x) = (s1, s1 * s1 <> R * 16777216, ka DIV 2 + 390)`
    by (simp_tac std_ss [sqrt_parts_def, LET_THM] >>
        qpat_x_assum `nsh _ = kx` (fn th => rewrite_tac[th]) >> qpat_x_assum `mant x * _ = a` (fn th => rewrite_tac[th]) >>
        qpat_x_assum `_ = ka + 136` (fn th => rewrite_tac[th]) >> qpat_x_assum `ODD (ka + 136) = _` (fn th => rewrite_tac[th]) >>
        qpat_x_assum `_ * 1073741824 = _` (fn th => rewrite_tac[th]) >> qpat_x_assum `s1 = _` (fn th => rewrite_tac[GSYM th]) >>
        qpat_x_assum `_ = _ * 2` (fn th => rewrite_tac[th]) >> simp_tac std_ss [MULT_DIV] >> decide_tac) >>
  `q0 = s1 /\ (sk0 = (r1 <> 0)) /\ e0 = ka DIV 2 + 390`
    by (qpat_x_assum `sqrt_parts _ _ = (q0, _, _)` mp_tac >> qpat_x_assum `sqrt_parts _ _ = _` (fn th => rewrite_tac[th]) >>
        qpat_x_assum `r1 <> 0 <=> _` (fn th => rewrite_tac[th]) >> rewrite_tac[pairTheory.PAIR_EQ] >> metis_tac[]) >>
  qpat_x_assum `q0 = _` SUBST1_TAC >> qpat_x_assum `sk0 = _` SUBST1_TAC >> qpat_x_assum `e0 = _` SUBST1_TAC >>
  irule spec_jam >> CONV_TAC pow_conv >> rpt conj_tac >> lin_tac [`67108864 <= s1`, `s1 < 4294967296`]
QED

Theorem fsqrt_run:
  th.vars (t + 1) = x ==> ?th1. lblk env (fsqrt_b t) th = SOME th1 /\ th1.vars t = fsqrt_w x
Proof
  strip_tac >> rewrite_tac[fsqrt_w_def] >> simp_tac std_ss [LET_THM] >> qabbrev_tac `ax = x && 0x7FFFFFFFw` >>
  Cases_on `0x7F800000w <+ ax` >- ex_tac [fsqrt_b_def, infq_def] >>
  Cases_on `ax = 0w` >- ex_tac [fsqrt_b_def, infq_def, eqc_def] >>
  `(x && 0x80000000w) <> 0w <=> word_msb x` by (rpt (pop_assum kall_tac) >> BBLAST_TAC) >>
  Cases_on `word_msb x` >- ex_tac [fsqrt_b_def, infq_def, eqc_def] >>
  Cases_on `ax = 0x7F800000w` >- ex_tac [fsqrt_b_def, infq_def, eqc_def] >>
  `fexp x < 255 /\ mant x <> 0` by metis_tac[finite_mag, zero_mag] >>
  `x = ax` by (qunabbrev_tac `ax` >> qpat_x_assum `~word_msb x` mp_tac >> rpt (pop_assum kall_tac) >> BBLAST_TAC) >>
  `?q0 sk0 e0. sqrt_parts (mant x) (eexp x) = (q0, sk0, e0)` by metis_tac[pairTheory.PAIR] >>
  mp_tac (Q.INST [`th` |-> `setvar (t + 2) ax th`] sqrtm_run) >> impl_tac >- (ex_tac [] >> metis_tac[]) >> strip_tac >>
  mp_tac (Q.INST [`m` |-> `sqrtm t`, `th` |-> `setvar (t + 2) ax th`] fin_run) >> impl_tac >- (rpt conj_tac >> acc) >> strip_tac >>
  `lblk env (rnd_b t) th1 = SOME th2`
    by (qpat_x_assum `lblk _ (LSeq _ _) _ = _` mp_tac >> qpat_assum `lblk _ (sqrtm _) _ = _` (fn th => rewrite_tac[MATCH_MP lblk_seq th])) >>
  qexists_tac `th2` >> conj_tac >- (qpat_x_assum `x = ax` kall_tac >> ex_tac [fsqrt_b_def, infq_def, eqc_def]) >>
  asm_simp_tac std_ss [] >> irule rnd_w_cong >> acc
QED

(* ---- Addition ---- *)

(* Two aligned mantissas with 6 bits below them and one that says whether any was lost, against add_parts' 38 bits. *)
Theorem add_big[local]:
  0 < b /\ b < 1073741824 /\ 32 <= dd ==>
  (if dd < 64 then (b * 4294967296) DIV 2 ** dd else 0) < 1073741824 /\
  ((if dd < 64 then (b * 4294967296) MOD 2 ** dd <> 0 else b * 4294967296 <> 0) \/
   (if dd < 64 then (b * 4294967296) DIV 2 ** dd else 0) <> 0)
Proof
  strip_tac >> Cases_on `dd < 64`
  >- (asm_rewrite_tac[] >> `0 < 2n ** dd` by rewrite_tac[ZERO_LT_EXP, DECIDE ``0 < 2n``] >>
      `2n ** 32 <= 2 ** dd` by asm_simp_tac arith_ss [EXP_BASE_LE_MONO] >> qabbrev_tac `p = 2n ** dd` >> conj_tac
      >- (asm_simp_tac std_ss [DIV_LT_X] >> irule LESS_LESS_EQ_TRANS >> qexists_tac `1073741824 * 2 ** 32` >>
          conj_tac >- lin_tac [`b < _`] >> rewrite_tac[LE_MULT_LCANCEL] >> disj2_tac >> acc)
      >> mp_tac (Q.INST [`b` |-> `p`, `r` |-> `b * 4294967296`, `p` |-> `1`] div_sticky) >> impl_tac >- (conj_tac >> TRY acc >> decide_tac) >>
      rewrite_tac[MULT_RIGHT_1] >> disch_then (fn th => rewrite_tac[GSYM th]) >> lin_tac [`0 < b`])
  >> asm_rewrite_tac[] >> lin_tac [`0 < b`]
QED

Theorem add_small[local]:
  dd < 32 ==>
  (b * 4294967296) DIV 2 ** dd = (b DIV 2 ** dd) * 4294967296 + (b MOD 2 ** dd) * 2 ** (32 - dd) /\
  (b * 4294967296) MOD 2 ** dd = 0 /\ (b MOD 2 ** dd) * 2 ** (32 - dd) < 4294967296
Proof
  strip_tac >> `0 < 2n ** dd /\ 0 < 2n ** (32 - dd)` by rewrite_tac[ZERO_LT_EXP, DECIDE ``0 < 2n``] >>
  `4294967296 = 2 ** (32 - dd) * 2n ** dd`
    by (rewrite_tac[GSYM EXP_ADD] >> `32 - dd + dd = 32` by decide_tac >> pop_assum SUBST1_TAC >> EVAL_TAC) >>
  qabbrev_tac `p = 2n ** dd` >> qabbrev_tac `w = 2n ** (32 - dd)` >>
  `b = b DIV p * p + b MOD p /\ b MOD p < p` by metis_tac[DIVISION] >> qabbrev_tac `bs = b DIV p` >> qabbrev_tac `m = b MOD p` >>
  `b * (w * p) = (b * w) * p` by simp_tac arith_ss [] >>
  `(b * 4294967296) DIV p = b * w /\ (b * 4294967296) MOD p = 0`
    by (qpat_x_assum `4294967296 = _` SUBST1_TAC >> qpat_x_assum `b * _ = _` SUBST1_TAC >>
        conj_tac >- (irule MULT_DIV >> acc) >> irule MOD_EQ_0 >> acc) >>
  asm_rewrite_tac[] >> conj_tac
  >- (qpat_x_assum `4294967296 = _` SUBST1_TAC >> qpat_x_assum `b = _ + _` SUBST1_TAC >> simp_tac arith_ss [RIGHT_ADD_DISTRIB])
  >> qpat_x_assum `4294967296 = _` SUBST1_TAC >> rewrite_tac[Once MULT_COMM, LT_MULT_LCANCEL] >> conj_tac >> acc
QED

Theorem low6[local]:
  dd < 7 ==> (mb * 64) MOD 2 ** dd = 0
Proof
  strip_tac >> `mb * 64 = (mb * 2 ** (6 - dd)) * 2 ** dd`
    by (rewrite_tac[GSYM MULT_ASSOC, GSYM EXP_ADD] >> `6 - dd + dd = 6` by decide_tac >> pop_assum SUBST1_TAC >> EVAL_TAC) >>
  pop_assum SUBST1_TAC >> irule MOD_EQ_0 >> rewrite_tac[ZERO_LT_EXP, DECIDE ``0 < 2n``]
QED

Theorem bs_bounds[local]:
  mb < 16777216 /\ mb <= ma * 2 ** dd ==>
  (mb * 64) DIV 2 ** dd <= ma * 64 /\ (7 <= dd ==> (mb * 64) DIV 2 ** dd < 8388608)
Proof
  strip_tac >> `0 < 2n ** dd` by rewrite_tac[ZERO_LT_EXP, DECIDE ``0 < 2n``] >>
  conj_tac
  >- (irule LESS_EQ_TRANS >> qexists_tac `((ma * 64) * 2 ** dd) DIV 2 ** dd` >> conj_tac
      >- (irule DIV_LE_MONOTONE >> conj_tac >- acc >> qabbrev_tac `mp = ma * 2 ** dd` >>
          `ma * 64 * 2 ** dd = mp * 64` by (qunabbrev_tac `mp` >> simp_tac arith_ss []) >> pop_assum SUBST1_TAC >> lin_tac [`mb <= mp`])
      >> qpat_x_assum `0 < 2 ** dd` (fn th => rewrite_tac[MATCH_MP MULT_DIV th, LESS_EQ_REFL]))
  >> strip_tac >> asm_simp_tac std_ss [DIV_LT_X] >> irule LESS_LESS_EQ_TRANS >> qexists_tac `8388608 * 2 ** 7` >>
  conj_tac >- lin_tac [`mb < _`] >> rewrite_tac[LE_MULT_LCANCEL] >> disj2_tac >> asm_simp_tac arith_ss [EXP_BASE_LE_MONO]
QED

Theorem add_lin[local]:
  (mw:num) < 4294967296 /\ bs <= A /\ A < 1073741824 /\ (mw <> 0 ==> 536870912 <= A /\ bs < 8388608) /\
  h = (if diff then A - bs - (if mw <> 0 then 1 else 0) else A + bs) ==>
  ?low. (if diff then A * 4294967296 - (bs * 4294967296 + mw) - 0 else A * 4294967296 + (bs * 4294967296 + mw)) = h * 4294967296 + low /\
        low < 4294967296 /\ (mw <> 0 <=> low <> 0) /\ (mw <> 0 ==> 67108864 <= h) /\ h < 2147483648
Proof
  strip_tac >> qexists_tac `if diff /\ mw <> 0 then 4294967296 - mw else mw` >> Cases_on `mw = 0`
  >- (qpat_x_assum `mw <> 0 ==> _` kall_tac >> qpat_x_assum `h = _` mp_tac >> Cases_on `diff` >> asm_rewrite_tac[] >> decide_tac)
  >> `536870912 <= A /\ bs < 8388608` by metis_tac[] >> qpat_x_assum `mw <> 0 ==> _` kall_tac >>
  qpat_x_assum `h = _` mp_tac >> Cases_on `diff` >> asm_rewrite_tac[] >> decide_tac
QED

Theorem add_split[local]:
  0 < mb /\ ma < 16777216 /\ mb < 16777216 /\ dd = ea - eb /\ (dd <> 0 ==> 8388608 <= ma) /\ mb <= ma * 2 ** dd /\
  bs = (if 31 < dd then 0 else (mb * 64) DIV 2 ** dd) /\ (sk <=> 31 < dd \/ (mb * 64) MOD 2 ** dd <> 0) /\
  h = (if diff then ma * 64 - bs - (if sk then 1 else 0) else ma * 64 + bs) /\ add_parts ma ea mb eb diff = (q0, sk0) ==>
  ?low. q0 = h * 4294967296 + low /\ low < 4294967296 /\ (sk <=> sk0 \/ low <> 0) /\ (sk ==> 67108864 <= h) /\ h < 2147483648 /\ bs <= ma * 64 /\
        bs < 1073741824
Proof
  strip_tac >> mp_tac bs_bounds >> impl_tac >- (rpt conj_tac >> acc) >> strip_tac >>
  `(mb * 64) DIV 2 ** dd <= mb * 64` by (irule DIV_LESS_EQ >> rewrite_tac[ZERO_LT_EXP, DECIDE ``0 < 2n``]) >>
  qpat_x_assum `add_parts _ _ _ _ _ = _` mp_tac >> rewrite_tac[add_parts_def, LET_DEF] >> BETA_TAC >>
  qpat_x_assum `dd = _` (fn th => rewrite_tac[GSYM th]) >>
  `!m:num. m * 2 ** 38 = (m * 64) * 4294967296` by simp_tac arith_ss [] >> pop_assum (fn th => rewrite_tac[th]) >>
  qabbrev_tac `A = ma * 64` >> qabbrev_tac `B = mb * 64` >>
  `0 < B /\ B < 1073741824 /\ A < 1073741824` by (qunabbrev_tac `A` >> qunabbrev_tac `B` >> lin_tac [`0 < mb`, `mb < _`, `ma < _`]) >>
  Cases_on `31 < dd`
  >- (`32 <= dd /\ 7 <= dd /\ dd <> 0` by decide_tac >> `8388608 <= ma` by res_tac >>
      `536870912 <= A` by (qunabbrev_tac `A` >> lin_tac [`8388608 <= ma`]) >>
      mp_tac (Q.INST [`b` |-> `B`] add_big) >> impl_tac >- (rpt conj_tac >> acc) >>
      qabbrev_tac `x = if dd < 64 then (B * 4294967296) DIV 2 ** dd else 0` >>
      qabbrev_tac `s0 = if dd < 64 then (B * 4294967296) MOD 2 ** dd <> 0 else B * 4294967296 <> 0` >> strip_tac >>
      `bs = 0 /\ sk` by metis_tac[] >> rewrite_tac[pairTheory.PAIR_EQ] >> strip_tac >>
      qpat_x_assum `_ = q0` (SUBST1_TAC o SYM) >> qpat_x_assum `_ = (sk0:bool)` (SUBST1_TAC o SYM) >>
          qexists_tac `if diff then 4294967296 - x - (if s0 then 1 else 0) else x` >>
      `(x <> 0 \/ s0) = T` by metis_tac[] >> pop_assum mp_tac >>
      qpat_x_assum `h = _` mp_tac >>
      qpat_x_assum `bs = 0` SUBST1_TAC >>
      `sk = T` by metis_tac[] >> pop_assum SUBST1_TAC >> qpat_x_assum `A < _` mp_tac >> qpat_x_assum `536870912 <= A` mp_tac >>
      qpat_x_assum `x < _` mp_tac >> rpt (pop_assum kall_tac) >>
      Cases_on `diff` >> Cases_on `s0` >> rewrite_tac[] >> decide_tac)
  >> `dd < 64 /\ dd < 32` by decide_tac >> mp_tac (Q.INST [`b` |-> `B`] add_small) >> impl_tac >- acc >> strip_tac >>
  `mb * 64 = B` by (qunabbrev_tac `B` >> rewrite_tac[]) >>
  qabbrev_tac `m = B MOD 2 ** dd` >> qabbrev_tac `mw = m * 2 ** (32 - dd)` >>
  `m = 0 <=> mw = 0` by (qunabbrev_tac `mw` >> rewrite_tac[MULT_EQ_0, EXP_EQ_0] >> decide_tac) >>
  `bs = B DIV 2 ** dd /\ (sk <=> mw <> 0)` by metis_tac[] >>
  `mw <> 0 ==> 536870912 <= A /\ bs < 8388608`
    by (strip_tac >> `7 <= dd` by (CCONTR_TAC >> `dd < 7` by decide_tac >> imp_res_tac low6 >> metis_tac[]) >>
        `dd <> 0` by decide_tac >> `8388608 <= ma` by res_tac >> conj_tac >- (qunabbrev_tac `A` >> lin_tac [`8388608 <= ma`]) >> metis_tac[]) >>
  `bs <= A /\ bs < 1073741824` by (conj_tac >- metis_tac[] >> `bs <= B` by metis_tac[] >> lin_tac [`bs <= B`, `B < _`]) >>
  qpat_x_assum `_ DIV _ = _ + _` (fn th => rewrite_tac[th]) >> qpat_x_assum `_ MOD _ = 0` (fn th => rewrite_tac[th]) >>
  qpat_x_assum `dd < 64` (fn th => rewrite_tac[th]) >> qpat_x_assum `bs = B DIV _` (fn th => rewrite_tac[GSYM th]) >>
  rewrite_tac[pairTheory.PAIR_EQ] >> strip_tac >> `sk0 = F` by metis_tac[] >> pop_assum SUBST1_TAC >>
  qpat_x_assum `_ = q0` (SUBST1_TAC o SYM) >> qpat_x_assum `sk <=> mw <> 0` SUBST_ALL_TAC >>
  mp_tac add_lin >> impl_tac >- (rpt conj_tac >> acc) >> strip_tac >> qexists_tac `low` >> rewrite_tac[] >> rpt conj_tac >> acc
QED

(* The same with a second operand of zero, and what the rounder makes of it. *)
Theorem add_fold:
  ma < 16777216 /\ mb < 16777216 /\ dd = ea - eb /\ (dd <> 0 ==> 8388608 <= ma) /\ mb <= ma * 2 ** dd /\ 1 <= ea /\ ea <= 254 /\
  bs = (if 31 < dd then 0 else (mb * 64) DIV 2 ** dd) /\ (sk <=> if 31 < dd then mb <> 0 else (mb * 64) MOD 2 ** dd <> 0) /\
  h = (if diff then ma * 64 - bs - (if sk then 1 else 0) else ma * 64 + bs) /\ add_parts ma ea mb eb diff = (q0, sk0) ==>
  h < 2147483648 /\ bs <= ma * 64 /\ bs < 1073741824 /\ (sk ==> 67108864 <= h) /\
  (h * 2 + (if sk then 1 else 0) = 0 <=> q0 = 0) /\
  (q0 <> 0 ==> rnd_spec (h * 2 + (if sk then 1 else 0)) F (ea + 355) = rnd_spec q0 sk0 (ea + 324))
Proof
  strip_tac >>
  `?low. q0 = h * 4294967296 + low /\ low < 4294967296 /\ (sk <=> sk0 \/ low <> 0) /\ (sk ==> 67108864 <= h) /\ h < 2147483648 /\
         bs <= ma * 64 /\ bs < 1073741824`
    by (Cases_on `mb = 0`
        >- (qpat_x_assum `mb = 0` SUBST_ALL_TAC >> qexists_tac `0` >>
            `0 < 2n ** dd` by rewrite_tac[ZERO_LT_EXP, DECIDE ``0 < 2n``] >>
            `bs = 0 /\ ~sk` by (Cases_on `31 < dd` >> asm_simp_tac std_ss [ZERO_DIV, ZERO_MOD]) >>
            qpat_x_assum `add_parts _ _ _ _ _ = _` mp_tac >> rewrite_tac[add_parts_def, LET_DEF] >> BETA_TAC >>
            asm_simp_tac std_ss [ZERO_DIV, ZERO_MOD] >> strip_tac >> Cases_on `diff` >> fs[])
        >> `0 < mb` by decide_tac >>
        `sk <=> 31 < dd \/ (mb * 64) MOD 2 ** dd <> 0` by (Cases_on `31 < dd` >> metis_tac[]) >>
        mp_tac add_split >> impl_tac >- (rpt conj_tac >> acc) >> disch_then ACCEPT_TAC) >>
  qpat_x_assum `h = _` kall_tac >> qpat_x_assum `bs = _` kall_tac >> qpat_x_assum `sk <=> if _ then _ else _` kall_tac >>
  qpat_x_assum `q0 = _` SUBST1_TAC >> conj_tac >- acc >> conj_tac >- acc >> conj_tac >- acc >> conj_tac >- acc >> Cases_on `sk`
  >- (`67108864 <= h` by metis_tac[] >> rewrite_tac[] >> conj_tac >- lin_tac [`67108864 <= h`] >> disch_then kall_tac >>
      `(F \/ 1 <> 0n) = (sk0 \/ low <> 0)` by metis_tac[DECIDE ``1 <> 0n``] >>
      `ea + 355 + 1 = ea + 324 + 32` by lin_tac [] >>
      mp_tac (Q.INST [`hi` |-> `h`, `k` |-> `32`, `sk` |-> `sk0`, `e` |-> `ea + 324`] spec_split) >> CONV_TAC pow_conv >>
      impl_tac >- (rpt conj_tac >> TRY acc >> lin_tac [`67108864 <= h`, `h < _`, `low < _`]) >>
      mp_tac (Q.INST [`hi` |-> `h`, `low` |-> `1`, `k` |-> `1`, `sk` |-> `F`, `e` |-> `ea + 355`] spec_split) >> CONV_TAC pow_conv >>
      impl_tac >- (rpt conj_tac >> lin_tac [`67108864 <= h`, `h < _`]) >>
      qpat_x_assum `_ = (sk0 \/ _)` SUBST1_TAC >> qpat_x_assum `ea + _ + _ = _` SUBST1_TAC >>
      disch_then SUBST1_TAC >> disch_then SUBST1_TAC >> REFL_TAC)
  >> `~sk0 /\ low = 0` by (qpat_x_assum `F <=> _` mp_tac >> rpt (pop_assum kall_tac) >> Cases_on `sk0` >> simp_tac std_ss []) >>
  qpat_x_assum `low = 0` SUBST1_TAC >> qpat_x_assum `~sk0` (fn th => rewrite_tac[th, ADD_0]) >>
  conj_tac >- lin_tac [] >> strip_tac >>
  `0 < h` by lin_tac [`h * _ <> 0`] >>
  mp_tac (Q.INST [`q` |-> `h`, `k` |-> `32`, `e` |-> `ea + 356`] spec_shift) >> CONV_TAC pow_conv >>
  impl_tac >- (rpt conj_tac >> lin_tac [`0 < h`, `h < _`]) >>
  mp_tac (Q.INST [`q` |-> `h`, `k` |-> `1`, `e` |-> `ea + 356`] spec_shift) >> CONV_TAC pow_conv >>
  impl_tac >- (rpt conj_tac >> lin_tac [`0 < h`, `h < _`]) >>
  `ea + 356 - 1 = ea + 355 /\ ea + 356 - 32 = ea + 324` by lin_tac [] >>
  qpat_x_assum `_ - 1 = _` SUBST1_TAC >> qpat_x_assum `_ - 32 = _` SUBST1_TAC >> disch_then SUBST1_TAC >> disch_then SUBST1_TAC >> rewrite_tac[]
QED

(* The larger and the smaller of two finite operands, as the block picks them. *)
Theorem order_facts:
  fexp a < 255 /\ fexp b < 255 /\ ~((a && 0x7FFFFFFFw : word32) <+ (b && 0x7FFFFFFFw)) ==>
  eexp b <= eexp a /\ mant b <= mant a * 2 ** (eexp a - eexp b) /\ (eexp a - eexp b <> 0 ==> 8388608 <= mant a) /\
  1 <= eexp a /\ eexp a <= 254 /\ 1 <= eexp b /\ eexp b <= 254 /\ mant a < 16777216 /\ mant b < 16777216
Proof
  strip_tac >> mp_tac (Q.INST [`x` |-> `a`, `y` |-> `b`] mag_order) >> impl_tac >- (rpt conj_tac >> TRY acc >> metis_tac[mag_le]) >>
  strip_tac >> asm_rewrite_tac[] >>
  `1 <= eexp a /\ eexp a <= 254 /\ 1 <= eexp b /\ eexp b <= 254` by (rewrite_tac[eexp_def] >> rpt conj_tac >> rw[] >> decide_tac) >>
  asm_rewrite_tac[] >> `mant a < 16777216 /\ mant b < 16777216` by (conj_tac >> mp_tac (SPEC_ALL mant_lt) >> metis_tac[mant_lt, EVAL ``2n ** 24``]) >>
  asm_rewrite_tac[] >> strip_tac >> `fexp a <> 0` by (strip_tac >> fs[eexp_def]) >> asm_simp_tac std_ss [mant_def]
QED

(* Only the assignments at the front of a block. *)
Theorem lblk_setseq:
  lblk env (LSeq (LSet r e) s) th = case leval env th e of NONE => NONE | SOME v => lblk env s (setvar r v th)
Proof
  simp[lblk_def] >> CASE_TAC
QED

val set_thms = [lblk_setseq, leval_def, lbin_def, setvar_vars, APPLY_UPDATE_THM, b2w_ne0, wn_id, wn_lo, wn_shl, word_add_n2w,
                idx_lits, optionTheory.option_case_def, pairTheory.pair_case_thm];

Theorem dd_mask[local]:
  dd < 32 ==> (n2w dd && 31w : word32) = n2w dd
Proof
  strip_tac >> mp_tac (Q.INST [`a` |-> `dd`, `k` |-> `5`] wn_and) >> simp[]
QED

Theorem sum_word[local]:
  bs <= A /\ (sk ==> 67108864 <= if df then A - bs - (if sk then 1 else 0) else A + bs) ==>
  (if ~df then n2w (A + bs) else n2w A - n2w bs - b2w sk) = n2w (if df then A - bs - (if sk then 1 else 0) else A + bs) : word32
Proof
  strip_tac >> Cases_on `df` >> rewrite_tac[] >> imp_res_tac wn_sub >> asm_rewrite_tac[] >> Cases_on `sk`
  >- (mp_tac (Q.INST [`a` |-> `A - bs`, `b` |-> `1`] wn_sub) >> impl_tac
      >- (qpat_x_assum `T ==> _` mp_tac >> rewrite_tac[] >> rpt (pop_assum kall_tac) >> decide_tac) >> simp_tac std_ss [b2w_def])
  >> rewrite_tac[b2w_def, WORD_SUB_RZERO, SUB_0]
QED

Theorem mask31[local]:
  w2n (w && 31w : word32) < 32
Proof
  `(w && 31w) <+ (32w : word32)` by BBLAST_TAC >> fs[WORD_LO]
QED

Theorem addm_head:
  th.vars (t + 1) = x /\ th.vars (t + 2) = y /\ th.vars (t + 5) = (x && 0x7FFFFFFFw) /\ th.vars (t + 6) = (y && 0x7FFFFFFFw) /\
  (if (x && 0x7FFFFFFFw) <+ (y && 0x7FFFFFFFw) then y else x) = a /\
  (if (x && 0x7FFFFFFFw) <+ (y && 0x7FFFFFFFw) then (y && 0x7FFFFFFFw) else (x && 0x7FFFFFFFw)) = (a && 0x7FFFFFFFw) /\
  (if (x && 0x7FFFFFFFw) <+ (y && 0x7FFFFFFFw) then (x && 0x7FFFFFFFw) else (y && 0x7FFFFFFFw)) = (b && 0x7FFFFFFFw) ==>
  !s. lblk env (LSeq (LSet t (LBin LAnd (LBin LAnd (LVar (t + 1)) (LVar (t + 2))) (LConst 0x80000000w)))
   (LSeq (LSet (t + 3) (LBin LAnd (LSel (LBin LLtU (LVar (t + 5)) (LVar (t + 6))) (LVar (t + 2)) (LVar (t + 1))) (LConst 0x80000000w)))
   (LSeq (LSet (t + 4) (LBin LAnd (LBin LXor (LVar (t + 1)) (LVar (t + 2))) (LConst 0x80000000w)))
   (LSeq (LSet (t + 1) (LSel (LBin LLtU (LVar (t + 5)) (LVar (t + 6))) (LVar (t + 6)) (LVar (t + 5))))
   (LSeq (LSet (t + 2) (LSel (LBin LLtU (LVar (t + 5)) (LVar (t + 6))) (LVar (t + 5)) (LVar (t + 6)))) s))))) th =
  lblk env s (setvar (t + 2) (b && 0x7FFFFFFFw) (setvar (t + 1) (a && 0x7FFFFFFFw)
     (setvar (t + 4) ((x ?? y) && 0x80000000w) (setvar (t + 3) (a && 0x80000000w) (setvar t (x && y && 0x80000000w) th)))))
Proof
  rpt strip_tac >> `((x && y) && 0x80000000w) = (x && y && 0x80000000w)` by rewrite_tac[WORD_AND_ASSOC] >>
  asm_simp_tac std_ss set_thms
QED

(* The block up to the rounder: a is the operand of the larger magnitude. *)
Theorem addm_run:
  th.vars (t + 1) = x /\ th.vars (t + 2) = y /\ th.vars (t + 5) = (x && 0x7FFFFFFFw) /\ th.vars (t + 6) = (y && 0x7FFFFFFFw) /\
  fexp x < 255 /\ fexp y < 255 /\ a = (if (x && 0x7FFFFFFFw) <+ (y && 0x7FFFFFFFw) then y else x) /\
  b = (if (x && 0x7FFFFFFFw) <+ (y && 0x7FFFFFFFw) then x else y) /\
  add_parts (mant a) (eexp a) (mant b) (eexp b) (word_msb a <> word_msb b) = (q0, sk0) ==>
  ?th1 q. lblk env (addm t) th = SOME th1 /\ th1.vars (t + 5) = n2w q /\ th1.vars (t + 6) = n2w (eexp a + 355) /\
          th1.vars t = (x && y && 0x80000000w) /\ th1.vars (t + 3) = (a && 0x80000000w) /\ th1.vars (t + 4) = 0w /\
          q < 4294967296 /\ 356 <= eexp a + 355 /\ eexp a + 355 <= 800 /\ (q = 0 <=> q0 = 0) /\
          (q0 <> 0 ==> rnd_spec q F (eexp a + 355) = rnd_spec q0 sk0 (eexp a + 324))
Proof
  strip_tac >>
  `fexp a < 255 /\ fexp b < 255 /\ ~((a && 0x7FFFFFFFw : word32) <+ (b && 0x7FFFFFFFw))`
    by (qpat_x_assum `a = _` SUBST1_TAC >> qpat_x_assum `b = _` SUBST1_TAC >>
        Cases_on `(x && 0x7FFFFFFFw) <+ (y && 0x7FFFFFFFw)` >> asm_rewrite_tac[] >>
        pop_assum mp_tac >> rewrite_tac[WORD_LO] >> lin_tac []) >>
  mp_tac order_facts >> impl_tac >- (rpt conj_tac >> acc) >> strip_tac >>
  qabbrev_tac `df = (word_msb a <> word_msb b)` >>
  `((x ?? y) && 0x80000000w = 0w) = ~df`
    by (qunabbrev_tac `df` >> qpat_x_assum `a = _` SUBST1_TAC >> qpat_x_assum `b = _` SUBST1_TAC >> rpt (pop_assum kall_tac) >>
        Cases_on `(x && 0x7FFFFFFFw) <+ (y && 0x7FFFFFFFw)` >> asm_rewrite_tac[] >> pop_assum kall_tac >> BBLAST_TAC) >>
  qabbrev_tac `ma = mant a` >> qabbrev_tac `mb = mant b` >> qabbrev_tac `ea = eexp a` >> qabbrev_tac `eb = eexp b` >>
  qabbrev_tac `dd = ea - eb` >>
  qabbrev_tac `bs = if 31 < dd then 0 else (mb * 64) DIV 2 ** dd` >>
  qabbrev_tac `sk = if 31 < dd then mb <> 0 else (mb * 64) MOD 2 ** dd <> 0` >>
  qabbrev_tac `h = if df then ma * 64 - bs - (if sk then 1 else 0) else ma * 64 + bs` >>
  mp_tac (Q.INST [`diff` |-> `df`] add_fold) >> impl_tac >- (rpt conj_tac >> TRY acc2) >> strip_tac >>
  qabbrev_tac `th3 = setvar (t + 2) (b && 0x7FFFFFFFw) (setvar (t + 1) (a && 0x7FFFFFFFw)
     (setvar (t + 4) ((x ?? y) && 0x80000000w) (setvar (t + 3) (a && 0x80000000w) (setvar t (x && y && 0x80000000w) th))))` >>
  `th3.vars (t + 1) = (a && 0x7FFFFFFFw) /\ th3.vars (t + 2) = (b && 0x7FFFFFFFw) /\ th3.vars (t + 3) = (a && 0x80000000w) /\
   th3.vars (t + 4) = ((x ?? y) && 0x80000000w) /\ th3.vars t = (x && y && 0x80000000w)`
    by (qunabbrev_tac `th3` >> ex_tac []) >>
  inst_tac [`th` |-> `th3`, `m` |-> `t + 1`, `e` |-> `t + 6`, `x` |-> `a`] unfin_run >>
  impl_tac >- (rpt conj_tac >> TRY acc >> lin_tac []) >> disch_then (qx_choose_then `th4` strip_assume_tac) >>
  inst_tac [`th` |-> `th4`, `m` |-> `t + 2`, `e` |-> `t + 7`, `x` |-> `b`] unfin_run >>
  impl_tac >- (rpt conj_tac >> TRY acc >> TRY (lin_tac [] >> NO_TAC) >> fs[outside_def]) >> disch_then (qx_choose_then `th5` strip_assume_tac) >>
  `th5.vars (t + 1) = n2w ma /\ th5.vars (t + 6) = n2w ea /\ th5.vars (t + 3) = (a && 0x80000000w) /\
   th5.vars (t + 4) = ((x ?? y) && 0x80000000w) /\ th5.vars t = (x && y && 0x80000000w) /\ th5.vars (t + 2) = n2w mb /\ th5.vars (t + 7) = n2w eb`
    by fs[outside_def] >>
  `h * 2 + (if sk then 1 else 0) < 4294967296` by (Cases_on `sk` >> rewrite_tac[] >> lin_tac [`h < _`]) >>
  qexistsl_tac [`setvar (t + 4) 0w (setvar (t + 6) (n2w (ea + 355)) (setvar (t + 5) (n2w (h * 2 + if sk then 1 else 0))
     (setvar (t + 5) (n2w h) (setvar (t + 9) (b2w sk) (setvar (t + 8) (n2w bs) (setvar (t + 7) (n2w dd)
       (setvar (t + 2) (n2w (mb * 64)) (setvar (t + 1) (n2w (ma * 64)) th5))))))))`, `h * 2 + if sk then 1 else 0`] >>
  reverse conj_tac
  >- (rpt conj_tac >> TRY acc >> TRY (ex_tac [] >> NO_TAC) >- lin_tac [`1 <= ea`] >> lin_tac [`ea <= 254`]) >>
  `(if (x && 0x7FFFFFFFw) <+ (y && 0x7FFFFFFFw) then y else x) = a`
    by (qpat_x_assum `a = _` (fn th => rewrite_tac[GSYM th])) >>
  `(if (x && 0x7FFFFFFFw) <+ (y && 0x7FFFFFFFw) then (y && 0x7FFFFFFFw) else (x && 0x7FFFFFFFw)) = (a && 0x7FFFFFFFw) /\
   (if (x && 0x7FFFFFFFw) <+ (y && 0x7FFFFFFFw) then (x && 0x7FFFFFFFw) else (y && 0x7FFFFFFFw)) = (b && 0x7FFFFFFFw)`
    by (qpat_x_assum `_ = a` (SUBST1_TAC o SYM) >> qpat_x_assum `b = _` SUBST1_TAC >>
        Cases_on `(x && 0x7FFFFFFFw) <+ (y && 0x7FFFFFFFw)` >> asm_rewrite_tac[]) >>
  qpat_x_assum `b = _` kall_tac >>
  rewrite_tac[addm_def] >>
  inst_tac [] addm_head >> impl_tac >- (rpt conj_tac >> acc) >> disch_then (fn th => rewrite_tac[th]) >>
  `setvar (t + 2) (b && 0x7FFFFFFFw) (setvar (t + 1) (a && 0x7FFFFFFFw)
     (setvar (t + 4) ((x ?? y) && 0x80000000w) (setvar (t + 3) (a && 0x80000000w) (setvar t (x && y && 0x80000000w) th)))) = th3`
    by (qunabbrev_tac `th3` >> REFL_TAC) >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `lblk _ _ th3 = _` (fn th => rewrite_tac[MATCH_MP lblk_seq th]) >>
  qpat_x_assum `lblk _ _ th4 = _` (fn th => rewrite_tac[MATCH_MP lblk_seq th]) >>
  qpat_x_assum `_ = a` kall_tac >> qpat_x_assum `a = _` kall_tac >>
  `n2w ea - n2w eb = n2w dd : word32` by (qunabbrev_tac `dd` >> irule wn_sub >> acc) >>
  `ma * 64 < 4294967296 /\ mb * 64 < 4294967296 /\ dd < 4294967296 /\ bs < 4294967296`
    by (rpt conj_tac >| [lin_tac [`ma < _`], lin_tac [`mb < _`], qunabbrev_tac `dd` >> lin_tac [`ea <= 254`], lin_tac [`bs < _`]]) >>
  `(if 31 < dd then 0w else n2w (mb * 64) >>> w2n (n2w dd && 31w : word32)) = n2w bs : word32`
    by (qunabbrev_tac `bs` >> Cases_on `31 < dd` >- asm_rewrite_tac[] >> `dd < 32` by lin_tac [`~(31 < dd)`] >>
        qpat_x_assum `~(31 < dd)` (fn th => rewrite_tac[th]) >> asm_simp_tac std_ss [dd_mask, wn_id, wn_shr]) >>
  `w2n (n2w dd && 31w : word32) < 32` by rewrite_tac[mask31] >>
  `((n2w bs << w2n (n2w dd && 31w : word32)) = (n2w (mb * 64) : word32)) = ~sk`
    by (qunabbrev_tac `bs` >> qunabbrev_tac `sk` >> Cases_on `31 < dd`
        >- (qpat_x_assum `31 < dd` (fn th => rewrite_tac[th, ZERO_SHIFT]) >> asm_simp_tac std_ss [wn_lo] >> lin_tac [])
        >> `dd < 32` by lin_tac [`~(31 < dd)`] >> qpat_x_assum `~(31 < dd)` (fn th => rewrite_tac[th]) >>
        mp_tac (Q.INST [`q` |-> `mb * 64`, `s` |-> `dd`] lost_bits) >> impl_tac >- acc >>
        asm_simp_tac std_ss [dd_mask, wn_id] >> metis_tac[]) >>
  pop_assum (assume_tac o REWRITE_RULE [wn_shl]) >>
  `(if ((x ?? y) && 0x80000000w) = 0w then n2w (ma * 64 + bs) else n2w (ma * 64) - n2w bs - b2w sk) = n2w h : word32`
    by (mp_tac (Q.INST [`A` |-> `ma * 64`] sum_word) >> impl_tac
        >- (conj_tac >- acc >> qpat_x_assum `sk ==> _` mp_tac >> qunabbrev_tac `h` >> disch_then ACCEPT_TAC) >>
        qpat_x_assum `_ = ~df` (fn th => rewrite_tac[th]) >> disch_then (fn th => rewrite_tac[th]) >> qunabbrev_tac `h` >> REFL_TAC) >>
  `(n2w (h * 2) || b2w sk : word32) = n2w (h * 2 + if sk then 1 else 0)`
    by (Cases_on `sk` >> rewrite_tac[b2w_def, or_low1, WORD_OR_CLAUSES, ADD_0]) >>
  rpt (qpat_x_assum `_ ==> _` kall_tac) >> qpat_x_assum `_ = ~df` kall_tac >> qpat_x_assum `_ <=> q0 = 0` kall_tac >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >>
  ex_tac [eqc_def]
QED

Theorem fadd_run:
  th.vars (t + 1) = x /\ th.vars (t + 2) = y ==> ?th1. lblk env (fadd_b t) th = SOME th1 /\ th1.vars t = fadd_w x y
Proof
  strip_tac >> rewrite_tac[fadd_w_def] >> simp_tac std_ss [LET_THM] >>
  qabbrev_tac `ax = x && 0x7FFFFFFFw` >> qabbrev_tac `ay = y && 0x7FFFFFFFw` >>
  qabbrev_tac `th0 = setvar (t + 6) ay (setvar (t + 5) ax th)` >>
  `!s. lblk env (LSeq (LSet (t + 5) (LBin LAnd (LVar (t + 1)) (LConst 0x7FFFFFFFw)))
        (LSeq (LSet (t + 6) (LBin LAnd (LVar (t + 2)) (LConst 0x7FFFFFFFw))) s)) th = lblk env s th0`
    by (gen_tac >> qunabbrev_tac `th0` >> asm_simp_tac std_ss set_thms) >>
  rewrite_tac[fadd_b_def] >> pop_assum (fn th => rewrite_tac[th]) >>
  `th0.vars (t + 1) = x /\ th0.vars (t + 2) = y /\ th0.vars (t + 5) = ax /\ th0.vars (t + 6) = ay` by (qunabbrev_tac `th0` >> ex_tac []) >>
  qpat_x_assum `Abbrev (th0 = _)` kall_tac >>
  Cases_on `0x7F800000w <+ ax \/ 0x7F800000w <+ ay` >- ex_tac [infq_def, b2w_or] >>
  qpat_x_assum `~(_ \/ _)` (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
  Cases_on `ax = 0x7F800000w` >- ex_tac [infq_def, eqc_def, b2w_or] >>
  Cases_on `ay = 0x7F800000w` >- ex_tac [infq_def, eqc_def, b2w_or] >>
  `fexp x < 255 /\ fexp y < 255` by metis_tac[finite_mag] >>
  qabbrev_tac `a = if ax <+ ay then y else x` >> qabbrev_tac `b = if ax <+ ay then x else y` >>
  `?q0 sk0. add_parts (mant a) (eexp a) (mant b) (eexp b) (word_msb a <> word_msb b) = (q0, sk0)` by metis_tac[pairTheory.PAIR] >>
  mp_tac (Q.INST [`th` |-> `th0`] addm_run) >>
  impl_tac >- (qunabbrev_tac `a` >> qunabbrev_tac `b` >> qunabbrev_tac `ax` >> qunabbrev_tac `ay` >> rpt conj_tac >> FIRST [REFL_TAC, acc]) >> strip_tac >>
  `(n2w q = 0w : word32) = (q0 = 0)`
    by (`(n2w q = n2w 0 : word32) = (q = 0)` by (irule (cj 3 wn_lo) >> conj_tac >- acc >> decide_tac) >> metis_tac[]) >>
  `lblk env (LIf (eqc (t + 5) 0w) LSkip (rnd_b t)) th1 = if q0 = 0 then SOME th1 else lblk env (rnd_b t) th1`
    by (asm_simp_tac std_ss [lblk_def, eqc_def, leval_def, lbin_def, b2w_ne0, pairTheory.pair_case_thm, optionTheory.option_case_def]) >>
  `lblk env (LSeq (addm t) (LIf (eqc (t + 5) 0w) LSkip (rnd_b t))) th0 = if q0 = 0 then SOME th1 else lblk env (rnd_b t) th1`
    by (qpat_x_assum `lblk _ (addm _) _ = _` (fn th => rewrite_tac[MATCH_MP lblk_seq th]) >> acc) >>
  qabbrev_tac `code = LSeq (addm t) (LIf (eqc (t + 5) 0w) LSkip (rnd_b t))` >>
  `!c a b th. lblk env (LIf c a b) th = case leval env th c of NONE => NONE | SOME v => if v <> 0w then lblk env a th else lblk env b th`
    by rewrite_tac[lblk_def] >>
  asm_simp_tac std_ss [infq_def, eqc_def, leval_def, lbin_def, b2w_ne0, b2w_or, pairTheory.pair_case_thm, optionTheory.option_case_def] >>
  Cases_on `q0 = 0` >- asm_simp_tac std_ss [] >>
  `0 < q` by (`q <> 0` by metis_tac[] >> lin_tac [`q <> 0`]) >>
  mp_tac (Q.INST [`th` |-> `th1`, `e` |-> `eexp a + 355`] rnd_run) >>
  impl_tac >- (rpt conj_tac >> TRY acc >> lin_tac [`356 <= _`]) >> disch_then (qx_choose_then `th2` strip_assume_tac) >>
  asm_simp_tac std_ss [] >> irule rnd_w_cong >> metis_tac[]
QED

Theorem fsub_run:
  th.vars (t + 1) = x /\ th.vars (t + 2) = y ==>
  ?th1. lblk env (fsub_b t) th = SOME th1 /\ th1.vars t = fadd_w x (y ?? 0x80000000w)
Proof
  strip_tac >> rewrite_tac[fsub_b_def] >>
  mp_tac (Q.INST [`th` |-> `setvar (t + 2) (y ?? 0x80000000w) th`, `y` |-> `y ?? 0x80000000w`] fadd_run) >>
  impl_tac >- ex_tac [] >> asm_simp_tac std_ss set_thms
QED

(* ---- Conversions ---- *)

Theorem sign_word:
  ((x && 0x80000000w : word32) <> 0w <=> word_msb x) /\ (x && 0x80000000w : word32) = if word_msb x then 0x80000000w else 0w
Proof
  conj_tac >- BBLAST_TAC >> Cases_on `word_msb x` >> asm_rewrite_tac[] >> pop_assum mp_tac >> BBLAST_TAC
QED

Theorem sgn_sel:
  ((if b then 0x80000000w else 0w) : word32) <> 0w <=> b
Proof
  rw[]
QED

Theorem itof_run:
  th.vars (t + 1) = x ==> ?th1. lblk env (itof_b uns t) th = SOME th1 /\ th1.vars t = itof_w x uns
Proof
  strip_tac >> rewrite_tac[itof_w_def] >> simp_tac std_ss [LET_THM] >> Cases_on `x = 0w`
  >- (Cases_on `uns` >> ex_tac [itof_b_def, eqc_def])
  >> asm_rewrite_tac[] >> qabbrev_tac `neg = (~uns /\ word_msb x)` >> qabbrev_tac `mg = if neg then w2n (-x) else w2n x` >>
  `0 < mg /\ mg < 4294967296`
    by (qunabbrev_tac `mg` >> `-x <> 0w` by asm_rewrite_tac[WORD_NEG_EQ_0] >>
        `w2n x <> 0 /\ w2n (-x) <> 0` by asm_rewrite_tac[w2n_eq_0] >>
        assume_tac (ISPEC ``x:word32`` w2n_lt) >> assume_tac (ISPEC ``-x:word32`` w2n_lt) >>
        RULE_ASSUM_TAC (REWRITE_RULE [EVAL ``dimword (:32)``]) >> Cases_on `neg` >> asm_rewrite_tac[] >> decide_tac) >>
  qabbrev_tac `th2 = setvar (t + 6) 512w (setvar (t + 4) 0w (setvar (t + 5) (n2w mg)
     (setvar (t + 3) (if neg then 0x80000000w else 0w) th)))` >>
  mp_tac (Q.INST [`th` |-> `th2`, `q` |-> `mg`, `e` |-> `512`] rnd_run) >>
  impl_tac >- (rpt conj_tac >> TRY acc >> TRY decide_tac >> qunabbrev_tac `th2` >> ex_tac []) >> strip_tac >>
  qexists_tac `th1` >> conj_tac
  >- (qpat_x_assum `lblk _ _ th2 = _` (fn th => rewrite_tac[GSYM th]) >> qunabbrev_tac `th2` >> rewrite_tac[itof_b_def] >>
      `(if neg then 0w - x else x) = n2w mg` by (qunabbrev_tac `mg` >> Cases_on `neg` >> asm_rewrite_tac[n2w_w2n, WORD_SUB_LZERO]) >>
      pop_assum (fn th => rewrite_tac[GSYM th]) >> qpat_x_assum `Abbrev (mg = _)` kall_tac >> qunabbrev_tac `neg` >>
      Cases_on `uns` >> asm_simp_tac std_ss (set_thms @ [eqc_def, Once lblk_def, sign_word, sgn_sel]) >>
      ONCE_REWRITE_TAC[lblk_def] >> asm_simp_tac std_ss (set_thms @ [eqc_def, sign_word, sgn_sel]))
  >> `th2.vars (t + 3) = (if neg then 0x80000000w else 0w) /\ th2.vars (t + 4) = 0w` by (qunabbrev_tac `th2` >> ex_tac []) >>
  asm_rewrite_tac[] >> irule rnd_w_cong >>
  mp_tac (Q.INST [`q` |-> `mg`, `k` |-> `31`, `e` |-> `512`] spec_shift) >> CONV_TAC pow_conv >>
  impl_tac >- (rpt conj_tac >> lin_tac [`0 < mg`, `mg < _`]) >> simp_tac std_ss []
QED

Theorem nan_mag:
  fp32_isNan x <=> 0x7F800000w <+ (x && 0x7FFFFFFFw : word32)
Proof
  rewrite_tac[nan_bits2, mag_cases]
QED

(* What a float's integer part is in 32 bits, and when it does not fit. *)
Theorem trunc32[local]:
  m < 16777216 /\ (150 <= e ==> 8388608 <= m) /\ 1 <= e /\ e <= 255 ==>
  (e < 150 ==> tval m e = (if e < 119 then 0 else m DIV 2 ** (150 - e)) /\ tval m e < 16777216) /\
  (150 <= e /\ e <= 158 ==> tval m e = m * 2 ** (e - 150) /\ tval m e < 4294967296) /\
  (158 < e ==> 4294967296 <= tval m e)
Proof
  strip_tac >> rewrite_tac[tval_def] >> rpt conj_tac >> strip_tac
  >- (`~(150 <= e)` by decide_tac >> asm_rewrite_tac[] >>
      `0 < 2n ** (150 - e)` by rewrite_tac[ZERO_LT_EXP, DECIDE ``0 < 2n``] >>
      `m DIV 2 ** (150 - e) <= m` by (irule DIV_LESS_EQ >> acc) >> reverse conj_tac >- decide_tac >>
      Cases_on `e < 119` >> asm_rewrite_tac[] >> irule LESS_DIV_EQ_ZERO >> irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** 24` >>
      conj_tac >- lin_tac [`m < _`] >> asm_simp_tac arith_ss [EXP_BASE_LE_MONO])
  >- (asm_rewrite_tac[] >> `2n ** (e - 150) <= 2 ** 8` by asm_simp_tac arith_ss [EXP_BASE_LE_MONO] >>
      `m * 2 ** (e - 150) <= 16777215 * 2 ** 8` by (irule LESS_MONO_MULT2 >> conj_tac >> TRY acc >> decide_tac) >>
      qabbrev_tac `P = m * 2 ** (e - 150)` >> lin_tac [`P <= _`])
  >> `150 <= e` by decide_tac >> asm_rewrite_tac[] >> `2n ** 9 <= 2 ** (e - 150)` by asm_simp_tac arith_ss [EXP_BASE_LE_MONO] >>
  `8388608 * 2 ** 9 <= m * 2 ** (e - 150)` by (irule LESS_MONO_MULT2 >> conj_tac >> TRY acc >> res_tac) >>
  qabbrev_tac `P = m * 2 ** (e - 150)` >> lin_tac [`_ <= P`]
QED

Theorem ftoi_run:
  th.vars (t + 1) = x ==> ?th1. lblk env (ftoi_b uns t) th = SOME th1 /\ th1.vars t = ftoi_w x uns
Proof
  strip_tac >> rewrite_tac[ftoi_w_def, nan_mag] >> simp_tac std_ss [LET_THM] >>
  qabbrev_tac `th0 = setvar (t + 5) (x && 0x7FFFFFFFw) (setvar (t + 3) (x && 0x80000000w) th)` >>
  `!s. lblk env (LSeq (LSet (t + 3) (LBin LAnd (LVar (t + 1)) (LConst 0x80000000w)))
        (LSeq (LSet (t + 5) (LBin LAnd (LVar (t + 1)) (LConst 0x7FFFFFFFw))) s)) th = lblk env s th0`
    by (gen_tac >> qunabbrev_tac `th0` >> asm_simp_tac std_ss set_thms) >>
  rewrite_tac[ftoi_b_def] >> pop_assum (fn th => rewrite_tac[th]) >>
  `th0.vars (t + 3) = (x && 0x80000000w) /\ th0.vars (t + 5) = (x && 0x7FFFFFFFw)` by (qunabbrev_tac `th0` >> ex_tac []) >>
  Cases_on `0x7F800000w <+ (x && 0x7FFFFFFFw)` >- ex_tac [infq_def] >>
  inst_tac [`th` |-> `th0`, `m` |-> `t + 5`, `e` |-> `t + 6`] unfin_run >>
  impl_tac >- (conj_tac >- simp_tac std_ss [idx_lits] >> acc) >> disch_then (qx_choose_then `th2` strip_assume_tac) >>
  `th2.vars (t + 3) = (x && 0x80000000w)` by fs[outside_def] >>
  qabbrev_tac `m = mant x` >> qabbrev_tac `e = eexp x` >> strip_assume_tac frac_lt >>
  `1 <= e /\ e <= 255 /\ m < 16777216 /\ (150 <= e ==> 8388608 <= m)`
    by (qunabbrev_tac `e` >> qunabbrev_tac `m` >> rewrite_tac[eexp_def, mant_def] >> Cases_on `fexp x = 0` >> asm_rewrite_tac[] >>
        simp_tac std_ss [] >> decide_tac) >>
  mp_tac trunc32 >> impl_tac >- (rpt conj_tac >> acc) >> strip_tac >>
  `(190 <= e ==> 158 < e) /\ m < 4294967296 /\ e < 4294967296` by decide_tac >>
  qabbrev_tac `v = if e < 150 then (if e < 119 then 0 else m DIV 2 ** (150 - e)) else (m * 2 ** ((e - 150) MOD 32)) MOD 4294967296` >>
  `v < 4294967296` by (qunabbrev_tac `v` >> Cases_on `e < 150` >> asm_rewrite_tac[]
                       >- (`tval m e < 16777216` by res_tac >> res_tac >> decide_tac) >> simp_tac std_ss []) >>
  `~(158 < e) ==> v = tval m e`
    by (strip_tac >> qunabbrev_tac `v` >> Cases_on `e < 150` >- (res_tac >> asm_rewrite_tac[]) >>
        `150 <= e /\ e <= 158` by decide_tac >> `tval m e = m * 2 ** (e - 150) /\ tval m e < 4294967296` by metis_tac[] >>
        `(e - 150) MOD 32 = e - 150` by (irule LESS_MOD >> decide_tac) >> asm_rewrite_tac[] >> irule LESS_MOD >> metis_tac[]) >>
  `119 <= e /\ e < 150 ==> (n2w m : word32) >>> w2n ((150w - n2w e) && 31w : word32) = n2w (m DIV 2 ** (150 - e))`
    by (strip_tac >> `(150w - n2w e : word32) = n2w (150 - e)` by (irule wn_sub >> decide_tac) >>
        `150 - e < 32 /\ 150 - e < 4294967296` by decide_tac >> 
        `n2w m >>> (150 - e) = n2w (m DIV 2 ** (150 - e)) : word32` by (mp_tac (Q.INST [`a` |-> `m`, `k` |-> `150 - e`] wn_shr) >> asm_simp_tac std_ss []) >>
        `(n2w (150 - e) && 31w : word32) = n2w (150 - e)` by (irule dd_mask >> acc) >>
        asm_simp_tac std_ss [wn_id]) >>
  `~(e < 150) ==> (n2w m : word32) << w2n ((n2w e - 150w) && 31w : word32) = n2w v`
    by (strip_tac >> `(n2w e - 150w : word32) = n2w (e - 150)` by (irule wn_sub >> decide_tac) >>
        `(n2w (e - 150) && 31w : word32) = n2w ((e - 150) MOD 32)` by (mp_tac (Q.INST [`a` |-> `e - 150`, `k` |-> `5`] wn_and) >> simp[]) >>
        `(e - 150) MOD 32 < 4294967296` by (irule LESS_TRANS >> qexists_tac `32` >> simp[]) >>
        asm_simp_tac std_ss [wn_id, wn_shl] >> qunabbrev_tac `v` >> asm_simp_tac std_ss [] >> simp[]) >>
  qabbrev_tac `th3 = setvar (t + 5) (n2w v) (setvar (t + 4) (b2w (158 < e)) th2)` >>
  `!s. lblk env (LSeq (LSet (t + 4) (LBin LLtU (LConst 158w) (LVar (t + 6))))
     (LSeq (LIf (LBin LLtU (LVar (t + 6)) (LConst 150w))
              (LSet (t + 5) (LSel (LBin LLtU (LVar (t + 6)) (LConst 119w)) (LConst 0w)
                                  (LBin LShrU (LVar (t + 5)) (LBin LAnd (LBin LSub (LConst 150w) (LVar (t + 6))) (LConst 31w)))))
              (LSet (t + 5) (LBin LShl (LVar (t + 5)) (LBin LAnd (LBin LSub (LVar (t + 6)) (LConst 150w)) (LConst 31w))))) s)) th2 =
     lblk env s th3`
    by (gen_tac >> qunabbrev_tac `th3` >> Cases_on `e < 150`
        >- (`(if e < 119 then 0w else (n2w m : word32) >>> w2n ((150w - n2w e) && 31w : word32)) = n2w v`
              by (qunabbrev_tac `v` >> Cases_on `e < 119` >> asm_rewrite_tac[] >> `119 <= e` by decide_tac >> res_tac) >>
            asm_simp_tac std_ss (lblk_def :: mask31 :: set_thms))
        >> `(n2w m : word32) << w2n ((n2w e - 150w) && 31w : word32) = n2w v` by res_tac >> pop_assum (assume_tac o REWRITE_RULE [wn_shl]) >>
        asm_simp_tac std_ss (lblk_def :: mask31 :: set_thms)) >>
  `th3.vars (t + 3) = (x && 0x80000000w) /\ th3.vars (t + 4) = b2w (158 < e) /\ th3.vars (t + 5) = n2w v` by (qunabbrev_tac `th3` >> ex_tac []) >>
  `(0x80000000w <=+ (n2w v : word32)) = (2147483648 <= v)` by (irule (cj 2 wn_lo) >> conj_tac >- decide_tac >> acc) >>
  `(190 <= e \/ 2147483648 <= tval m e) = (158 < e \/ 2147483648 <= v)`
    by (Cases_on `158 < e` >- (`4294967296 <= tval m e` by res_tac >> `2147483648 <= tval m e` by decide_tac >> asm_rewrite_tac[]) >>
        `~(190 <= e) /\ v = tval m e` by (conj_tac >- decide_tac >> res_tac) >> asm_rewrite_tac[]) >>
  `(190 <= e \/ 4294967296 <= tval m e) = (158 < e)`
    by (Cases_on `158 < e` >- (`4294967296 <= tval m e` by res_tac >> asm_rewrite_tac[]) >>
        `~(190 <= e) /\ v = tval m e` by (conj_tac >- decide_tac >> res_tac) >> asm_rewrite_tac[] >> decide_tac) >>
  `~(158 < e) ==> n2w (tval m e) = n2w v : word32` by (strip_tac >> `v = tval m e` by res_tac >> asm_rewrite_tac[]) >>
  `!c a b th. lblk env (LIf c a b) th = case leval env th c of NONE => NONE | SOME u => if u <> 0w then lblk env a th else lblk env b th`
    by rewrite_tac[lblk_def] >>
  `!rest. lblk env (LIf (infq (t + 5)) (LSet t (LConst 0w)) (LSeq (unfin (t + 5) (t + 6)) rest)) th0 = lblk env rest th2`
    by (gen_tac >> pop_assum (fn th => rewrite_tac[th]) >> asm_simp_tac std_ss [infq_def, leval_def, lbin_def, b2w_ne0, pairTheory.pair_case_thm,
          optionTheory.option_case_def] >> irule lblk_seq >> acc) >>
  qpat_x_assum `!rest. _` (fn th => rewrite_tac[th]) >>
  qpat_x_assum `~(0x7F800000w <+ _)` (fn th => rewrite_tac[th]) >>
  qpat_x_assum `!s. lblk _ _ th2 = _` (fn th => rewrite_tac[th]) >>
  qpat_x_assum `_ = (158 < e \/ _)` (fn th => rewrite_tac[th]) >> qpat_x_assum `_ = (158 < e)` (fn th => rewrite_tac[th]) >>
  qpat_x_assum `th3.vars (t + 3) = _` (mp_tac o REWRITE_RULE [cj 2 sign_word]) >> qpat_x_assum `th3.vars (t + 4) = _` mp_tac >> qpat_x_assum `th3.vars (t + 5) = _` mp_tac >>
  qpat_x_assum `_ = (2147483648 <= v)` mp_tac >> qpat_x_assum `~(158 < e) ==> n2w _ = _` mp_tac >>
  rpt (pop_assum kall_tac) >> rpt strip_tac >>
  Cases_on `uns` >> Cases_on `word_msb x` >> Cases_on `158 < e` >> Cases_on `2147483648 <= v` >> fs[] >>
  asm_simp_tac std_ss [lblk_def, leval_def, lbin_def, setvar_vars, APPLY_UPDATE_THM, b2w_ne0, sign_word, b2w_or, WORD_SUB_LZERO,
    pairTheory.pair_case_thm, optionTheory.option_case_def] >>
  fs[b2w_def, setvar_vars, APPLY_UPDATE_THM]
QED

(* ---- Comparisons and signs ---- *)

Theorem key_w2i:
  w2i (if word_msb x then 0w - (x && 0x7FFFFFFFw) else (x && 0x7FFFFFFFw)) = fkey x
Proof
  `mag x < 2147483648` by (strip_assume_tac frac_lt >> rewrite_tac[mag_def] >> CONV_TAC pow_conv >> decide_tac) >>
  `(x && 0x7FFFFFFFw) = n2w (mag x)` by (rewrite_tac[mag_word, mag_def] >> CONV_TAC pow_conv >> REFL_TAC) >>
  asm_rewrite_tac[fkey_def, WORD_SUB_LZERO] >> qabbrev_tac `g = mag x` >>
  `w2i (n2w g : word32) = &g` by (irule integer_wordTheory.w2i_n2w_pos >> simp[]) >>
  Cases_on `word_msb x` >> asm_rewrite_tac[] >>
  `(n2w g : word32) <> INT_MINw` by (rewrite_tac[EVAL ``INT_MINw : word32``] >> simp[]) >>
  asm_simp_tac std_ss [integer_wordTheory.w2i_neg]
QED

Theorem fcmp_run:
  th.vars (t + 1) = x /\ th.vars (t + 2) = y /\ (op = LEq \/ op = LLtS \/ op = LLeS) ==>
  ?th1. lblk env (fcmp_b op t) th = SOME th1 /\
        th1.vars t = b2w (case op of LEq => fp32_equal x y | LLtS => fp32_lessThan x y | _ => fp32_lessEqual x y)
Proof
  strip_tac >>
  qabbrev_tac `kx = if word_msb x then 0w - (x && 0x7FFFFFFFw) else (x && 0x7FFFFFFFw)` >>
  qabbrev_tac `ky = if word_msb y then 0w - (y && 0x7FFFFFFFw) else (y && 0x7FFFFFFFw)` >>
  `w2i kx = fkey x /\ w2i ky = fkey y` by (qunabbrev_tac `kx` >> qunabbrev_tac `ky` >> rewrite_tac[key_w2i]) >>
  `(0x7F800000w <+ (x && 0x7FFFFFFFw) \/ 0x7F800000w <+ (y && 0x7FFFFFFFw)) = (fp32_isNan x \/ fp32_isNan y)` by rewrite_tac[nan_mag] >>
  asm_simp_tac std_ss (set_thms @ [fcmp_b_def, lblk_def, key_def, infq_def, sign_word, sgn_sel, b2w_or]) >>
  strip_assume_tac fcmp_correct >>
  (Cases_on `fp32_isNan x \/ fp32_isNan y`
   >- (`~fp32_equal x y /\ ~fp32_lessThan x y /\ ~fp32_lessEqual x y` by metis_tac[] >> asm_simp_tac (srw_ss()) [b2w_def])) >>
  `~fp32_isNan x /\ ~fp32_isNan y` by metis_tac[] >> res_tac >>
  asm_simp_tac (srw_ss()) [integer_wordTheory.WORD_LTi, integer_wordTheory.WORD_LEi] >>
  rpt (qpat_x_assum `w2i _ = _` (fn th => rewrite_tac[GSYM th])) >> rewrite_tac[integer_wordTheory.w2i_11]
QED

Theorem fsgn_bits:
  fp32_negate x = x ?? 0x80000000w /\ fp32_abs x = x && 0x7FFFFFFFw
Proof
  simp[fp32_negate_def, fp32_abs_def, fp32_to_float_def, float_to_fp32_def, binary_ieeeTheory.float_negate_def,
       binary_ieeeTheory.float_abs_def] >> BBLAST_TAC
QED

Theorem fsgn_run:
  th.vars (t + 1) = x /\ (op = LXor \/ op = LAnd) ==>
  ?th1. lblk env (fsgn_b op w t) th = SOME th1 /\ th1.vars t = canon32 (if op = LXor then x ?? w else (x && w))
Proof
  strip_tac >> asm_simp_tac (srw_ss()) [fsgn_b_def, lblk_def, leval_def, lbin_def, setvar_vars, APPLY_UPDATE_THM, b2w_ne0, canon32_def, nan_mag]
QED

(* ---- The operations ---- *)

Theorem soft_un_correct:
  soft_un op = SOME blk /\ th.vars (t + 1) = x ==> ?th1. lblk env (blk t) th = SOME th1 /\ th1.vars t = unop op x
Proof
  Cases_on `op` >> rw[soft_un_def] >> rewrite_tac[unop_def]
  >- (inst_tac [`op` |-> `LXor`, `w` |-> `0x80000000w`, `x` |-> `th.vars (t + 1)`] fsgn_run >> simp[fsgn_bits])
  >- (inst_tac [`op` |-> `LAnd`, `w` |-> `0x7FFFFFFFw`, `x` |-> `th.vars (t + 1)`] fsgn_run >> simp[fsgn_bits])
  >- (rewrite_tac[GSYM fsqrt_correct] >> irule fsqrt_run >> REFL_TAC)
  >- (rewrite_tac[GSYM (cj 1 ftoi_correct)] >> irule ftoi_run >> REFL_TAC)
  >- (rewrite_tac[GSYM (cj 2 ftoi_correct)] >> irule ftoi_run >> REFL_TAC)
  >- (rewrite_tac[GSYM (cj 1 itof_correct)] >> irule itof_run >> REFL_TAC)
  >> rewrite_tac[GSYM (cj 2 itof_correct)] >> irule itof_run >> REFL_TAC
QED

(* ---- The guarded instructions ---- *)

Theorem fexp_w[local]:
  fexp x = w2n ((x >>> 23) && 255w : word32)
Proof
  rewrite_tac[fexp_def, w2n_lsr] >> `255w : word32 = n2w (2 ** 8 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  `x >>> 23 = n2w (w2n x DIV 2 ** 23) : word32` by rewrite_tac[GSYM w2n_lsr, n2w_w2n] >> pop_assum SUBST1_TAC >>
  rewrite_tac[WORD_AND_EXP_SUB1] >> simp[] >> `w2n x DIV 8388608 MOD 256 < 256` by simp[] >> decide_tac
QED

Theorem erng_bits[local]:
  (((x >>> 23) && 255w) - 25w <+ 228w : word32 <=> 25 <= fexp x /\ fexp x < 253) /\
  (((x >>> 23) && 255w) - 64w <+ 126w : word32 <=> 64 <= fexp x /\ fexp x < 190)
Proof
  rewrite_tac[fexp_w] >>
  `!f : word32. (f - 25w <+ 228w <=> 25w <=+ f /\ f <+ 253w) /\ (f - 64w <+ 126w <=> 64w <=+ f /\ f <+ 190w)` by BBLAST_TAC >>
  asm_rewrite_tac[WORD_LS, WORD_LO] >> simp[]
QED

Theorem b2w_and[local]:
  (b2w p && b2w q : word32) = b2w (p /\ q)
Proof
  Cases_on `p` >> Cases_on `q` >> EVAL_TAC
QED

Theorem erng_eval[local]:
  leval env th (erng a 25w 228w) = SOME (b2w (25 <= fexp (th.vars a) /\ fexp (th.vars a) < 253)) /\
  leval env th (erng a 64w 126w) = SOME (b2w (64 <= fexp (th.vars a) /\ fexp (th.vars a) < 190))
Proof
  rewrite_tac[erng_def, leval_def] >>
  simp_tac (std_ss ++ numSimps.REDUCE_ss) [lbin_def, EVAL ``w2n (23w : word32)``, pairTheory.pair_case_thm, optionTheory.option_case_def] >>
  rewrite_tac[erng_bits]
QED

Theorem hadd_run:
  th.vars (t + 1) = x /\ th.vars (t + 2) = y ==> ?th1. lblk env (hadd_b t) th = SOME th1 /\ th1.vars t = fadd_w x y
Proof
  strip_tac >> Cases_on `hadd_ok x y`
  >- (`rte fp32_add x y = SOME (fadd_w x y)` by (drule rte_add >> rewrite_tac[fadd_w_correct]) >>
      fs[hadd_ok_def] >> simp[hadd_b_def, lblk_def, leval_def, lbin_def, erng_eval, b2w_and, b2w_ne0, setvar_def]) >>
  `lblk env (hadd_b t) th = lblk env (fadd_b t) th` suffices_by (disch_then SUBST1_TAC >> irule fadd_run >> asm_rewrite_tac[]) >>
  fs[hadd_ok_def] >> simp[hadd_b_def, lblk_def, leval_def, lbin_def, erng_eval, b2w_and, b2w_ne0]
QED

Theorem hsub_run:
  th.vars (t + 1) = x /\ th.vars (t + 2) = y ==>
  ?th1. lblk env (hsub_b t) th = SOME th1 /\ th1.vars t = fadd_w x (y ?? 0x80000000w)
Proof
  strip_tac >> Cases_on `hsub_ok x y`
  >- (`rte fp32_sub x y = SOME (fadd_w x (y ?? 0x80000000w))` by (drule rte_sub >> rewrite_tac[fsub_add, fadd_w_correct]) >>
      fs[hsub_ok_def] >> simp[hsub_b_def, lblk_def, leval_def, lbin_def, erng_eval, b2w_and, b2w_ne0, setvar_def]) >>
  `lblk env (hsub_b t) th = lblk env (fsub_b t) th` suffices_by (disch_then SUBST1_TAC >> irule fsub_run >> asm_rewrite_tac[]) >>
  fs[hsub_ok_def] >> simp[hsub_b_def, lblk_def, leval_def, lbin_def, erng_eval, b2w_and, b2w_ne0]
QED

Theorem hmul_run:
  th.vars (t + 1) = x /\ th.vars (t + 2) = y ==> ?th1. lblk env (hmul_b t) th = SOME th1 /\ th1.vars t = fmul_w x y
Proof
  strip_tac >> Cases_on `hmul_ok x y`
  >- (`rte fp32_mul x y = SOME (fmul_w x y)` by (drule rte_mul >> rewrite_tac[fmul_w_correct]) >>
      fs[hmul_ok_def] >> simp[hmul_b_def, lblk_def, leval_def, lbin_def, erng_eval, b2w_and, b2w_ne0, setvar_def]) >>
  `lblk env (hmul_b t) th = lblk env (fmul_b t) th` suffices_by (disch_then SUBST1_TAC >> irule fmul_run >> asm_rewrite_tac[]) >>
  fs[hmul_ok_def] >> simp[hmul_b_def, lblk_def, leval_def, lbin_def, erng_eval, b2w_and, b2w_ne0]
QED

Theorem soft_bin_correct:
  soft_bin hw op = SOME blk /\ th.vars (t + 1) = x /\ th.vars (t + 2) = y ==>
  ?th1. lblk env (blk t) th = SOME th1 /\ th1.vars t = binop op x y
Proof
  Cases_on `op` >> rw[soft_bin_def] >> rewrite_tac[binop_def] >>
  FIRST (map (fn tac => tac >> NO_TAC)
    [rewrite_tac[GSYM fadd_w_correct] >> irule hadd_run >> rewrite_tac[],
     rewrite_tac[GSYM fadd_w_correct] >> irule fadd_run >> rewrite_tac[],
     rewrite_tac[fsub_add, GSYM fadd_w_correct] >> irule hsub_run >> rewrite_tac[],
     rewrite_tac[fsub_add, GSYM fadd_w_correct] >> irule fsub_run >> rewrite_tac[],
     rewrite_tac[GSYM fmul_w_correct] >> irule hmul_run >> rewrite_tac[],
     rewrite_tac[GSYM fmul_w_correct] >> irule fmul_run >> rewrite_tac[],
     rewrite_tac[GSYM fdiv_w_correct] >> irule fdiv_run >> rewrite_tac[],
     inst_tac [`op` |-> `LEq`, `x` |-> `th.vars (t + 1)`, `y` |-> `th.vars (t + 2)`] fcmp_run >> simp[],
     inst_tac [`op` |-> `LLtS`, `x` |-> `th.vars (t + 1)`, `y` |-> `th.vars (t + 2)`] fcmp_run >> simp[],
     inst_tac [`op` |-> `LLeS`, `x` |-> `th.vars (t + 1)`, `y` |-> `th.vars (t + 2)`] fcmp_run >> simp[]])
QED

(* ---- What the blocks set ---- *)

Theorem within_roots:
  !n. within lo hi (roots n t s) <=> (n = 0 \/ within lo hi (root t)) /\ within lo hi s
Proof
  Induct >> rw[roots_def, within_def] >> metis_tac[]
QED

Theorem within_mono:
  !s lo hi lo' hi'. within lo hi s /\ lo' <= lo /\ hi <= hi' ==> within lo' hi' s
Proof
  Induct >> rw[within_def] >> res_tac >> fs[]
QED

val within_thms = [within_def, within_roots, hadd_b_def, hsub_b_def, hmul_b_def, fsgn_b_def, fsqrt_b_def, ftoi_b_def, itof_b_def, fadd_b_def, fsub_b_def, fmul_b_def, fdiv_b_def,
                   fcmp_b_def, rnd_b_def, mags_def, mulm_def, divm_def, digit_def, sqrtm_def, root_def, addm_def, unpack_def, unfin_def,
                   norm_def, nst_def];

Theorem soft_within:
  (soft_un op = SOME blk ==> within t (t + 11) (blk t)) /\ (soft_bin hw bop = SOME blk ==> within t (t + 11) (blk t))
Proof
  conj_tac >- (Cases_on `op` >> rw[soft_un_def] >> simp within_thms) >>
  Cases_on `bop` >> rw[soft_bin_def] >> simp within_thms
QED
