(* Backend T, NTL to Thumb (docs/design/translator-thumb.md): where the VM's registers live, the Thumb code of NMov and of the integer
   NAlu operations, and the lemmas their proofs share (thumbArith, thumbCmp, thumbShift; thumbLowerLib runs the code).

   The VM's sixteen 64-bit registers live in memory, in a register file at r7: register j's low word at r7 + 8j, its high word at
   r7 + 8j + 4. An operation loads its operands into r0:r1 and r2:r3, works on them with r4 and r5 as scratch, and stores r0:r1 to its
   target. The lemmas are about tsem's abstract state (thumbStep), and truns_correct takes them to the model. *)
Theory thumbLower
Ancestors
  machine ntl thumbStep
Libs
  wordsLib blastLib dep_rewrite

(* ---- Where the VM's registers live ---- *)

Definition thumb_regs_def:
  thumb_regs (s : state) ts <=>
    !j. j < 16 ==> mword ts.mem (ts.r 7w + n2w (8 * j)) = (31 >< 0) (s.regs j) /\
                   mword ts.mem (ts.r 7w + n2w (8 * j + 4)) = (63 >< 32) (s.regs j)
End

Definition code_at_def:
  code_at m a [] = T /\
  code_at m a (i :: is) = (half_at m a (tenc i) /\ code_at m (a + 2w) is)
End

(* The register file, 128 bytes at rf, and an operation's code, at most 512 bytes at pc, have no byte in common. *)
Definition apart_def:
  apart (rf : word32) (pc : word32) <=> !x y. x < 128 /\ y < 512 ==> rf + n2w x <> pc + n2w y
End

(* ---- Words in memory ---- *)

Theorem add_ne[local]:
  !a : word32. a + 1w <> a /\ a + 2w <> a /\ a + 3w <> a /\ a + 2w <> a + 1w /\ a + 3w <> a + 1w /\ a + 3w <> a + 2w
Proof
  BBLAST_TAC
QED

Theorem mword_write_same:
  mword (write_word m a v) a = v
Proof
  rw [mword_def, write_word_def, combinTheory.APPLY_UPDATE_THM, add_ne, GSYM add_ne] >> BBLAST_TAC
QED

Theorem addr_eq[local]:
  x < 2 ** 32 /\ y < 2 ** 32 ==> ((rf : word32) + n2w x = rf + n2w y <=> x = y)
Proof
  rw [wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11]
QED

Theorem addr_norm:
  (rf : 'a word) + n2w x + n2w k = rf + n2w (x + k)
Proof
  rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]
QED

(* Two words of the register file, at different offsets that are multiples of 4. *)
Theorem mword_write_other:
  x < 128 /\ y < 128 /\ x MOD 4 = 0 /\ y MOD 4 = 0 /\ x <> y ==>
  mword (write_word m (rf + n2w x) v) (rf + n2w y) = mword m (rf + n2w y)
Proof
  strip_tac >>
  simp_tac std_ss [mword_def, write_word_def, combinTheory.APPLY_UPDATE_THM] >>
  rewrite_tac [addr_norm, wordsTheory.WORD_EQ_ADD_LCANCEL] >>
  `!a b. a < 2 ** 32 /\ b < 2 ** 32 ==> ((n2w a : word32) = n2w b <=> a = b)` by simp [wordsTheory.n2w_11] >>
  `x < 2 ** 32 /\ y < 2 ** 32 /\ x + 1 < 2 ** 32 /\ y + 1 < 2 ** 32 /\ x + 2 < 2 ** 32 /\ y + 2 < 2 ** 32 /\
   x + 3 < 2 ** 32 /\ y + 3 < 2 ** 32` by simp [] >>
  `x + 3 <> y + 3 /\ x + 3 <> y + 2 /\ x + 3 <> y + 1 /\ x + 3 <> y /\ x + 2 <> y + 3 /\ x + 2 <> y + 2 /\ x + 2 <> y + 1 /\
   x + 2 <> y /\ x + 1 <> y + 3 /\ x + 1 <> y + 2 /\ x + 1 <> y + 1 /\ x + 1 <> y /\ x <> y + 3 /\ x <> y + 2 /\ x <> y + 1`
    by intLib.ARITH_TAC >>
  asm_simp_tac std_ss []
QED

(* A write to the register file leaves the code where it was. *)
Theorem half_write:
  apart rf pc /\ x + 4 <= 128 /\ y + 2 <= 512 ==>
  (half_at (write_word m (rf + n2w x) v) (pc + n2w y) h <=> half_at m (pc + n2w y) h)
Proof
  strip_tac >>
  `!i j. i < 4 /\ j < 2 ==> rf + n2w (x + i) <> pc + n2w (y + j)` by (rpt strip_tac >> fs [apart_def] >>
        first_x_assum (qspecl_then [`x + i`, `y + j`] mp_tac) >> simp []) >>
  pop_assum (fn th => assume_tac (SIMP_RULE (srw_ss()) [] (LIST_CONJ
    (map (fn (i, j) => Q.SPECL [i, j] th) [(`0`,`0`),(`0`,`1`),(`1`,`0`),(`1`,`1`),(`2`,`0`),(`2`,`1`),(`3`,`0`),(`3`,`1`)])))) >>
  fs [half_at_def, write_word_def, combinTheory.APPLY_UPDATE_THM, addr_norm]
QED

(* The offsets of VM register j's two words, as ldr and str encode them. *)
Theorem reg_off:
  j < 16 ==> ((w2w (n2w (2 * j) : word5) : word32) << 2) = n2w (8 * j) /\
             ((w2w (n2w (2 * j + 1) : word5) : word32) << 2) = n2w (8 * j + 4)
Proof
  strip_tac >> `2 * j < 32 /\ 2 * j + 1 < 32` by decide_tac >>
  simp [wordsTheory.w2w_def, wordsTheory.w2n_n2w, wordsTheory.word_lsl_n2w] >>
  simp [wordsTheory.n2w_11]
QED

Theorem reg_aligned:
  aligned 2 (rf : word32) /\ j < 16 ==> aligned 2 (rf + n2w (8 * j)) /\ aligned 2 (rf + n2w (8 * j + 4))
Proof
  strip_tac >>
  `aligned 2 (n2w (8 * j) : word32) /\ aligned 2 (n2w (8 * j + 4) : word32)`
    by (`8 * j = 4 * (2 * j) /\ 8 * j + 4 = 4 * (2 * j + 1)` by decide_tac >> asm_rewrite_tac [] >>
        rewrite_tac [GSYM wordsTheory.word_mul_n2w] >> `(n2w 4 : word32) = 1w << 2` by EVAL_TAC >> asm_rewrite_tac [] >>
        rewrite_tac [alignmentTheory.aligned_mul_shift_1]) >>
  asm_simp_tac std_ss [alignmentTheory.aligned_add_sub]
QED

(* ---- The carry ---- *)

Theorem awc_fst:
  FST (add_with_carry (x : 'a word, y, c)) = x + y + (if c then 1w else 0w)
Proof
  Cases_on `x` >> Cases_on `y` >> rw [wordsTheory.add_with_carry_def, wordsTheory.word_add_n2w]
QED

Theorem awc_carry:
  FST (SND (add_with_carry (x : 'a word, y, c))) = if c then x + y + 1w <=+ x else x + y <+ x
Proof
  Cases_on `x` >> Cases_on `y` >> Cases_on `c` >>
  simp_tac std_ss [wordsTheory.add_with_carry_def, LET_THM, wordsTheory.word_add_n2w, wordsTheory.WORD_LS, wordsTheory.WORD_LO,
                   wordsTheory.w2n_n2w] >>
  qabbrev_tac `d = dimword (:'a)` >> `0 < d` by simp [Abbr `d`] >> fs [] >>
  qmatch_goalsub_abbrev_tac `s MOD d` >>
  (Cases_on `s < d` >- (fs [Abbr `s`] >> decide_tac)) >>
  `s MOD d = s - d` by (irule arithmeticTheory.MOD_UNIQUE >> qexists_tac `1` >> fs [Abbr `s`] >> decide_tac) >>
  fs [Abbr `s`] >> decide_tac
QED


(* ---- The code ---- *)

Definition ld2_def:
  ld2 j lo hi = [TLdr lo 7w (n2w (2 * j)); TLdr hi 7w (n2w (2 * j + 1))]
End

Definition st2_def:
  st2 a = [TStr 0w 7w (n2w (2 * a)); TStr 1w 7w (n2w (2 * a + 1))]
End

(* x into r0:r1, y into r2:r3, ops, and r0:r1 out to register a. *)
Definition bin_def:
  bin a b c ops = ld2 b 0w 1w ++ ld2 c 2w 3w ++ ops ++ st2 a
End

(* After subs and sbcs, the carry is set unless x < y: r0 := 1 - carry, r1 := 0. *)
Definition ltu_ops_def:
  ltu_ops = [TSubs 0w 0w 2w; TSbcs 1w 3w; TMovI 0w 0w; TAdcs 0w 0w; TMovI 1w 1w; TEors 0w 1w; TMovI 1w 0w]
End

(* Shifts by n = y mod 64: a Thumb shift by 32 to 255 gives 0, so of the terms for n < 32 and for n >= 32, the one that does not
   apply is 0 by itself. r4 is 32 - n and r5 is n - 32, each taken by its low byte. *)
Definition shl_ops_def:
  shl_ops = [TMovI 4w 63w; TAnds 2w 4w; TLsls 1w 2w; TMovI 4w 32w; TSubs 5w 2w 4w; TSubs 4w 4w 2w;
             TLslI 3w 0w 0w; TLsrs 3w 4w; TOrrs 1w 3w; TLslI 3w 0w 0w; TLsls 3w 5w; TOrrs 1w 3w; TLsls 0w 2w]
End

Definition shr_ops_def:
  shr_ops = [TMovI 4w 63w; TAnds 2w 4w; TLsrs 0w 2w; TMovI 4w 32w; TSubs 5w 2w 4w; TSubs 4w 4w 2w;
             TLslI 3w 1w 0w; TLsls 3w 4w; TOrrs 0w 3w; TLslI 3w 1w 0w; TLsrs 3w 5w; TOrrs 0w 3w; TLsrs 1w 2w]
End

(* Arithmetic shift right by n = y mod 64. An asrs by 32 to 255 gives the sign, not 0, so the term for n >= 32, hi >> (n - 32), is
   masked by ~((n - 32) >> 31), which is 0 when n < 32. *)
Definition sra_ops_def:
  sra_ops = [TMovI 4w 63w; TAnds 2w 4w; TMovI 4w 32w; TSubs 5w 2w 4w; TSubs 4w 4w 2w;
             TLsrs 0w 2w; TLslI 3w 1w 0w; TLsls 3w 4w; TOrrs 0w 3w;
             TLslI 3w 1w 0w; TAsrs 3w 5w; TAsrI 5w 5w 31w; TMvns 5w 5w; TAnds 3w 5w; TOrrs 0w 3w;
             TAsrs 1w 2w]
End

(* The low 64 bits of x * y. muls gives the low 32 bits of a product, and ARMv6-M has no long multiply, so xl * yl is made from the
   16-bit halves: x1 = xl >>> 16, x0 = xl's low 16 bits, and the same for y. The high word adds yl * xh + xl * yh, y1 * x1, the
   middle sum y0 * x1 + x0 * y1 (with its carry) shifted by 16, and the carry out of the low word. *)
Definition mul_ops_def:
  mul_ops = [TMuls 1w 2w; TMuls 3w 0w; TAdds 1w 1w 3w;
             TLsrI 4w 0w 16w; TLsrI 5w 2w 16w;
             TLslI 3w 4w 0w; TMuls 3w 5w; TAdds 1w 1w 3w;
             TLslI 0w 0w 16w; TLsrI 0w 0w 16w; TLslI 2w 2w 16w; TLsrI 2w 2w 16w;
             TMuls 4w 2w; TMuls 5w 0w; TMuls 0w 2w;
             TAdds 4w 4w 5w; TMovI 5w 0w; TAdcs 5w 5w; TLslI 5w 5w 16w; TAdds 1w 1w 5w;
             TLslI 2w 4w 16w; TLsrI 4w 4w 16w; TAdds 0w 0w 2w; TAdcs 1w 4w]
End

(* The 64-bit product of r0 and r2, low word in r0, high word in r3, from the four products of their 16-bit halves; r1, r2 and r4
   are scratch, and r5, r6, r7 and r12 are left alone. *)
Definition umull_ops_def:
  umull_ops = [TLsrI 3w 0w 16w; TLsrI 4w 2w 16w; TLslI 1w 0w 16w; TLsrI 1w 1w 16w; TLslI 0w 2w 16w; TLsrI 0w 0w 16w;
               TLslI 2w 1w 0w; TMuls 2w 4w; TMuls 1w 0w; TMuls 0w 3w; TMuls 3w 4w;
               TAdds 0w 0w 2w; TMovI 4w 0w; TAdcs 4w 4w; TLslI 4w 4w 16w; TAdds 3w 3w 4w;
               TLsrI 4w 0w 16w; TAdds 3w 3w 4w; TLslI 0w 0w 16w; TAdds 0w 0w 1w; TMovI 4w 0w; TAdcs 3w 4w]
End

(* The high 64 bits of x * y (registers b and c), from the four 64-bit products of their 32-bit halves, each loaded from the register
   file when it is needed: xl * yl, of which only the high word C counts; xl * yh = Ah:Al; xh * yl = Bh:Bl; xh * yh = Dh:Dl. The
   result is D + Ah + Bh + the carries out of C + Al + Bl. r5 and r12 hold what is kept across a product: C; then C + Al and
   T = Ah + its carry (which does not overflow: Ah is at most 2^32 - 2); then T + Bh + the carry of C + Al + Bl, low word and
   carry. *)
Definition mulhu_ops_def:
  mulhu_ops b c =
    [TLdr 0w 7w (n2w (2 * b)); TLdr 2w 7w (n2w (2 * c))] ++ umull_ops ++ [TLslI 5w 3w 0w] ++
    [TLdr 0w 7w (n2w (2 * b)); TLdr 2w 7w (n2w (2 * c + 1))] ++ umull_ops ++
    [TAdds 0w 0w 5w; TMovI 4w 0w; TAdcs 3w 4w; TMovToR12 0w; TLslI 5w 3w 0w] ++
    [TLdr 0w 7w (n2w (2 * b + 1)); TLdr 2w 7w (n2w (2 * c))] ++ umull_ops ++
    [TMovFromR12 1w; TAdds 0w 0w 1w; TAdcs 3w 5w; TMovI 4w 0w; TAdcs 4w 4w; TLslI 5w 3w 0w; TMovToR12 4w] ++
    [TLdr 0w 7w (n2w (2 * b + 1)); TLdr 2w 7w (n2w (2 * c + 1))] ++ umull_ops ++
    [TAdds 0w 0w 5w; TMovFromR12 1w; TAdcs 1w 3w]
End

(* The checked addition, branch-free: x + y, unless x or y is the undefined word (2^63) or the sum overflows, which give 2^63.
   r12 holds whether x or y is 2^63 (each by the test of Eq: rsbs sets the carry when a word is 0) while the sum is made; the
   overflow is bit 31 of (xh ^ rh) && (yh ^ rh); with m = -(either), the result is r && ~m, with m's bit 31 in the high word. *)
Definition cadd_ops_def:
  cadd_ops = [TMovI 4w 1w; TLslI 4w 4w 31w;
              TLslI 5w 1w 0w; TEors 5w 4w; TOrrs 5w 0w; TRsbs 5w 5w; TMovI 5w 0w; TAdcs 5w 5w; TMovToR12 5w;
              TLslI 5w 3w 0w; TEors 5w 4w; TOrrs 5w 2w; TRsbs 5w 5w; TMovI 5w 0w; TAdcs 5w 5w;
              TMovFromR12 4w; TOrrs 5w 4w; TMovToR12 5w;
              TLslI 4w 1w 0w; TAdds 0w 0w 2w; TAdcs 1w 3w;
              TEors 4w 1w; TEors 3w 1w; TAnds 4w 3w; TLsrI 4w 4w 31w;
              TMovFromR12 5w; TOrrs 4w 5w; TRsbs 4w 4w;
              TMvns 5w 4w; TAnds 0w 5w; TAnds 1w 5w; TLslI 4w 4w 31w; TOrrs 1w 4w]
End

(* The checked subtraction: the same, with x - y and the overflow bit 31 of (xh ^ yh) && (xh ^ rh). *)
Definition csub_ops_def:
  csub_ops = [TMovI 4w 1w; TLslI 4w 4w 31w;
              TLslI 5w 1w 0w; TEors 5w 4w; TOrrs 5w 0w; TRsbs 5w 5w; TMovI 5w 0w; TAdcs 5w 5w; TMovToR12 5w;
              TLslI 5w 3w 0w; TEors 5w 4w; TOrrs 5w 2w; TRsbs 5w 5w; TMovI 5w 0w; TAdcs 5w 5w;
              TMovFromR12 4w; TOrrs 5w 4w; TMovToR12 5w;
              TLslI 4w 1w 0w; TSubs 0w 0w 2w; TSbcs 1w 3w;
              TEors 3w 4w; TEors 4w 1w; TAnds 4w 3w; TLsrI 4w 4w 31w;
              TMovFromR12 5w; TOrrs 4w 5w; TRsbs 4w 4w;
              TMvns 5w 4w; TAnds 0w 5w; TAnds 1w 5w; TLslI 4w 4w 31w; TOrrs 1w 4w]
End

(* NAlu Cmul, the checked product, as vm/arithScript.sml's cmul_spec: with H the unsigned high word (mulhu_ops), the signed one is
   H2 = H - (y if x < 0) - (x if y < 0), and the product fits unless H2 differs from the sign of the low word x * y. cmul_fix_ops
   makes H2 from H in r0:r1 and keeps in r12 whether H2 is 0 or -1 (bit 0 clear) and its sign (bit 31); mulc_ops makes x * y in
   r0:r1; cmul_end_ops tests r12 against it, and x and y against 2^63, and selects. *)
Definition cmul_fix_ops_def:
  cmul_fix_ops b c =
    ld2 c 2w 3w ++ [TLdr 4w 7w (n2w (2 * b + 1)); TAsrI 4w 4w 31w; TAnds 2w 4w; TAnds 3w 4w; TSubs 0w 0w 2w; TSbcs 1w 3w] ++
    ld2 b 2w 3w ++ [TLdr 4w 7w (n2w (2 * c + 1)); TAsrI 4w 4w 31w; TAnds 2w 4w; TAnds 3w 4w; TSubs 0w 0w 2w; TSbcs 1w 3w] ++
    [TAsrI 2w 1w 31w; TEors 0w 1w; TEors 2w 1w; TOrrs 0w 2w; TRsbs 2w 0w; TOrrs 0w 2w; TLsrI 0w 0w 31w;
     TLsrI 1w 1w 31w; TLslI 1w 1w 31w; TOrrs 0w 1w; TMovToR12 0w]
End

Definition mulc_ops_def:
  mulc_ops b c = ld2 b 0w 1w ++ ld2 c 2w 3w ++ mul_ops
End

Definition cmul_end_ops_def:
  cmul_end_ops b c =
    [TMovFromR12 2w; TEors 2w 1w; TLsrI 2w 2w 31w; TMovFromR12 3w; TLslI 3w 3w 31w; TLsrI 3w 3w 31w; TOrrs 2w 3w;
     TMovI 4w 1w; TLslI 4w 4w 31w;
     TLdr 3w 7w (n2w (2 * b + 1)); TEors 3w 4w; TLdr 5w 7w (n2w (2 * b)); TOrrs 3w 5w; TRsbs 5w 3w; TMovI 5w 0w; TAdcs 5w 5w;
     TOrrs 2w 5w;
     TLdr 3w 7w (n2w (2 * c + 1)); TEors 3w 4w; TLdr 5w 7w (n2w (2 * c)); TOrrs 3w 5w; TRsbs 5w 3w; TMovI 5w 0w; TAdcs 5w 5w;
     TOrrs 2w 5w;
     TRsbs 2w 2w; TMvns 3w 2w; TAnds 0w 3w; TAnds 1w 3w; TLslI 2w 2w 31w; TOrrs 1w 2w]
End

Definition cmul_ops_def:
  cmul_ops a b c = mulhu_ops b c ++ (cmul_fix_ops b c ++ (mulc_ops b c ++ (cmul_end_ops b c ++ st2 a)))
End

Definition mov_tcode_def:
  mov_tcode a b = ld2 b 0w 1w ++ st2 a
End

(* Sel a b c d, without a branch: r2 := all ones if register b is not 0, else 0 (rsbs sets the carry when its operand is 0, and
   sbcs r2, r2 is the carry less one); then each half of c and d is chosen by d ^ ((c ^ d) & r2). *)
Definition sel_tcode_def:
  sel_tcode a b c d =
    ld2 b 0w 1w ++ [TOrrs 0w 1w; TRsbs 2w 0w; TSbcs 2w 2w] ++ ld2 c 0w 1w ++ ld2 d 3w 4w ++
    [TEors 0w 3w; TAnds 0w 2w; TEors 0w 3w; TEors 1w 4w; TAnds 1w 2w; TEors 1w 4w] ++ st2 a
End

(* NAlu f a b c. *)
Definition alu_tcode_def:
  alu_tcode f a b c =
    case f of
    | Add => SOME (bin a b c [TAdds 0w 0w 2w; TAdcs 1w 3w])
    | Sub => SOME (bin a b c [TSubs 0w 0w 2w; TSbcs 1w 3w])
    | Mul => SOME (bin a b c mul_ops)
    | Mulhu => SOME (mulhu_ops b c ++ st2 a)
    | And => SOME (bin a b c [TAnds 0w 2w; TAnds 1w 3w])
    | Or => SOME (bin a b c [TOrrs 0w 2w; TOrrs 1w 3w])
    | Xor => SOME (bin a b c [TEors 0w 2w; TEors 1w 3w])
    | Ltu => SOME (bin a b c ltu_ops)
    | Slt => SOME (bin a b c ([TMovI 4w 1w; TLslI 4w 4w 31w; TEors 1w 4w; TEors 3w 4w] ++ ltu_ops))
    | Eq => SOME (bin a b c [TEors 0w 2w; TEors 1w 3w; TOrrs 0w 1w; TRsbs 1w 0w; TMovI 0w 0w; TAdcs 0w 0w; TMovI 1w 0w])
    | Shl => SOME (bin a b c shl_ops)
    | Shr => SOME (bin a b c shr_ops)
    | Sra => SOME (bin a b c sra_ops)
    | Cadd => SOME (bin a b c cadd_ops)
    | Csub => SOME (bin a b c csub_ops)
    | Cmul => SOME (cmul_ops a b c)
End

(* ---- The lemmas ---- *)

Theorem write_word_cong:
  m = m' /\ a = a' /\ v = v' ==> write_word m a v = write_word m' a' v'
Proof
  rw []
QED

Theorem write_away:
  (!k. k < 4 ==> x <> a + n2w k) ==> write_word m a v x = m x
Proof
  strip_tac >> first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >>
  first_assum (qspec_then `2` mp_tac) >> first_x_assum (qspec_then `3` mp_tac) >>
  rw [write_word_def, combinTheory.APPLY_UPDATE_THM]
QED

(* What an operation's stores change: two words of the register file. *)
Theorem st2_frame:
  a < 16 /\ write_word (write_word m (rf + n2w (8 * a)) v0) (rf + n2w (8 * a + 4)) v1 x <> m x ==>
  ?k. k < 128 /\ x = rf + n2w k
Proof
  rpt strip_tac >> CCONTR_TAC >> qpat_x_assum `_ <> _` mp_tac >> rewrite_tac [] >>
  DEP_REWRITE_TAC [write_away] >> rewrite_tac [addr_norm] >> rpt strip_tac >>
  qpat_x_assum `~(?k. _)` mp_tac >> simp_tac std_ss [] >>
  TRY (qexists_tac `8 * a + 4 + k` >> asm_simp_tac arith_ss [] >> NO_TAC) >>
  qexists_tac `8 * a + k` >> asm_simp_tac arith_ss []
QED

(* The registers after an operation's two stores: v at a, the rest as they were. *)
Theorem final_regs:
  a < 16 /\ thumb_regs s ts /\ (ts' : tstate).r 7w = ts.r 7w /\
  ts'.mem = write_word (write_word ts.mem (ts.r 7w + n2w (8 * a)) ((31 >< 0) v)) (ts.r 7w + n2w (8 * a + 4)) ((63 >< 32) v) ==>
  thumb_regs (set_r s a v) ts'
Proof
  simp_tac (std_ss ++ simpLib.type_ssfrag ``:state``) [thumb_regs_def, set_r_def, set_reg_def, combinTheory.APPLY_UPDATE_THM] >>
  rpt strip_tac >> asm_rewrite_tac [] >>
  `(8 * a) MOD 4 = 0 /\ (8 * a + 4) MOD 4 = 0 /\ (8 * j) MOD 4 = 0 /\ (8 * j + 4) MOD 4 = 0` by intLib.ARITH_TAC >>
  Cases_on `a = j` >> asm_simp_tac std_ss [] >>
  TRY (rewrite_tac [mword_write_same] >> NO_TAC) >>
  DEP_ONCE_REWRITE_TAC [mword_write_other] >> asm_simp_tac arith_ss [mword_write_same] >>
  DEP_ONCE_REWRITE_TAC [mword_write_other] >> asm_simp_tac arith_ss []
QED

(* The state an operation's code leaves: v in register a, the pc after the code, r6 and r7 as they were, and only the register file
   written. *)
Definition op_post_def:
  op_post (s : state) a v ts is <=>
    truns is ts /\ thumb_regs (set_r s a v) (trun is ts) /\
    (trun is ts).pc = ts.pc + n2w (2 * LENGTH is) /\ (trun is ts).r 6w = ts.r 6w /\ (trun is ts).r 7w = ts.r 7w /\
    !x. (trun is ts).mem x <> ts.mem x ==> ?k. k < 128 /\ x = ts.r 7w + n2w k
End

Definition op_pre_def:
  op_pre (s : state) ts is <=>
    thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ code_at ts.mem ts.pc is /\ apart (ts.r 7w) ts.pc
End

Theorem w2n_and63[local]:
  !y : word64. w2n (y && 63w) = w2n y MOD 64 /\ w2n (63w && y) = w2n y MOD 64
Proof
  Cases >> `63w : word64 = n2w (2 ** 6 - 1)` by simp [] >> pop_assum SUBST1_TAC >>
  conj_tac >| [ALL_TAC, once_rewrite_tac [wordsTheory.WORD_AND_COMM]] >> rewrite_tac [wordsTheory.WORD_AND_EXP_SUB1] >>
  simp [wordsTheory.w2n_n2w] >> `n MOD 64 < 64` by simp [] >> decide_tac
QED

Theorem shift_bv:
  (!x : word32 v : word8. x << w2n v = x <<~ w2w v) /\ (!x : word32 v : word8. x >>> w2n v = x >>>~ w2w v) /\
  (!x : word32 v : word8. x >> w2n v = x >>~ w2w v) /\
  (!x y : word64. x << (w2n y MOD 64) = x <<~ (y && 63w)) /\ (!x y : word64. x >>> (w2n y MOD 64) = x >>>~ (y && 63w)) /\
  (!x y : word64. x >> (w2n y MOD 64) = x >>~ (y && 63w))
Proof
  rw [wordsTheory.word_lsl_bv_def, wordsTheory.word_lsr_bv_def, wordsTheory.word_asr_bv_def, wordsTheory.w2n_w2w, w2n_and63]
QED

Theorem write2_cong:
  v0 = v0' /\ v1 = v1' ==> write_word (write_word m a0 v0) a1 v1 = write_word (write_word m a0 v0') a1 v1'
Proof
  rw []
QED

Theorem code_at_append:
  !l1 l2 m a. code_at m a (l1 ++ l2) <=> code_at m a l1 /\ code_at m (a + n2w (2 * LENGTH l1)) l2
Proof
  Induct >> rw [code_at_def, addr_norm, arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB] >>
  simp_tac std_ss [arithmeticTheory.ADD_COMM, CONJ_ASSOC]
QED

(* The register file is read through r7 and memory alone. *)
Theorem thumb_regs_cong:
  (t' : tstate).mem = t.mem /\ t'.r 7w = t.r 7w ==> (thumb_regs s t' <=> thumb_regs s t)
Proof
  rw [thumb_regs_def]
QED
