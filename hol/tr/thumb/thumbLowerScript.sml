(* Backend T, NTL to Thumb (docs/design/translator-thumb.md): where the VM's registers live, the Thumb code of NMov and of the integer
   NAlu operations, and their lemmas.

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

(* The register file, 128 bytes at rf, and an operation's code, at most 256 bytes at pc, have no byte in common. *)
Definition apart_def:
  apart (rf : word32) (pc : word32) <=> !x y. x < 128 /\ y < 256 ==> rf + n2w x <> pc + n2w y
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

Theorem addr_norm[local]:
  (rf : word32) + n2w x + n2w k = rf + n2w (x + k)
Proof
  rw [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]
QED

(* Two words of the register file, at different offsets that are multiples of 4. *)
Theorem mword_write_other:
  x < 128 /\ y < 128 /\ x MOD 4 = 0 /\ y MOD 4 = 0 /\ x <> y ==>
  mword (write_word m (rf + n2w x) v) (rf + n2w y) = mword m (rf + n2w y)
Proof
  strip_tac >>
  `!i j. i < 4 /\ j < 4 ==> rf + n2w x + n2w i <> rf + n2w y + n2w j`
    by (rpt strip_tac >> fs [addr_norm] >> pop_assum mp_tac >> simp [addr_eq] >> intLib.ARITH_TAC) >>
  `!j. j < 4 ==> rf + n2w x <> rf + n2w y + n2w j /\ rf + n2w x + n2w j <> rf + n2w y`
    by (rpt strip_tac >> fs [addr_norm] >> pop_assum mp_tac >> simp [addr_eq] >> intLib.ARITH_TAC) >>
  `rf + n2w x <> rf + n2w y` by simp [addr_eq] >>
  fs [mword_def, write_word_def, combinTheory.APPLY_UPDATE_THM] >>
  rpt (qpat_x_assum `!i j. _` (fn th => assume_tac (SIMP_RULE (srw_ss()) [] (LIST_CONJ
         (map (fn (i, j) => Q.SPECL [i, j] th) [(`1`,`1`),(`1`,`2`),(`1`,`3`),(`2`,`1`),(`2`,`2`),(`2`,`3`),(`3`,`1`),(`3`,`2`),(`3`,`3`)]))))) >>
  rpt (qpat_x_assum `!j. _` (fn th => assume_tac (SIMP_RULE (srw_ss()) [] (LIST_CONJ (map (fn j => Q.SPEC j th) [`1`, `2`, `3`]))))) >>
  rw []
QED

(* A write to the register file leaves the code where it was. *)
Theorem half_write:
  apart rf pc /\ x + 4 <= 128 /\ y + 2 <= 256 ==>
  (half_at (write_word m (rf + n2w x) v) (pc + n2w y) h <=> half_at m (pc + n2w y) h)
Proof
  strip_tac >>
  `!i j. i < 4 /\ j < 2 ==> rf + n2w (x + i) <> pc + n2w (y + j)` by (rpt strip_tac >> fs [apart_def]) >>
  pop_assum (fn th => assume_tac (SIMP_RULE (srw_ss()) [] (LIST_CONJ
    (map (fn (i, j) => Q.SPECL [i, j] th) [(`0`,`0`),(`0`,`1`),(`1`,`0`),(`1`,`1`),(`2`,`0`),(`2`,`1`),(`3`,`0`),(`3`,`1`)])))) >>
  fs [half_at_def, write_word_def, combinTheory.APPLY_UPDATE_THM, addr_norm]
QED

(* The offsets of VM register j's two words, as ldr and str encode them. *)
Theorem reg_off:
  j < 16 ==> (w2w (n2w (2 * j) : word5) << 2 : word32) = n2w (8 * j) /\
             (w2w (n2w (2 * j + 1) : word5) << 2 : word32) = n2w (8 * j + 4)
Proof
  strip_tac >> `2 * j < 32 /\ 2 * j + 1 < 32` by decide_tac >>
  simp [wordsTheory.w2w_def, wordsTheory.w2n_n2w, wordsTheory.word_lsl_n2w] >>
  simp [wordsTheory.n2w_11]
QED

Theorem reg_aligned:
  aligned 2 (rf : word32) /\ j < 16 ==> aligned 2 (rf + n2w (8 * j)) /\ aligned 2 (rf + n2w (8 * j + 4))
Proof
  strip_tac >> `8 * j < 128 /\ 8 * j + 4 < 128` by decide_tac >>
  `aligned 2 (n2w (8 * j) : word32) /\ aligned 2 (n2w (8 * j + 4) : word32)`
    by (simp [alignmentTheory.aligned_def, alignmentTheory.align_w2n] >>
        `8 * j = 4 * (2 * j) /\ 8 * j + 4 = 4 * (2 * j + 1)` by decide_tac >>
        asm_rewrite_tac [] >> simp [arithmeticTheory.MULT_DIV, arithmeticTheory.MULT_COMM]) >>
  metis_tac [alignmentTheory.aligned_add_sub_123, alignmentTheory.aligned_add_sub]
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
  Cases_on `x` >> Cases_on `y` >>
  rw [wordsTheory.add_with_carry_def, wordsTheory.word_add_n2w, wordsTheory.word_ls_n2w, wordsTheory.word_lo_n2w,
      wordsTheory.w2n_n2w] >>
  qabbrev_tac `d = dimword (:'a)` >> `0 < d` by simp [Abbr `d`] >>
  (Cases_on `n + n' + 1 < d` ORELSE Cases_on `n + n' < d`) >> fs [] >>
  TRY (`(n + n' + 1) MOD d = n + n' + 1 - d` by (irule arithmeticTheory.MOD_UNIQUE >> qexists_tac `1` >> decide_tac)) >>
  TRY (`(n + n') MOD d = n + n' - d` by (irule arithmeticTheory.MOD_UNIQUE >> qexists_tac `1` >> decide_tac)) >>
  fs [] >> decide_tac
QED

val awc_rws = [awc_fst, awc_carry, pairTheory.FST, pairTheory.SND];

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

Definition mov_tcode_def:
  mov_tcode a b = ld2 b 0w 1w ++ st2 a
End

(* NAlu f a b c. The multiplications and the checked operations come later. *)
Definition alu_tcode_def:
  alu_tcode f a b c =
    case f of
    | Add => SOME (bin a b c [TAdds 0w 0w 2w; TAdcs 1w 3w])
    | Sub => SOME (bin a b c [TSubs 0w 0w 2w; TSbcs 1w 3w])
    | And => SOME (bin a b c [TAnds 0w 2w; TAnds 1w 3w])
    | Or => SOME (bin a b c [TOrrs 0w 2w; TOrrs 1w 3w])
    | Xor => SOME (bin a b c [TEors 0w 2w; TEors 1w 3w])
    | Ltu => SOME (bin a b c ltu_ops)
    | Slt => SOME (bin a b c ([TMovI 4w 1w; TLslI 4w 4w 31w; TEors 1w 4w; TEors 3w 4w] ++ ltu_ops))
    | Eq => SOME (bin a b c [TEors 0w 2w; TEors 1w 3w; TOrrs 0w 1w; TRsbs 1w 0w; TMovI 0w 0w; TAdcs 0w 0w; TMovI 1w 0w])
    | Shl => SOME (bin a b c shl_ops)
    | Shr => SOME (bin a b c shr_ops)
    | _ => NONE
End

(* ---- The 64-bit results from 32-bit halves ---- *)

Theorem add_halves[local]:
  !x y : word64.
    (31 >< 0) x + (31 >< 0) y + 0w = (31 >< 0) (x + y) : word32 /\
    (63 >< 32) x + (63 >< 32) y + (if (31 >< 0) x + (31 >< 0) y <+ ((31 >< 0) x : word32) then 1w else 0w) =
      (63 >< 32) (x + y) : word32
Proof
  BBLAST_TAC
QED

Theorem sub_halves[local]:
  !x y : word64.
    (31 >< 0) x + ~(31 >< 0) y + 1w = (31 >< 0) (x - y) : word32 /\
    (63 >< 32) x + ~(63 >< 32) y +
      (if (31 >< 0) x + ~(31 >< 0) y + 1w <=+ ((31 >< 0) x : word32) then 1w else 0w) = (63 >< 32) (x - y) : word32
Proof
  BBLAST_TAC
QED

Theorem ltu_halves[local]:
  !x y : word64.
    (if (63 >< 32) x + ~((63 >< 32) y) + (if (31 >< 0) x + ~(31 >< 0) y + 1w <=+ ((31 >< 0) x : word32) then 1w else 0w) +
        1w <=+ ((63 >< 32) x : word32) /\
        (31 >< 0) x + ~(31 >< 0) y + 1w <=+ ((31 >< 0) x : word32)
     then T else F) = (y <=+ x)
Proof
  BBLAST_TAC
QED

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
  rw [] >> CCONTR_TAC >> fs [] >> qpat_x_assum `_ <> _` mp_tac >> simp [] >>
  DEP_REWRITE_TAC [write_away] >> rw [addr_norm] >> first_x_assum irule >> decide_tac
QED

(* The registers after an operation's two stores: v at a, the rest as they were. *)
Theorem final_regs:
  a < 16 /\ thumb_regs s ts /\ (ts' : tstate).r 7w = ts.r 7w /\
  ts'.mem = write_word (write_word ts.mem (ts.r 7w + n2w (8 * a)) ((31 >< 0) v)) (ts.r 7w + n2w (8 * a + 4)) ((63 >< 32) v) ==>
  thumb_regs (set_r s a v) ts'
Proof
  rw [thumb_regs_def, set_r_def, set_reg_def, combinTheory.APPLY_UPDATE_THM] >>
  DEP_REWRITE_TAC [mword_write_other] >> rw [mword_write_same] >> TRY intLib.ARITH_TAC >>
  fs [thumb_regs_def]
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

Theorem shift_bv[local]:
  (!x : word32 v : word8. x << w2n v = x <<~ w2w v) /\ (!x : word32 v : word8. x >>> w2n v = x >>>~ w2w v) /\
  (!x : word32 v : word8. x >> w2n v = x >>~ w2w v) /\
  (!x y : word64. x << (w2n y MOD 64) = x <<~ (y && 63w)) /\ (!x y : word64. x >>> (w2n y MOD 64) = x >>>~ (y && 63w)) /\
  (!x y : word64. x >> (w2n y MOD 64) = x >>~ (y && 63w))
Proof
  rw [wordsTheory.word_lsl_bv_def, wordsTheory.word_lsr_bv_def, wordsTheory.word_asr_bv_def, wordsTheory.w2n_w2w] >>
  `w2n y MOD 64 = w2n (y && 63w)` suffices_by rw [] >>
  `63w : word64 = n2w (2 ** 6 - 1)` by simp [] >> pop_assum SUBST1_TAC >>
  rewrite_tac [wordsTheory.WORD_AND_EXP_SUB1] >> simp [wordsTheory.w2n_n2w]
QED

val run_rws = [truns_def, trun_def, tsem_def, tset_def, tadd_def, tcmp_def, tshift_def, tok_def, combinTheory.APPLY_UPDATE_THM,
               LET_THM, ld2_def, st2_def, listTheory.APPEND, bin_def, ltu_ops_def, shl_ops_def, shr_ops_def, mov_tcode_def, code_at_def,
               GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w, reg_off, half_write, op_post_def, op_pre_def];

Theorem write2_cong:
  v0 = v0' /\ v1 = v1' ==> write_word (write_word m a0 v0) a1 v1 = write_word (write_word m a0 v0') a1 v1'
Proof
  rw []
QED

(* For each of the registers regs: the two words it holds, and that their addresses are aligned. Then the code run, and each part of
   op_post. *)
fun op_tac regs =
  rpt strip_tac >> fs [op_pre_def] >>
  MAP_EVERY (fn t =>
    `mword ts.mem (ts.r 7w + n2w (8 * ^t)) = (31 >< 0) (s.regs ^t) /\
     mword ts.mem (ts.r 7w + n2w (8 * ^t + 4)) = (63 >< 32) (s.regs ^t) /\
     aligned 2 (ts.r 7w + n2w (8 * ^t)) /\ aligned 2 (ts.r 7w + n2w (8 * ^t + 4))`
      by (rpt conj_tac >> TRY (fs [thumb_regs_def] >> NO_TAC) >> metis_tac [reg_aligned])) regs >>
  asm_simp_tac (srw_ss()) run_rws >>
  rpt conj_tac >>
  TRY (rpt strip_tac >> drule_at (Pos last) st2_frame >> simp [] >> NO_TAC) >>
  TRY (irule final_regs >> qexists_tac `ts` >> simp [] >> irule write2_cong >>
       simp ([alu_eval_def, ext_eval_def, shift_bv] @ awc_rws) >> BBLAST_TAC >> NO_TAC) >>
  simp [];

Theorem mov_correct:
  a < 16 /\ b < 16 /\ op_pre s ts (mov_tcode a b) ==> op_post s a (s.regs b) ts (mov_tcode a b)
Proof
  op_tac [``a : num``, ``b : num``]
QED

Theorem add_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c [TAdds 0w 0w 2w; TAdcs 1w 3w]) ==>
  op_post s a (alu_eval Add (s.regs b) (s.regs c)) ts (bin a b c [TAdds 0w 0w 2w; TAdcs 1w 3w])
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem sub_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c [TSubs 0w 0w 2w; TSbcs 1w 3w]) ==>
  op_post s a (alu_eval Sub (s.regs b) (s.regs c)) ts (bin a b c [TSubs 0w 0w 2w; TSbcs 1w 3w])
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem and_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c [TAnds 0w 2w; TAnds 1w 3w]) ==>
  op_post s a (alu_eval And (s.regs b) (s.regs c)) ts (bin a b c [TAnds 0w 2w; TAnds 1w 3w])
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem or_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c [TOrrs 0w 2w; TOrrs 1w 3w]) ==>
  op_post s a (alu_eval Or (s.regs b) (s.regs c)) ts (bin a b c [TOrrs 0w 2w; TOrrs 1w 3w])
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem xor_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c [TEors 0w 2w; TEors 1w 3w]) ==>
  op_post s a (alu_eval Xor (s.regs b) (s.regs c)) ts (bin a b c [TEors 0w 2w; TEors 1w 3w])
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem ltu_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c ltu_ops) ==>
  op_post s a (alu_eval Ltu (s.regs b) (s.regs c)) ts (bin a b c ltu_ops)
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem slt_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c ([TMovI 4w 1w; TLslI 4w 4w 31w; TEors 1w 4w; TEors 3w 4w] ++ ltu_ops)) ==>
  op_post s a (alu_eval Slt (s.regs b) (s.regs c)) ts (bin a b c ([TMovI 4w 1w; TLslI 4w 4w 31w; TEors 1w 4w; TEors 3w 4w] ++ ltu_ops))
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem eq_correct:
  a < 16 /\ b < 16 /\ c < 16 /\
  op_pre s ts (bin a b c [TEors 0w 2w; TEors 1w 3w; TOrrs 0w 1w; TRsbs 1w 0w; TMovI 0w 0w; TAdcs 0w 0w; TMovI 1w 0w]) ==>
  op_post s a (alu_eval Eq (s.regs b) (s.regs c)) ts
    (bin a b c [TEors 0w 2w; TEors 1w 3w; TOrrs 0w 1w; TRsbs 1w 0w; TMovI 0w 0w; TAdcs 0w 0w; TMovI 1w 0w])
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem shl_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c shl_ops) ==>
  op_post s a (alu_eval Shl (s.regs b) (s.regs c)) ts (bin a b c shl_ops)
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem shr_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c shr_ops) ==>
  op_post s a (alu_eval Shr (s.regs b) (s.regs c)) ts (bin a b c shr_ops)
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem alu_tcode_correct:
  alu_tcode f a b c = SOME is /\ a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts is ==>
  op_post s a (alu_eval f (s.regs b) (s.regs c)) ts is
Proof
  Cases_on `f` >> rw [alu_tcode_def] >>
  metis_tac [add_correct, sub_correct, and_correct, or_correct, xor_correct, ltu_correct, slt_correct, eq_correct, shl_correct,
             shr_correct]
QED

(* NExt f a b: the low word, extended, and its sign or 0 above. *)
Definition ext_tcode_def:
  ext_tcode f a b =
    TLdr 0w 7w (n2w (2 * b)) ::
    (case f of
     | Sext8 => [TSxtb 0w 0w; TAsrI 1w 0w 31w]
     | Sext16 => [TSxth 0w 0w; TAsrI 1w 0w 31w]
     | Sext32 => [TAsrI 1w 0w 31w]
     | Zext32 => [TMovI 1w 0w]) ++ st2 a
End

Theorem ext_correct:
  a < 16 /\ b < 16 /\ op_pre s ts (ext_tcode f a b) ==> op_post s a (ext_eval f (s.regs b)) ts (ext_tcode f a b)
Proof
  Cases_on `f` >> rewrite_tac [ext_tcode_def] >> op_tac [``a : num``, ``b : num``]
QED

(* ---- On the model ---- *)

(* NAlu f a b c, from a machine state that holds the VM's registers in the register file at r7. *)
Theorem alu_thumb_correct:
  alu_tcode f a b c = SOME is /\ a < 16 /\ b < 16 /\ c < 16 /\ thumb_ok ms /\ tabs ms ts /\ op_pre s ts is ==>
  ?ms'. NRC m0_next (LENGTH is) ms ms' /\ thumb_ok ms' /\ tkeep ms ms' /\
        thumb_regs (set_r s a (alu_eval f (s.regs b) (s.regs c))) (trun is ts) /\ tabs ms' (trun is ts) /\
        ms'.REG RName_PC = ms.REG RName_PC + n2w (2 * LENGTH is) /\ ms'.REG RName_6 = ms.REG RName_6 /\
        ms'.REG RName_7 = ms.REG RName_7 /\
        !x. ms'.MEM x <> ms.MEM x ==> ?k. k < 128 /\ x = ms.REG RName_7 + n2w k
Proof
  strip_tac >> drule_all alu_tcode_correct >> rw [op_post_def] >>
  drule_all truns_correct >> strip_tac >> qexists_tac `ms'` >> fs [tabs_def] >>
  `RName_6 = lr 6w /\ RName_7 = lr 7w` by simp [lr_eqs] >> fs [] >> metis_tac []
QED
