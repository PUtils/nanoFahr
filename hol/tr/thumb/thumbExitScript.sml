(* Backend T, NTL to Thumb (docs/design/translator-thumb.md): the pieces a block ends in, on tsem's abstract state.

   A far jump is a 32-bit distance into r2 by the long form of a constant, always 7 instructions so that its length does not
   depend on where it is, then add pc, r2: 16 bytes, anywhere in the address space, with no literal and no alignment. A hand-over
   puts the pc in r0 and jumps to the shared exit. The fuel is r9:r6; a block's charge subtracts from r6 and, only when that
   borrows, takes one from r9, or hands over with the fuel as it was when r9 is 0 too. *)
Theory thumbExit
Ancestors
  machine ntl thumbStep thumbLower thumbMul thumbData
Libs
  wordsLib blastLib thumbLowerLib

(* ---- A far jump ---- *)

Definition li7_ops_def:
  li7_ops d (v : word32) =
    [TMovI d ((31 >< 24) v); TLslI d d 8w; TAddsI d ((23 >< 16) v); TLslI d d 8w; TAddsI d ((15 >< 8) v);
     TLslI d d 8w; TAddsI d ((7 >< 0) v)]
End

(* add pc, r2 reads its own address + 4, 18 bytes after the first instruction. *)
Definition far_ops_def:
  far_ops (dist : word32) = li7_ops 2w dist ++ [TAddPc 2w]
End

Theorem li7_len:
  LENGTH (li7_ops d v) = 7 /\ LENGTH (far_ops dist) = 8
Proof
  simp [li7_ops_def, far_ops_def]
QED

Theorem li7_block:
  code_at ts.mem ts.pc (li7_ops d v) ==>
  truns (li7_ops d v) ts /\ (trun (li7_ops d v) ts).r = (d =+ v) ts.r /\ (trun (li7_ops d v) ts).h = ts.h /\
  (trun (li7_ops d v) ts).r12 = ts.r12 /\ (trun (li7_ops d v) ts).mem = ts.mem /\
  (trun (li7_ops d v) ts).pc = ts.pc + 14w
Proof
  rw [li7_ops_def] >> fs [code_at_def] >> run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
  simp_tac std_ss [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw [] >> simp (wordsTheory.w2n_n2w :: awc_rws) >>
  BBLAST_TAC
QED

Theorem far_block:
  code_at ts.mem ts.pc (far_ops dist) ==>
  truns (far_ops dist) ts /\ (trun (far_ops dist) ts).pc = (ts.pc + 18w + dist) && ~1w /\
  (trun (far_ops dist) ts).r = (2w =+ dist) ts.r /\
  (trun (far_ops dist) ts).h = ts.h /\ (trun (far_ops dist) ts).r12 = ts.r12 /\ (trun (far_ops dist) ts).mem = ts.mem
Proof
  rewrite_tac [far_ops_def, code_at_append, trun_append, truns_append] >> strip_tac >>
  drule li7_block >> strip_tac >> qabbrev_tac `t0 = trun (li7_ops 2w dist) ts` >>
  `code_at t0.mem t0.pc [TAddPc 2w]` by (qpat_x_assum `code_at _ (_ + _) _` mp_tac >> asm_rewrite_tac [li7_len] >> simp []) >>
  fs [code_at_def] >> run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
  simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [combinTheory.APPLY_UPDATE_THM]
QED

(* ---- The hand-over ---- *)

Definition hand_ops_def:
  hand_ops (i : num) dist = li_ops 0w (n2w i) ++ far_ops dist
End

Theorem hand_block:
  code_at ts.mem ts.pc (hand_ops i dist) ==>
  truns (hand_ops i dist) ts /\
  (trun (hand_ops i dist) ts).pc = (ts.pc + n2w (2 * LENGTH (li_ops 0w (n2w i : word32))) + 18w + dist) && ~1w /\
  (trun (hand_ops i dist) ts).r 0w = n2w i /\
  (trun (hand_ops i dist) ts).r 6w = ts.r 6w /\ (trun (hand_ops i dist) ts).r 7w = ts.r 7w /\
  (trun (hand_ops i dist) ts).h = ts.h /\ (trun (hand_ops i dist) ts).r12 = ts.r12 /\ (trun (hand_ops i dist) ts).mem = ts.mem
Proof
  rewrite_tac [hand_ops_def, code_at_append, trun_append, truns_append] >> strip_tac >>
  drule li_block >> strip_tac >> qabbrev_tac `t0 = trun (li_ops 0w (n2w i)) ts` >>
  `code_at t0.mem t0.pc (far_ops dist)` by asm_rewrite_tac [] >>
  drule far_block >> strip_tac >> asm_rewrite_tac [] >> simp [combinTheory.APPLY_UPDATE_THM]
QED

(* ---- Runs with branches ---- *)

(* Some trace of instructions, each in place when it runs, goes from ts to ts'. *)
Definition treach_def:
  treach ts ts' <=> ?is. truns is ts /\ trun is ts = ts'
End

Theorem treach_refl:
  treach ts ts
Proof
  rw [treach_def] >> qexists_tac `[]` >> rw [truns_def, trun_def]
QED

Theorem treach_trans:
  treach ts1 ts2 /\ treach ts2 ts3 ==> treach ts1 ts3
Proof
  rw [treach_def] >> qexists_tac `is ++ is'` >> rw [truns_append, trun_append]
QED

Theorem truns_reach:
  truns is ts ==> treach ts (trun is ts)
Proof
  rw [treach_def] >> metis_tac []
QED

(* ---- The fuel ---- *)

(* subs r6, #c; when it borrows, r9 - 1 through r4, or, when r9 is 0 too, r6 back and the hand-over. *)
Definition charge_ops_def:
  charge_ops (c : word8) i dist =
    [TSubsI 6w c; TBcc T (n2w (LENGTH (hand_ops i dist) + 4)); TMovFromHi 4w 1w; TSubsI 4w 1w;
     TBcc T (n2w (LENGTH (hand_ops i dist))); TAddsI 6w c] ++ hand_ops i dist ++ [TMovToHi 1w 4w]
End

Theorem small_sw:
  n < 128 ==> sw2sw (n2w n : word8) << 1 = n2w (2 * n) : word32
Proof
  rw [wordsTheory.sw2sw_w2w, wordsTheory.word_msb_n2w_numeric, wordsTheory.w2w_n2w, wordsTheory.WORD_MUL_LSL,
      wordsTheory.word_mul_n2w, bitTheory.BITS_ZERO3]
QED

Theorem hand_len:
  LENGTH (hand_ops i dist) <= 15
Proof
  rw [hand_ops_def, li7_len, li_ops_def]
QED

val L6 = ``[TSubsI 6w c; TBcc T (n2w (N + 4)); TMovFromHi 4w 1w; TSubsI 4w 1w; TBcc T (n2w N); TAddsI 6w c]``;
val L6b = ``[TSubsI 6w c; TBcc T (n2w (N + 4)); TMovFromHi 4w 1w; TSubsI 4w 1w; TBcc T (n2w N); TMovToHi 1w 4w]``;

Theorem charge_block:
  code_at ts.mem ts.pc (charge_ops c i dist) ==>
  ?ts'. treach ts ts' /\ ts'.r 7w = ts.r 7w /\ ts'.mem = ts.mem /\ ts'.r12 = ts.r12 /\
        ts'.h 0w = ts.h 0w /\ ts'.h 2w = ts.h 2w /\ ts'.h 3w = ts.h 3w /\
        if w2w c <=+ ((ts.h 1w @@ ts.r 6w) : word64) then
          ts'.pc = ts.pc + n2w (2 * LENGTH (charge_ops c i dist)) /\
          ((ts'.h 1w @@ ts'.r 6w) : word64) = (ts.h 1w @@ ts.r 6w) - w2w c
        else
          ts'.pc = (ts.pc + 12w + n2w (2 * LENGTH (li_ops 0w (n2w i : word32))) + 18w + dist) && ~1w /\
          ts'.r 0w = n2w i /\ ts'.h 1w = ts.h 1w /\ ts'.r 6w = ts.r 6w
Proof
  strip_tac >>
  `LENGTH (hand_ops i dist) + 4 < 128` by (assume_tac hand_len >> decide_tac) >>
  `LENGTH (hand_ops i dist) < 128` by decide_tac >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE run_ss [charge_ops_def, code_at_append, code_at_def,
    listTheory.LENGTH, addr_norm, wordsTheory.word_add_n2w]) >>
  qabbrev_tac `N = LENGTH (hand_ops i dist)` >>
  `LENGTH (charge_ops c i dist) = N + 7` by simp [charge_ops_def, Abbr `N`] >>
  qpat_x_assum `half_at _ (_ + n2w (2 * LENGTH (_ ++ _))) _`
    (assume_tac o SIMP_RULE run_ss [listTheory.LENGTH_APPEND, addr_norm, wordsTheory.word_add_n2w]) >>
  Cases_on `w2w c <=+ ts.r 6w` >| [
    (* r6 covers it: subs, then bcs over the rest *)
    qexists_tac `trun [TSubsI 6w c; TBcc T (n2w (N + 4))] ts` >>
    `truns [TSubsI 6w c; TBcc T (n2w (N + 4))] ts` by (run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws)) >>
    asm_simp_tac std_ss [truns_reach] >> run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >> simp awc_rws >>
    `(~w2w c + ts.r 6w + 1w <=+ ts.r 6w) /\ w2w c <=+ ((ts.h 1w @@ ts.r 6w) : word64) /\
     ((ts.h 1w @@ (~w2w c + ts.r 6w + 1w)) : word64) = -1w * w2w c + (ts.h 1w @@ ts.r 6w)`
       by (qpat_x_assum `w2w c <=+ ts.r 6w` mp_tac >> BBLAST_TAC) >>
    asm_simp_tac std_ss [small_sw] >> rewrite_tac [wordsTheory.word_add_n2w, GSYM wordsTheory.WORD_ADD_ASSOC] >>
    simp_tac arith_ss [wordsTheory.word_add_n2w, arithmeticTheory.LEFT_ADD_DISTRIB] >> simp_tac (srw_ss()) [],
    `sw2sw (n2w N : word8) << 1 = n2w (2 * N) : word32 /\ sw2sw (n2w (N + 4) : word8) << 1 = n2w (2 * (N + 4)) : word32`
       by (conj_tac >> irule small_sw >> decide_tac) >>
    Cases_on `ts.h 1w = 0w` >| [
      (* out of fuel: r6 back, then the hand-over *)
      `~(w2w c <=+ ((ts.h 1w @@ ts.r 6w) : word64))`
         by (qpat_x_assum `~(_ <=+ _)` mp_tac >> qpat_x_assum `ts.h 1w = 0w` SUBST1_TAC >> BBLAST_TAC) >>
      asm_rewrite_tac [] >>
      `~(~w2w c + ts.r 6w + 1w <=+ ts.r 6w) /\ (w2w c + ~w2w c + ts.r 6w + 1w = ts.r 6w)`
         by (qpat_x_assum `~(w2w c <=+ ts.r 6w)` mp_tac >> BBLAST_TAC) >>
      `truns ^L6 ts /\ (trun ^L6 ts).pc = ts.pc + 12w /\ (trun ^L6 ts).r 6w = ts.r 6w /\ (trun ^L6 ts).r 7w = ts.r 7w /\
       (trun ^L6 ts).h = ts.h /\ (trun ^L6 ts).r12 = ts.r12 /\ (trun ^L6 ts).mem = ts.mem`
         by (run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >> simp awc_rws >>
             asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >> fs []) >>
      qabbrev_tac `t0 = trun ^L6 ts` >>
      `code_at t0.mem t0.pc (hand_ops i dist)` by asm_rewrite_tac [] >>
      drule hand_block >> strip_tac >>
      qexists_tac `trun (hand_ops i dist) t0` >> asm_rewrite_tac [] >>
      metis_tac [treach_trans, truns_reach],
      (* r9 - 1 *)
      `LENGTH (hand_ops i dist) = N` by simp [Abbr `N`] >>
      `half_at ts.mem (ts.pc + n2w (2 * N + 12)) (tenc (TMovToHi 1w 4w))`
         by (qpat_x_assum `half_at _ (_ + n2w (2 * (LENGTH _ + LENGTH _))) _` mp_tac >> asm_rewrite_tac [] >>
             simp_tac arith_ss [listTheory.LENGTH, arithmeticTheory.LEFT_ADD_DISTRIB]) >>
      `~(~w2w c + ts.r 6w + 1w <=+ ts.r 6w) /\ (ts.h 1w + 0xFFFFFFFFw <=+ ts.h 1w)`
         by (qpat_x_assum `~(w2w c <=+ ts.r 6w)` mp_tac >> qpat_x_assum `ts.h 1w <> 0w` mp_tac >> BBLAST_TAC) >>
      `w2w c <=+ ((ts.h 1w @@ ts.r 6w) : word64) /\
       (((ts.h 1w + 0xFFFFFFFFw) @@ (~w2w c + ts.r 6w + 1w)) : word64) = (ts.h 1w @@ ts.r 6w) - w2w c`
         by (qpat_x_assum `~(w2w c <=+ ts.r 6w)` mp_tac >> qpat_x_assum `ts.h 1w <> 0w` mp_tac >> BBLAST_TAC) >>
      asm_rewrite_tac [] >>
      `truns ^L6b ts /\ (trun ^L6b ts).pc = ts.pc + n2w (2 * N + 14) /\ (trun ^L6b ts).r 6w = ~w2w c + ts.r 6w + 1w /\
       (trun ^L6b ts).h = (1w =+ ts.h 1w + 0xFFFFFFFFw) ts.h /\ (trun ^L6b ts).r 7w = ts.r 7w /\
       (trun ^L6b ts).r12 = ts.r12 /\ (trun ^L6b ts).mem = ts.mem`
         by (run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >> simp awc_rws >>
             `n2w (2 * N + 8) + ts.pc + 4w = ts.pc + n2w (2 * N + 12) /\
              n2w (2 * N + 8) + ts.pc + 6w = n2w (2 * N + 14) + ts.pc`
               by (rewrite_tac [GSYM wordsTheory.word_add_n2w] >> simp_tac (srw_ss()) [] >>
                   rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC] >> simp_tac (srw_ss()) [wordsTheory.word_add_n2w]) >>
             asm_rewrite_tac []) >>
      qexists_tac `trun ^L6b ts` >> asm_simp_tac (srw_ss()) [truns_reach, combinTheory.APPLY_UPDATE_THM] >>
      simp_tac arith_ss [arithmeticTheory.LEFT_ADD_DISTRIB]]]
QED
