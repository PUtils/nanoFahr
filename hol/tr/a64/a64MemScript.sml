(* Backend B, NTL to Arm64 (docs/design/translator.md): 8-byte words in memory, ranges of it, and runs of loads and stores.

   The shared code saves and restores registers and moves the VM's registers to and from their block, so what it needs is one lemma for
   a list of loads from consecutive words and one for a list of stores to them, and that a write to one range leaves another alone. *)
Theory a64Mem
Ancestors
  list arm8_step a64Step a64Lower a64Data a64Check a64Ops a64Ins
Libs
  wordsLib blastLib a64ChainLib

(* ---- Ranges ---- *)

Definition in_rng_def:
  in_rng (a : word64) (n : num) z <=> w2n (z - a) < n
End

Definition apart_def:
  apart a n b m <=> !z. ~(in_rng a n z /\ in_rng b m z)
End

Theorem in_rng_at:
  off < n /\ n <= dimword (:64) ==> in_rng a n (a + n2w off)
Proof
  rw [in_rng_def] >> `a + n2w off - a = n2w off` by BBLAST_TAC >> fs []
QED

Theorem rng_split:
  ~in_rng a (8 + n) z ==> ~in_rng a 8 z /\ ~in_rng (a + 8w) n z
Proof
  rewrite_tac [in_rng_def] >> strip_tac >> conj_tac >- decide_tac >>
  `z - (a + 8w) = z - a - 8w` by BBLAST_TAC >> asm_rewrite_tac [] >> qabbrev_tac `y = z - a` >>
  `8w <=+ y` by (fs [wordsTheory.WORD_LS] >> decide_tac) >>
  `w2n (y - 8w) = w2n y - 8` by (imp_res_tac wordsTheory.word_sub_w2n >> fs []) >> decide_tac
QED

(* ---- One word ---- *)

Theorem put_same[local]:
  mem_dword (put_dword a v m) a = v
Proof
  rewrite_tac [arm8_stepTheory.mem_dword_def, put_dword_def] >> simp [combinTheory.APPLY_UPDATE_THM] >> BBLAST_TAC
QED

Theorem put_out[local]:
  ~in_rng a 8 z ==> put_dword a v m z = m z
Proof
  rw [in_rng_def, put_dword_def, combinTheory.APPLY_UPDATE_THM] >> CCONTR_TAC >> gvs [] >> rw [] >>
  pop_assum mp_tac >> simp [] >> rw [] >> fs [] >> BasicProvers.EVERY_CASE_TAC >> fs [] >> rw [] >> fs []
QED

Theorem dword_same:
  (!j. j < 8 ==> m' (b + n2w j) = m (b + n2w j)) ==> mem_dword m' b = mem_dword m b
Proof
  strip_tac >> rewrite_tac [arm8_stepTheory.mem_dword_def] >>
  `m' b = m b` by (first_assum (qspec_then `0` mp_tac) >> simp_tac (srw_ss()) []) >>
  MAP_EVERY (fn k => first_assum (mp_tac o Q.SPEC `^(numSyntax.term_of_int (k + 1))`)) (List.tabulate (7, I)) >>
  simp []
QED

(* A word of one range, when only another was written. *)
Theorem dword_apart:
  apart a n b m /\ (!z. ~in_rng b m z ==> M' z = M z) /\ off + 8 <= n /\ n <= dimword (:64) ==>
  mem_dword M' (a + n2w off) = mem_dword M (a + n2w off)
Proof
  strip_tac >> irule dword_same >> rpt strip_tac >> first_x_assum irule >>
  `a + n2w off + n2w j = a + n2w (off + j)` by rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  asm_rewrite_tac [] >> `off + j < n` by decide_tac >>
  `in_rng a n (a + n2w (off + j))` by (irule in_rng_at >> asm_rewrite_tac []) >>
  qpat_x_assum `apart _ _ _ _` mp_tac >> rewrite_tac [apart_def] >> metis_tac []
QED

(* A word further on in the same range. *)
Theorem dword_after:
  (!z. ~in_rng a m z ==> M' z = M z) /\ m <= off /\ off + 8 <= dimword (:64) ==>
  mem_dword M' (a + n2w off) = mem_dword M (a + n2w off)
Proof
  strip_tac >> irule dword_same >> rpt strip_tac >> first_x_assum irule >>
  `a + n2w off + n2w j = a + n2w (off + j)` by rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  asm_rewrite_tac [in_rng_def] >> `a + n2w (off + j) - a = n2w (off + j)` by BBLAST_TAC >>
  `off + j < dimword (:64)` by decide_tac >>
  asm_simp_tac std_ss [wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >> decide_tac
QED

(* A word just before what was written. *)
Theorem dword_before:
  (!z. ~in_rng (a + 8w) (8 * n) z ==> M' z = M z) /\ n < 4096 ==> mem_dword M' a = mem_dword M a
Proof
  strip_tac >> irule dword_same >> rpt strip_tac >> first_x_assum irule >> rewrite_tac [in_rng_def] >>
  `a + n2w j - (a + 8w) = n2w j - 8w` by BBLAST_TAC >> asm_rewrite_tac [] >>
  `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7` by decide_tac >> fs []
QED

(* ---- Straight runs: what one instruction, or several, do to the registers alone ---- *)

Definition rrun_def:
  rrun ms ms' f n <=>
    RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.SP_EL0 = ms.SP_EL0 /\ ms'.REG = f /\
    ms'.PC = ms.PC + n2w (4 * n)
End

Theorem set_x_run:
  NextStateARM8 ms = SOME (set_x ms r v) /\ a64_ok ms ==> rrun ms (set_x ms r v) ((r =+ v) ms.REG) 1
Proof
  strip_tac >> rewrite_tac [rrun_def] >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (irule ok_set_x >> asm_rewrite_tac [])
  >> simp [set_x_def]
QED

Definition ldri_def:
  ldri rt rn (i : num) = LoadStore (LoadStoreImmediate@64
    (3w, F, MemOp_LOAD, AccType_NORMAL, F, F, F, F, F, T, w2w (n2w i : word12) << 3, rn, rt))
End

Definition stri_def:
  stri rt rn (i : num) = LoadStore (LoadStoreImmediate@64
    (3w, F, MemOp_STORE, AccType_NORMAL, F, F, F, F, F, T, w2w (n2w i : word12) << 3, rn, rt))
End

Theorem index8[local]:
  i < 4096 ==> w2w (n2w i : word12) << 3 = n2w (8 * i) : word64
Proof
  strip_tac >> `w2w (n2w i : word12) = n2w i : word64` by rw [wordsTheory.w2w_def] >>
  asm_rewrite_tac [wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w] >> simp []
QED

Theorem aligned_index:
  aligned 3 (a : word64) ==> aligned 3 (a + n2w (8 * i))
Proof
  strip_tac >> `n2w (8 * i) = (n2w i : word64) << 3` by simp [wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w] >>
  asm_rewrite_tac [] >> fs [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC
QED

Theorem ldri_correct:
  rt <> 31w /\ rn <> 31w /\ a64_ok ms /\ i < 4096 /\ aligned 3 (ms.REG rn) /\ word_at ms.MEM ms.PC (enc (ldri rt rn i)) ==>
  ?ms'. rrun ms ms' ((rt =+ mem_dword ms.MEM (ms.REG rn + n2w (8 * i))) ms.REG) 1
Proof
  strip_tac >> inst_mp step_ldri [`i` |-> `n2w i`] >> asm_simp_tac std_ss [index8, aligned_index] >>
  impl_tac >- (qpat_x_assum `word_at _ _ _` mp_tac >> asm_simp_tac std_ss [ldri_def, index8]) >> strip_tac >>
  drule_all set_x_run >> metis_tac []
QED

Theorem stri_correct:
  rt <> 31w /\ rn <> 31w /\ a64_ok ms /\ i < 4096 /\ aligned 3 (ms.REG rn) /\ word_at ms.MEM ms.PC (enc (stri rt rn i)) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.SP_EL0 = ms.SP_EL0 /\ ms'.REG = ms.REG /\ ms'.PC = ms.PC + 4w /\
        mem_dword ms'.MEM (ms.REG rn + n2w (8 * i)) = ms.REG rt /\
        !z. ~in_rng (ms.REG rn + n2w (8 * i)) 8 z ==> ms'.MEM z = ms.MEM z
Proof
  strip_tac >> inst_mp step_stri [`i` |-> `n2w i`] >> asm_simp_tac std_ss [index8, aligned_index] >>
  impl_tac >- (qpat_x_assum `word_at _ _ _` mp_tac >> asm_simp_tac std_ss [stri_def, index8]) >> strip_tac >>
  qexists_tac `THE (NextStateARM8 ms)` >> asm_rewrite_tac [optionTheory.THE_DEF] >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (fs [a64_ok_def] >> metis_tac [aligned_off])
  >- simp []
  >- simp []
  >- simp []
  >- (simp_tac (srw_ss()) [] >> rewrite_tac [put_same])
  >> rpt strip_tac >> simp_tac std_ss [arm8Theory.arm8_state_accfupds, combinTheory.K_THM] >> irule put_out >> asm_rewrite_tac []
QED

(* ---- A list of registers, from or to consecutive words ---- *)

Definition ldrs_def:
  ldrs rn i [] = [] /\
  ldrs rn i (r :: rs) = ldri r rn i :: ldrs rn (i + 1) rs
End

Definition strs_def:
  strs rn i [] = [] /\
  strs rn i (r :: rs) = stri r rn i :: strs rn (i + 1) rs
End

Theorem ldrs_len:
  !rs i. LENGTH (ldrs rn i rs) = LENGTH rs /\ LENGTH (strs rn i rs) = LENGTH rs
Proof
  Induct >> simp [ldrs_def, strs_def]
QED

Theorem ldrs_correct:
  !rs i ms.
    ALL_DISTINCT rs /\ ~MEM rn rs /\ ~MEM 31w rs /\ rn <> 31w /\ a64_ok ms /\ aligned 3 (ms.REG rn) /\
    i + LENGTH rs < 4096 /\ code_at ms.MEM ms.PC (ldrs rn i rs) ==>
    ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.SP_EL0 = ms.SP_EL0 /\
          ms'.PC = ms.PC + n2w (4 * LENGTH rs) /\ (!r. ~MEM r rs ==> ms'.REG r = ms.REG r) /\
          !j. j < LENGTH rs ==> ms'.REG (EL j rs) = mem_dword ms.MEM (ms.REG rn + n2w (8 * (i + j)))
Proof
  Induct >- (rpt strip_tac >> qexists_tac `ms` >> simp [relationTheory.RTC_REFL]) >>
  rpt strip_tac >> rename1 `rt :: rs` >> fs [ldrs_def, code_at_def] >>
  mp_tac ldri_correct >> impl_tac >- fs [] >> disch_then (qx_choose_then `ms1` (strip_assume_tac o REWRITE_RULE [rrun_def])) >>
  first_x_assum (qspecl_then [`i + 1`, `ms1`] mp_tac) >>
  `ms1.REG rn = ms.REG rn` by asm_simp_tac std_ss [combinTheory.APPLY_UPDATE_THM] >>
  impl_tac >- fs [] >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >> rpt conj_tac
  >- chain_tac rtc_trans []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- (asm_rewrite_tac [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w] >> simp_tac (srw_ss()) [])
  >- (rpt strip_tac >> fs [combinTheory.APPLY_UPDATE_THM])
  >> `ms2.REG rt = ms1.REG rt` by metis_tac [] >> Cases >> fs [combinTheory.APPLY_UPDATE_THM, arithmeticTheory.ADD1]
QED

(* The code must be out of the stores' way. *)
Theorem strs_correct:
  !rs i ms.
    ~MEM 31w rs /\ rn <> 31w /\ a64_ok ms /\ aligned 3 (ms.REG rn) /\ i + LENGTH rs < 4096 /\
    (!M. (!z. ~in_rng (ms.REG rn + n2w (8 * i)) (8 * LENGTH rs) z ==> M z = ms.MEM z) ==>
         code_at M ms.PC (strs rn i rs)) ==>
    ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.SP_EL0 = ms.SP_EL0 /\ ms'.REG = ms.REG /\
          ms'.PC = ms.PC + n2w (4 * LENGTH rs) /\
          (!j. j < LENGTH rs ==> mem_dword ms'.MEM (ms.REG rn + n2w (8 * (i + j))) = ms.REG (EL j rs)) /\
          !z. ~in_rng (ms.REG rn + n2w (8 * i)) (8 * LENGTH rs) z ==> ms'.MEM z = ms.MEM z
Proof
  Induct >- (rpt strip_tac >> qexists_tac `ms` >> simp [relationTheory.RTC_REFL]) >>
  rpt strip_tac >> rename1 `rt :: rs` >> full_simp_tac bool_ss [MEM, LENGTH, DE_MORGAN_THM] >>
  `i < 4096 /\ rt <> 31w` by (conj_tac >- decide_tac >> metis_tac []) >> qabbrev_tac `a = ms.REG rn + n2w (8 * i)` >>
  `ms.REG rn + n2w (8 * i) = a` by (qunabbrev_tac `a` >> rewrite_tac []) >>
  `ms.REG rn + n2w (8 * (i + 1)) = a + 8w`
    by (pop_assum (assume_tac o SYM) >> `8 * (i + 1) = 8 * i + 8` by decide_tac >>
        asm_rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]) >>
  `!z. ~in_rng a (8 * SUC (LENGTH rs)) z ==> ~in_rng a 8 z /\ ~in_rng (a + 8w) (8 * LENGTH rs) z`
    by (`8 * SUC (LENGTH rs) = 8 + 8 * LENGTH rs` by decide_tac >> asm_rewrite_tac [] >> metis_tac [rng_split]) >>
  `!z. ~in_rng a (8 * SUC (LENGTH rs)) z ==> ~in_rng a 8 z` by metis_tac [] >>
  `word_at ms.MEM ms.PC (enc (stri rt rn i))`
    by (first_x_assum (qspec_then `ms.MEM` mp_tac) >> simp [strs_def, code_at_def]) >>
  mp_tac stri_correct >> impl_tac >- asm_rewrite_tac [] >> asm_rewrite_tac [] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  first_x_assum (qspecl_then [`i + 1`, `ms1`] mp_tac) >> asm_rewrite_tac [] >>
  `!M. (!z. ~in_rng (a + 8w) (8 * LENGTH rs) z ==> M z = ms1.MEM z) ==> code_at M (ms.PC + 4w) (strs rn (i + 1) rs)`
    by (rpt strip_tac >> first_x_assum (qspec_then `M` mp_tac) >> simp_tac std_ss [strs_def, code_at_def] >>
        impl_tac >- metis_tac [] >> simp_tac std_ss []) >>
  impl_tac >- (asm_rewrite_tac [] >> decide_tac) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >> rpt conj_tac
  >- chain_tac rtc_trans []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- (asm_rewrite_tac [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w] >> simp_tac (srw_ss()) [])
  >- (Cases
      >- (strip_tac >> `mem_dword ms2.MEM a = mem_dword ms1.MEM a`
            by (ex_tac dword_before [`LENGTH rs`] >> asm_rewrite_tac [] >> decide_tac) >>
          asm_rewrite_tac [arithmeticTheory.ADD_CLAUSES, EL, HD])
      >> rewrite_tac [arithmeticTheory.LESS_MONO_EQ, EL, TL] >> strip_tac >> `i + SUC n = i + 1 + n` by decide_tac >>
      asm_rewrite_tac [] >> first_x_assum drule >> asm_rewrite_tac [])
  >> metis_tac []
QED
