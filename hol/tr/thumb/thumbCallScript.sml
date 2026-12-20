(* Backend T, NTL to Thumb (docs/design/translator-thumb.md): the shared code, entry, dispatch, exit and leave, and what a call does. *)
Theory thumbCall
Ancestors
  machine theorems ntl m0_step thumbStep thumbLower thumbMul thumbArith thumbAlu thumbData thumbJump thumbExit thumbBlock thumbRun thumbStack
Libs
  wordsLib blastLib m0_stepLib thumbLowerLib

(* The control block at k: the pc at k (a uint64_t), the fuel at k + 8, the status at k + 16 and the halt value at k + 24 (the C side's
   alone), the memory base at k + 32, its size at k + 36, the register file at k + 40. *)
Definition kcb_def:
  kcb p k (s : state) m <=>
    mword m k = (31 >< 0) (n2w s.pc : word64) /\ mword m (k + 4w) = (63 >< 32) (n2w s.pc : word64) /\
    mword m (k + 8w) = (31 >< 0) (n2w s.fuel : word64) /\ mword m (k + 12w) = (63 >< 32) (n2w s.fuel : word64) /\
    mword m (k + 36w) = n2w p.mem_size /\
    (!j. j < 16 ==> mword m (k + 40w + n2w (8 * j)) = (31 >< 0) (s.regs j) /\
                    mword m (k + 40w + n2w (8 * j + 4)) = (63 >< 32) (s.regs j)) /\
    (!j. j < p.mem_size ==> m (mword m (k + 32w) + n2w j) = s.mem j) /\
    s.pc < 2 ** 64 /\ s.fuel < 2 ** 64
End

(* push {r4-r7, lr}, push {r4-r7}, pop {r4-r7}, pop {r4-r7, pc}: the only instructions here that are not tins. *)
val push5 = ``0xB5F0w : word16``;
val push4 = ``0xB4F0w : word16``;
val pop4 = ``0xBCF0w : word16``;
val pop5 = ``0xBDF0w : word16``;

(* 6: the VM's state from k into registers, then to the pc's block through the table at 54, or to 47 when the pc is not one. *)
Definition load_code_def:
  load_code n =
    [TLslI 7w 0w 0w; TAddsI 7w 40w; TLdr 6w 0w 2w; TLdr 1w 0w 3w; TMovToHi 1w 1w; TLdr 1w 0w 8w; TMovToHi 0w 1w;
     TLdr 1w 0w 9w; TMovToHi 2w 1w; TLdr 1w 0w 1w; TLdr 0w 0w 0w; TRsbs 3w 1w; TBcc F 27w] ++
    li7_ops 2w (n2w n) ++ [TCmp 0w 2w; TBcc T 18w] ++ jr_disp7 30w
End

(* The shared code, as halfwords: 0 to 52, and a pad to put the table on a word. *)
Definition shared_def:
  shared n =
    [^push5] ++ MAP tenc his ++ [^push4] ++ MAP tenc (load_code n) ++ [0w] ++ MAP tenc exit_code ++
    [^pop4] ++ MAP tenc los ++ [^pop5; 0w]
End

Theorem cmp_run:
  half_at t.mem t.pc (tenc (TCmp n m)) ==>
  truns [TCmp n m] t /\ trun [TCmp n m] t = t with <| c := (t.r m <=+ t.r n); c_ok := T; pc := t.pc + 2w |>
Proof
  rw [truns_def, trun_def, tsem_def, tok_def, tcmp_def, LET_THM, wordsTheory.ADD_WITH_CARRY_SUB]
QED

Theorem mid_run:
  code_at t.mem t.pc (li7_ops 2w v ++ [TCmp 0w 2w]) ==>
  truns (li7_ops 2w v ++ [TCmp 0w 2w]) t /\ (trun (li7_ops 2w v ++ [TCmp 0w 2w]) t).pc = t.pc + 16w /\
  (trun (li7_ops 2w v ++ [TCmp 0w 2w]) t).c_ok /\ ((trun (li7_ops 2w v ++ [TCmp 0w 2w]) t).c <=> v <=+ t.r 0w) /\
  (trun (li7_ops 2w v ++ [TCmp 0w 2w]) t).r 0w = t.r 0w /\ (trun (li7_ops 2w v ++ [TCmp 0w 2w]) t).r 6w = t.r 6w /\
  (trun (li7_ops 2w v ++ [TCmp 0w 2w]) t).r 7w = t.r 7w /\ (trun (li7_ops 2w v ++ [TCmp 0w 2w]) t).h = t.h /\
  (trun (li7_ops 2w v ++ [TCmp 0w 2w]) t).mem = t.mem
Proof
  rewrite_tac [code_at_append, trun_append, truns_append] >> strip_tac >> drule li7_block >> strip_tac >>
  `half_at (trun (li7_ops 2w v) t).mem (trun (li7_ops 2w v) t).pc (tenc (TCmp 0w 2w))`
    by (asm_rewrite_tac [] >> fs [li7_len, code_at_def]) >>
  drule cmp_run >> strip_tac >> asm_rewrite_tac [] >>
  simp_tac (srw_ss()) [combinTheory.APPLY_UPDATE_THM] >> asm_rewrite_tac [] >>
  simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [combinTheory.APPLY_UPDATE_THM]
QED

(* ---- Halfwords in memory ---- *)

Definition hw_at_def:
  hw_at m (a : word32) [] = T /\ hw_at m a (h :: hs) = (half_at m a h /\ hw_at m (a + 2w) hs)
End

Theorem hw_append:
  !l1 l2 m a. hw_at m a (l1 ++ l2) <=> hw_at m a l1 /\ hw_at m (a + n2w (2 * LENGTH l1)) l2
Proof
  Induct >> rw [hw_at_def, addr_norm, arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB] >>
  rw [wordsTheory.word_add_n2w, GSYM wordsTheory.WORD_ADD_ASSOC] >> metis_tac []
QED

Theorem hw_code:
  !is m a. hw_at m a (MAP tenc is) <=> code_at m a is
Proof
  Induct >> rw [hw_at_def, code_at_def]
QED

(* ---- Where things are ---- *)

(* What the blocks may write: the register file at k + 40, and the instance's memory, whose base is at k + 32. *)
Definition wr_def:
  wr p k M z <=> (?i. i < 128 /\ z = k + 40w + n2w i) \/ (?i. i < p.mem_size /\ z = mword M (k + 32w) + n2w i)
End

(* The code at base: the shared code (108 bytes, with a halfword of padding), then the table, the blocks; the control block at k, the stack below sp.
   Aligned, and nothing that is written overlaps what is read. *)
Definition call_lay_def:
  call_lay p base loc k sp M <=>
    aligned 2 base /\ aligned 2 k /\ aligned 2 sp /\ p.code_len < 2 ** 32 /\ p.mem_size < 2 ** 32 /\ w2n k + 168 < 2 ** 32 /\
    hw_at M base (shared p.code_len) /\
    (!t. (!z. ~in_r (sp - 36w) 36 z ==> t.mem z = M z) /\ t.r 7w = k + 40w /\ t.h 0w = mword M (k + 32w) ==>
         tlay p base loc 39 54 t) /\
    (!i x. i < p.mem_size /\ x < 128 ==> mword M (k + 32w) + n2w i <> k + 40w + n2w x) /\
    (!z. wr p k M z ==> ~in_r base 108 z /\ ~in_r k 40 z /\ ~in_r (sp - 36w) 36 z) /\
    (!z. in_r k 16 z ==> ~in_r base 108 z) /\ (!z. in_r k 40 z ==> ~in_r (sp - 36w) 36 z) /\
    (!z. in_r (sp - 36w) 36 z ==> ~in_r base 108 z) /\
    16w <=+ base + 78w - k /\ 16w <=+ k - (base + 78w)
End

Theorem shared_parts:
  hw_at M base (shared n) ==>
    half_at M base ^push5 /\ code_at M (base + 2w) his /\ half_at M (base + 10w) ^push4 /\
    code_at M (base + 12w) (load_code n) /\ code_at M (base + 78w) exit_code /\ half_at M (base + 94w) ^pop4 /\
    code_at M (base + 96w) los /\ half_at M (base + 104w) ^pop5
Proof
  (`LENGTH his = 4 /\ LENGTH los = 4 /\ LENGTH exit_code = 8 /\ LENGTH (load_code n) = 32`
     by simp [his_def, los_def, exit_code_def, load_code_def, li7_len, jr_disp7_def, ld_ops_def, listTheory.LENGTH_APPEND]) >>
  (rewrite_tac [shared_def, hw_append, GSYM listTheory.APPEND_ASSOC, listTheory.LENGTH, listTheory.LENGTH_MAP, hw_code]) >>
  (rewrite_tac [listTheory.APPEND, hw_at_def]) >>
  (asm_rewrite_tac []) >>
  (simp_tac (srw_ss()) [addr_norm, wordsTheory.word_add_n2w, GSYM wordsTheory.WORD_ADD_ASSOC]) >>
  (rpt strip_tac) >>
  (asm_rewrite_tac [])
QED

(* ---- One conditional branch ---- *)

Theorem bcc_run:
  half_at t.mem t.pc (tenc (TBcc c v)) /\ t.c_ok ==>
  truns [TBcc c v] t /\ trun [TBcc c v] t = t with pc := if t.c = c then t.pc + 4w + (sw2sw v << 1) else t.pc + 2w
Proof
  rw [truns_def, trun_def, tsem_def, tok_def]
QED

Theorem bcc_offs:
  ((sw2sw (27w : word8) << 1) : word32) = 54w /\ ((sw2sw (18w : word8) << 1) : word32) = 36w
Proof
  EVAL_TAC
QED

(* ---- The jump into the table, and its entry ---- *)

Theorem tab_jump:
  jr_tab p base loc 54 t /\ aligned 1 base /\ code_at t.mem t.pc (jr_disp7 30w) /\ t.pc = base + 56w /\
    t.r 0w = n2w i /\ i < p.code_len ==>
    ?is. truns is t /\ (trun is t).pc = base + n2w (2 * loc i) /\ (trun is t).r 6w = t.r 6w /\
         (trun is t).r 7w = t.r 7w /\ (trun is t).h = t.h /\ (trun is t).mem = t.mem
Proof
  (strip_tac) >>
  (drule_all jr_disp7_block) >>
  (strip_tac) >>
  (qabbrev_tac `t5 = trun (jr_disp7 30w) t`) >>
  (`t5.pc = base + n2w (2 * 54) + n2w (8 * i)`
     by (asm_rewrite_tac [] >> qunabbrev_tac `t5` >>
         `base + 56w + 22w + 30w + n2w (8 * i) = base + n2w (2 * 54) + n2w (8 * i)`
           by simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [] >>
         asm_rewrite_tac [] >> irule (CONJUNCT1 (UNDISCH entry_al) |> DISCH_ALL) >> fs [jr_tab_def])) >>
  (qpat_x_assum `jr_tab _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [jr_tab_def, table_at_def] th))) >>
  (first_x_assum (qspec_then `i` mp_tac)) >>
  (impl_tac >- simp []) >>
  (strip_tac) >>
  (`t5.mem = t.mem` by (qunabbrev_tac `t5` >> asm_rewrite_tac [])) >>
  (qspecl_then [`t5`, `EL i (GENLIST (\j. n2w (2 * loc j) - n2w (2 * 54 + 8 * j + 6)) p.code_len) : word32`]
     mp_tac (Q.GENL [`ts`, `e`] jr_entry)) >>
  (impl_tac >- (asm_rewrite_tac [] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                qpat_x_assum `aligned 2 (base + _)` (fn th => rewrite_tac [CONJUNCT2 (MATCH_MP entry_al th)]))) >>
  (strip_tac) >>
  (qexists_tac `jr_disp7 30w ++ entry_ops`) >>
  (asm_rewrite_tac [truns_append, trun_append]) >>
  (`t5.pc + 6w + EL i (GENLIST (\j. n2w (2 * loc j) - n2w (2 * 54 + 8 * j + 6)) p.code_len) = base + n2w (2 * loc i)`
     by (qpat_x_assum `t5.pc = base + _ + _` SUBST1_TAC >>
         `EL i (GENLIST (\j. n2w (2 * loc j) - n2w (2 * 54 + 8 * j + 6)) p.code_len) =
          (n2w (2 * loc i) - n2w (2 * 54 + 8 * i + 6)) : word32` by asm_simp_tac bool_ss [listTheory.EL_GENLIST] >>
         pop_assum SUBST1_TAC >> MATCH_ACCEPT_TAC tab_tgt)) >>
  (asm_rewrite_tac []) >>
  (qunabbrev_tac `t5`) >>
  (asm_rewrite_tac []) >>
  (irule even_and >> first_assum ACCEPT_TAC)
QED

(* ---- Writes to the control block ---- *)

Theorem in_r_lo:
  n < 2 ** 32 ==> (in_r (a : word32) n z <=> z - a <+ n2w n)
Proof
  rw [in_r_def, wordsTheory.WORD_LO, wordsTheory.w2n_n2w]
QED

(* The exit's four words, at k to k + 15, and what they leave alone. *)
Definition kw4_def:
  kw4 m k (a : word32) b c d = write_word (write_word (write_word (write_word m k a) (k + 4w) b) (k + 8w) c) (k + 12w) d
End

Theorem kw4_away:
  ~in_r k 16 z ==> kw4 m k a b c d z = m z
Proof
  rw [in_r_lo, kw4_def, write_word_def, combinTheory.APPLY_UPDATE_THM] >> pop_assum mp_tac >> BBLAST_TAC
QED

Theorem kw4_mword_away:
  ~in_r k 16 x /\ ~in_r k 16 (x + 1w) /\ ~in_r k 16 (x + 2w) /\ ~in_r k 16 (x + 3w) ==> mword (kw4 m k a b c d) x = mword m x
Proof
  rw [mword_def, kw4_away]
QED

Theorem kw4_mwords:
  mword (kw4 m k a b c d) k = a /\ mword (kw4 m k a b c d) (k + 4w) = b /\ mword (kw4 m k a b c d) (k + 8w) = c /\
  mword (kw4 m k a b c d) (k + 12w) = d
Proof
  rw [mword_def, kw4_def, write_word_def, combinTheory.APPLY_UPDATE_THM] >> BBLAST_TAC
QED

(* An offset from k past the first 16 bytes, with no wrap. *)
Theorem k_off_away:
  16 <= x /\ x < 2 ** 32 ==> ~in_r (k : word32) 16 (k + n2w x)
Proof
  rw [in_r_def, wordsTheory.w2n_n2w]
QED

Theorem k_off_away4:
  16 <= x /\ x + 3 < 2 ** 32 ==>
  ~in_r (k : word32) 16 (k + n2w x) /\ ~in_r k 16 (k + n2w x + 1w) /\ ~in_r k 16 (k + n2w x + 2w) /\ ~in_r k 16 (k + n2w x + 3w)
Proof
  rw [addr_norm, wordsTheory.word_add_n2w] >> irule k_off_away >> simp []
QED

Theorem lo_pc:
  x < 2 ** 32 ==> (31 >< 0) (n2w x : word64) = n2w x : word32 /\ (63 >< 32) (n2w x : word64) = 0w : word32
Proof
  rw [wordsTheory.word_extract_n2w, bitTheory.BITS_THM2] >> simp [arithmeticTheory.LESS_DIV_EQ_ZERO]
QED

Theorem fuel_split:
  ((h : word32) @@ (r : word32)) : word64 = n2w f ==> ((31 >< 0) (n2w f : word64) = r) /\ ((63 >< 32) (n2w f : word64) = h)
Proof
  strip_tac >> pop_assum (SUBST1_TAC o SYM) >> BBLAST_TAC
QED

(* The control block after the exit: the state at the hand-over, the pc below 2^32. *)
Theorem kcb_exit:
  trel p s t /\ t.r 7w = k + 40w /\ s.pc < 2 ** 32 /\ t.r 0w = n2w s.pc /\
    mword t.mem (k + 36w) = n2w p.mem_size /\ mword t.mem (k + 32w) = t.h 0w /\ w2n k + 168 < 2 ** 32 /\
    (!i. i < p.mem_size ==> ~in_r k 16 (t.h 0w + n2w i)) /\
    ~in_r k 16 (k + 32w) /\ ~in_r k 16 (k + 33w) /\ ~in_r k 16 (k + 34w) /\ ~in_r k 16 (k + 35w) /\
    ~in_r k 16 (k + 36w) /\ ~in_r k 16 (k + 37w) /\ ~in_r k 16 (k + 38w) /\ ~in_r k 16 (k + 39w) ==>
    kcb p k s (kw4 t.mem k (t.r 0w) 0w (t.r 6w) (t.h 1w))
Proof
  (strip_tac) >>
  (fs [trel_def, thumb_regs_def, mem_ok_def]) >>
  (rewrite_tac [kcb_def, kw4_mwords]) >>
  (imp_res_tac lo_pc) >>
  (imp_res_tac fuel_split) >>
  (asm_rewrite_tac []) >>
  (rpt conj_tac) >>
  (TRY (simp [] >> NO_TAC)) >>
  (TRY (qpat_x_assum `mword t.mem (k + 36w) = _` (fn th => rewrite_tac [GSYM th]) >> irule kw4_mword_away >>
        asm_simp_tac arith_ss [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> NO_TAC)) >>
  (TRY (`mword (kw4 t.mem k (n2w s.pc) 0w (t.r 6w) (t.h 1w)) (k + 32w) = t.h 0w`
          by (qpat_x_assum `mword t.mem (k + 32w) = _` (SUBST1_TAC o SYM) >> irule kw4_mword_away >>
              asm_simp_tac arith_ss [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]) >>
        asm_rewrite_tac [] >> rpt strip_tac >>
        `~in_r k 16 (t.h 0w + n2w j) /\ t.mem (t.h 0w + n2w j) = s.mem j`
          by (ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM] >> fs []) >>
        asm_simp_tac std_ss [kw4_away] >> NO_TAC)) >>
  (rpt strip_tac) >>
  (`!x. 16 <= x /\ x + 3 < 4294967296 ==>
        mword (kw4 t.mem k (n2w s.pc) 0w (t.r 6w) (t.h 1w)) (k + n2w x) = mword t.mem (k + n2w x)`
     by (rpt strip_tac >> match_mp_tac kw4_mword_away >> match_mp_tac k_off_away4 >> asm_simp_tac (srw_ss()) [])) >>
  (`!y. k + n2w y + 40w = k + 40w + n2w y` by metis_tac [wordsTheory.WORD_ADD_ASSOC, wordsTheory.WORD_ADD_COMM]) >>
  (`!y. k + 40w + n2w y = k + n2w (40 + y)` by rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]) >>
  (qpat_x_assum `!j. j < 16 ==> _` (qspec_then `j` mp_tac)) >>
  (asm_rewrite_tac []) >>
  (strip_tac) >>
  (TRY (asm_simp_tac arith_ss [] >> NO_TAC)) >>
  (qspec_then `s.pc` mp_tac (Q.GEN `x` lo_pc)) >>
  (impl_tac >- asm_simp_tac arith_ss []) >>
  (strip_tac) >>
  (asm_rewrite_tac [])
QED

(* ---- From the control block to the VM's state in registers ---- *)

Theorem trel_kcb:
  kcb p k s t.mem /\ t.r 7w = k + 40w /\ t.r 6w = mword t.mem (k + 8w) /\ t.h 1w = mword t.mem (k + 12w) /\
    t.h 0w = mword t.mem (k + 32w) /\ t.h 2w = mword t.mem (k + 36w) /\ aligned 2 k /\ p.mem_size < 2 ** 32 /\
    (!i x. i < p.mem_size /\ x < 128 ==> t.h 0w + n2w i <> t.r 7w + n2w x) ==> trel p s t
Proof
  (strip_tac) >>
  (rewrite_tac [trel_def, thumb_regs_def, mem_ok_def]) >>
  (fs [kcb_def]) >>
  (rpt conj_tac) >>
  (TRY (qpat_x_assum `aligned 2 k` mp_tac >> rewrite_tac [alignmentTheory.aligned_extract] >> BBLAST_TAC >> NO_TAC)) >>
  (TRY (SPEC_TAC (``n2w s.fuel : word64``, ``F0 : word64``) >> BBLAST_TAC >> NO_TAC)) >>
  (TRY (fs [] >> NO_TAC)) >>
  (rpt strip_tac) >>
  (qpat_x_assum `!i x. _` (qspecl_then [`k'`, `x`] mp_tac)) >>
  (fs []) >>
  (simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [])
QED

(* ---- Code that nothing wrote to ---- *)

Theorem code_keep:
  !is a. code_at M a is /\ (!j. j < 2 * LENGTH is ==> M' (a + n2w j) = M (a + n2w j)) ==> code_at M' a is
Proof
  Induct >> simp [code_at_def] >> rpt gen_tac >> strip_tac >> conj_tac
  >- (fs [half_at_def] >> `M' (a + 0w) = M (a + 0w) /\ M' (a + 1w) = M (a + 1w)` by (conj_tac >> first_x_assum irule >> simp []) >>
      fs [])
  >> first_x_assum irule >> asm_rewrite_tac [] >> rpt strip_tac >> first_x_assum (qspec_then `j + 2` mp_tac) >>
  asm_simp_tac arith_ss [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w, arithmeticTheory.ADD1]
QED

Theorem in_r_mono:
  in_r a n z /\ n <= m ==> in_r a m z
Proof
  rw [in_r_def]
QED

Theorem in_r_off:
  x < n /\ n < 2 ** 32 ==> in_r (a : word32) n (a + n2w x)
Proof
  rw [in_r_def, wordsTheory.w2n_n2w]
QED

(* ---- The run from the loads to 47, the leave ---- *)

Theorem load_split2:
  load_code n = ld_ops ++ [TBcc F 27w] ++ (li7_ops 2w (n2w n) ++ [TCmp 0w 2w]) ++ [TBcc T 18w] ++ jr_disp7 30w
Proof
  rewrite_tac [load_code_def, ld_ops_def, GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]
QED

Theorem load_parts:
  code_at M (base + 12w) (load_code n) ==>
  code_at M (base + 12w) ld_ops /\ half_at M (base + 36w) (tenc (TBcc F 27w)) /\
  code_at M (base + 38w) (li7_ops 2w (n2w n) ++ [TCmp 0w 2w]) /\ half_at M (base + 54w) (tenc (TBcc T 18w)) /\
  code_at M (base + 56w) (jr_disp7 30w)
Proof
  rewrite_tac [load_split2, code_at_append, listTheory.LENGTH_APPEND, listTheory.LENGTH, li7_len, ld_ops_def, code_at_def] >>
  simp_tac arith_ss [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> rpt strip_tac >> asm_rewrite_tac []
QED

Theorem pc_lt:
  (31 >< 0) (n2w x : word64) = (y : word32) /\ (63 >< 32) (n2w x : word64) = 0w : word32 /\ x < 2 ** 64 /\
  ~(n2w n <=+ y) /\ n < 2 ** 32 ==> x < n /\ x < 2 ** 32 /\ y = n2w x
Proof
  strip_tac >>
  `(n2w x : word64) <+ n2w (2 ** 32)`
    by (qpat_x_assum `(63 >< 32) _ = _` mp_tac >> SPEC_TAC (``n2w x : word64``, ``w : word64``) >> simp [] >> BBLAST_TAC) >>
  `x < 2 ** 32` by (pop_assum mp_tac >> fs [wordsTheory.WORD_LO, wordsTheory.w2n_n2w]) >>
  `y = n2w x` by (qpat_x_assum `_ = y` (SUBST1_TAC o SYM) >> rw [wordsTheory.word_extract_n2w, bitTheory.BITS_THM2]) >>
  fs [wordsTheory.WORD_LS, wordsTheory.w2n_n2w]
QED

(* follow field equations back through record updates, a bounded number of times *)
Theorem mword_keep:
  (!j. j < 4 ==> M' (a + n2w j) = M (a + n2w j)) ==> mword M' a = mword M a
Proof
  strip_tac >> rw [mword_def] >>
  `M' (a + 0w) = M (a + 0w) /\ M' (a + 1w) = M (a + 1w) /\ M' (a + 2w) = M (a + 2w) /\ M' (a + 3w) = M (a + 3w)`
    by (rpt conj_tac >> first_x_assum irule >> simp []) >> fs []
QED

Theorem mword_in:
  (!z. in_r k 40 z ==> M' z = M z) /\ x + 4 <= 40 ==> mword M' (k + n2w x) = mword M (k + n2w x)
Proof
  strip_tac >> match_mp_tac mword_keep >> rpt strip_tac >> first_x_assum irule >>
   rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> irule in_r_off >> asm_simp_tac arith_ss []
QED

val chase =
  asm_rewrite_tac [] >> TRY (simp_tac (srw_ss()) [] >> asm_rewrite_tac []) >>
  TRY (simp_tac (srw_ss()) [] >> asm_rewrite_tac []) >> TRY (simp_tac (srw_ss()) [] >> asm_rewrite_tac []) >>
  TRY (simp_tac (srw_ss()) [] >> asm_rewrite_tac []);

Theorem core:
  call_lay p base loc k sp ts.mem /\ ts.pc = base + 12w /\ ts.r 0w = k /\ kcb p k s ts.mem /\ s.stat = Running ==>
    ?ts' j s'. treach ts ts' /\ ts'.pc = base + 94w /\ run fo host j p s (w : 'w) = (s', w) /\ s'.stat = Running /\
               kcb p k s' ts'.mem /\ !z. ts'.mem z <> ts.mem z ==> wr p k ts.mem z \/ in_r k 16 z
Proof
  (strip_tac) >>
  (`hw_at ts.mem base (shared p.code_len) /\ aligned 2 k /\ p.code_len < 2 ** 32` by fs [call_lay_def]) >>
  (drule shared_parts) >>
  (strip_tac) >>
  (`code_at ts.mem ts.pc (load_code p.code_len)` by asm_rewrite_tac []) >>
  (drule load_parts) >>
  (strip_tac) >>
  (`code_at ts.mem ts.pc ld_ops` by asm_rewrite_tac []) >>
  (drule_all ld_run) >>
  (strip_tac) >>
  (qabbrev_tac `t1 = trun ld_ops ts`) >>
  (`trun ld_ops ts = t1` by simp [Abbr `t1`]) >>
  (`half_at t1.mem t1.pc (tenc (TBcc F 27w))`
     by (`t1.pc = base + 36w` by (asm_rewrite_tac [] >> simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) []) >> asm_rewrite_tac [])) >>
  (drule_all bcc_run) >>
  (strip_tac) >>
  ((* out: the pc's high word is not 0 *)
   reverse (Cases_on `mword ts.mem (k + 4w) = 0w`)
   >- (qexistsl_tac [`trun (ld_ops ++ [TBcc F 27w]) ts`, `0`, `s`] >>
       `truns (ld_ops ++ [TBcc F 27w]) ts` by asm_rewrite_tac [truns_append] >>
       asm_rewrite_tac [trun_append, run_def] >> rpt conj_tac
       >- (rewrite_tac [treach_def] >> qexists_tac `ld_ops ++ [TBcc F 27w]` >> asm_rewrite_tac [trun_append])
       >- (fs [bcc_offs] >> simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [])
       >> fs [])) >>
  (qabbrev_tac `t2 = trun [TBcc F 27w] t1`) >>
  (`trun [TBcc F 27w] t1 = t2` by simp [Abbr `t2`]) >>
  (`t2 = t1 with pc := t1.pc + 2w` by fs []) >>
  (qpat_x_assum `t2 = t1 with pc := if _ then _ else _` kall_tac) >>
  (`code_at t2.mem t2.pc (li7_ops 2w (n2w p.code_len) ++ [TCmp 0w 2w])`
     by (asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac [] >>
         `ts.pc + 24w + 2w = base + 38w` by (asm_rewrite_tac [] >> simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) []) >>
         asm_rewrite_tac [])) >>
  (drule mid_run) >>
  (strip_tac) >>
  (qabbrev_tac `t3 = trun (li7_ops 2w (n2w p.code_len) ++ [TCmp 0w 2w]) t2`) >>
  (`trun (li7_ops 2w (n2w p.code_len) ++ [TCmp 0w 2w]) t2 = t3` by simp [Abbr `t3`]) >>
  (`t3.pc = base + 54w /\ t3.mem = ts.mem`
     by (conj_tac
             >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac [] >>
                 simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [])
             >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac [])) >>
  (`half_at t3.mem t3.pc (tenc (TBcc T 18w))`
     by (qpat_assum `t3.pc = base + 54w` (fn th => rewrite_tac [th]) >> qpat_assum `t3.mem = ts.mem` (fn th => rewrite_tac [th]) >> asm_rewrite_tac [])) >>
  (`t3.c_ok` by asm_rewrite_tac []) >>
  (drule_all bcc_run) >>
  (strip_tac) >>
  ((* out: the pc's low word is code_len or more *)
   Cases_on `t3.c`
   >- (`trun [TBcc T 18w] t3 = t3 with pc := t3.pc + 40w`
         by (qpat_x_assum `trun [TBcc T 18w] t3 = t3 with pc := if _ then _ else _` (fn th => rewrite_tac [th]) >>
                 qpat_x_assum `t3.c` (fn th => rewrite_tac [th]) >> rewrite_tac [bcc_offs] >>
                 simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) []) >>
       `treach ts t1 /\ treach t1 t2 /\ treach t2 t3 /\ treach t3 (t3 with pc := t3.pc + 40w)`
         by (rpt conj_tac
                 >- (qpat_assum `trun ld_ops ts = t1` (SUBST1_TAC o SYM) >> irule truns_reach >> first_assum ACCEPT_TAC)
                 >- (qpat_assum `trun [TBcc F 27w] t1 = t2` (SUBST1_TAC o SYM) >> irule truns_reach >> first_assum ACCEPT_TAC)
                 >- (qpat_assum `trun (li7_ops _ _ ++ _) t2 = t3` (SUBST1_TAC o SYM) >> irule truns_reach >>
                     first_assum ACCEPT_TAC)
                 >> qpat_assum `trun [TBcc T 18w] t3 = t3 with pc := t3.pc + 40w` (SUBST1_TAC o SYM) >>
                 irule truns_reach >> first_assum ACCEPT_TAC) >>
       `treach ts (t3 with pc := t3.pc + 40w)` by (irule treach_trans >> qexists_tac `t3` >> conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                 irule treach_trans >> qexists_tac `t2` >> conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                 irule treach_trans >> qexists_tac `t1` >> conj_tac >> first_assum ACCEPT_TAC) >>
       qexistsl_tac [`t3 with pc := t3.pc + 40w`, `0`, `s`] >> rpt conj_tac
       >- first_assum ACCEPT_TAC
       >- (simp_tac (srw_ss()) [] >> qpat_assum `t3.pc = base + 54w` (fn th => rewrite_tac [th]) >>
           simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [])
       >- simp_tac (srw_ss()) [run_def]
       >- first_assum ACCEPT_TAC
       >> simp_tac (srw_ss()) [] >> qpat_assum `t3.mem = ts.mem` (fn th => rewrite_tac [th]) >> asm_rewrite_tac [])) >>
  ((* in: to the pc's block *)
   `(31 >< 0) (n2w s.pc : word64) = mword ts.mem k /\ (63 >< 32) (n2w s.pc : word64) = 0w : word32 /\ s.pc < 2 ** 64`
     by (qpat_assum `kcb p k s ts.mem` (strip_assume_tac o REWRITE_RULE [kcb_def]) >> rpt conj_tac
             >- (CONV_TAC SYM_CONV >> first_assum ACCEPT_TAC)
             >- (qpat_x_assum `mword ts.mem (k + 4w) = (63 >< 32) _` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC)
             >> first_assum ACCEPT_TAC)) >>
  (`~(n2w p.code_len <=+ mword ts.mem k)` by (qpat_x_assum `~t3.c` mp_tac >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac [])) >>
  (drule_all pc_lt) >>
  (strip_tac) >>
  (qabbrev_tac `t4 = trun [TBcc T 18w] t3`) >>
  (`trun [TBcc T 18w] t3 = t4` by simp [Abbr `t4`]) >>
  (`t4.pc = base + 56w /\ t4.mem = ts.mem /\ t4.r 0w = n2w s.pc /\ t4.r 6w = mword ts.mem (k + 8w) /\ t4.r 7w = k + 40w /\
    t4.h 0w = mword ts.mem (k + 32w) /\ t4.h 1w = mword ts.mem (k + 12w) /\ t4.h 2w = mword ts.mem (k + 36w)`
     by (qunabbrev_tac `t4` >>
             qpat_x_assum `trun [TBcc T 18w] t3 = t3 with pc := if _ then _ else _` (fn th => rewrite_tac [th]) >>
             qpat_assum `~t3.c` (fn th => rewrite_tac [th]) >> simp_tac (srw_ss()) [] >>
             qpat_assum `t3.pc = base + 54w` (fn th => rewrite_tac [th]) >>
             qpat_assum `t3.mem = ts.mem` (fn th => rewrite_tac [th]) >>
             TRY (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >> TRY (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >>
             TRY (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >> TRY (simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) []))) >>
  (`tlay p base loc 39 54 t4` by (qpat_x_assum `call_lay _ _ _ _ _ _` mp_tac >> rewrite_tac [call_lay_def] >> strip_tac >>
                                   first_x_assum irule >> asm_rewrite_tac [])) >>
  (`jr_tab p base loc 54 t4 /\ aligned 1 base`
     by (qpat_assum `tlay p base loc 39 54 t4` (strip_assume_tac o REWRITE_RULE [tlay_def]) >> conj_tac >>
             first_assum ACCEPT_TAC)) >>
  (`code_at t4.mem t4.pc (jr_disp7 30w)` by asm_rewrite_tac []) >>
  (qspecl_then [`p`, `base`, `loc`, `t4`, `s.pc`] mp_tac (Q.GENL [`p`, `base`, `loc`, `t`, `i`] tab_jump)) >>
  (impl_tac >- asm_rewrite_tac []) >>
  (strip_tac) >>
  (qabbrev_tac `t5 = trun is t4`) >>
  (`trun is t4 = t5` by simp [Abbr `t5`]) >>
  (`trel p s t5`
     by (match_mp_tac (Q.INST [`t` |-> `t5`] trel_kcb) >>
             qpat_assum `call_lay _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [call_lay_def]) >> asm_rewrite_tac [] >>
             TRY (simp_tac (srw_ss()) [] >> asm_rewrite_tac []) >> TRY (simp_tac (srw_ss()) [] >> asm_rewrite_tac []) >>
             TRY (simp_tac (srw_ss()) [] >> asm_rewrite_tac []) >>
             qpat_x_assum `!i x. _ ==> mword ts.mem (k + 32w) + n2w i <> k + 40w + n2w x` mp_tac >>
             rpt (pop_assum kall_tac) >> rpt strip_tac >> first_x_assum (qspecl_then [`i`, `x`] mp_tac) >>
             asm_rewrite_tac [] >> metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC])) >>
  (`tarrive p base loc s t5 /\ tlay p base loc 39 54 t5`
     by (`t5.mem = ts.mem /\ t5.r 7w = k + 40w /\ t5.h 0w = mword ts.mem (k + 32w)`
               by (asm_rewrite_tac [] >>
                       TRY (simp_tac (srw_ss()) [] >> asm_rewrite_tac []) >> TRY (simp_tac (srw_ss()) [] >> asm_rewrite_tac []) >>
                       TRY (simp_tac (srw_ss()) [] >> asm_rewrite_tac [])) >>
             conj_tac
             >- (rewrite_tac [tarrive_def] >> rpt conj_tac >> first_assum ACCEPT_TAC)
             >> qpat_assum `call_lay _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [call_lay_def]) >>
             qpat_x_assum `!t. _ ==> tlay p base loc 39 54 t` irule >>
             qpat_assum `t5.mem = ts.mem` (fn th => rewrite_tac [th]) >> asm_rewrite_tac [])) >>
  (qspecl_then [`s.fuel`, `s`, `t5`, `w`] mp_tac (Q.INST [`x` |-> `39`, `tb` |-> `54`] blocks_run)) >>
  (impl_tac >- asm_rewrite_tac []) >>
  (disch_then (qx_choosel_then [`j`, `s1`, `t6`] strip_assume_tac)) >>
  (`t6.pc = base + 78w /\ t6.r 7w = k + 40w /\ t6.h 0w = mword ts.mem (k + 32w) /\ s1.pc < p.code_len /\ s1.stat = Running /\
    trel p s1 t6 /\ t6.r 0w = n2w s1.pc`
     by (qpat_assum `thand _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [thand_def]) >>
             qpat_assum `twrites _ _ _` (strip_assume_tac o REWRITE_RULE [twrites_def]) >>
             rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >>
             asm_rewrite_tac [] >>
             TRY (simp_tac (srw_ss()) [] >> asm_rewrite_tac []) >> TRY (simp_tac (srw_ss()) [] >> asm_rewrite_tac []) >>
             TRY (simp_tac (srw_ss()) [] >> asm_rewrite_tac []))) >>
  ((* what the blocks changed *)
   `!z. t6.mem z <> ts.mem z ==> wr p k ts.mem z`
     by (rpt strip_tac >> qpat_assum `twrites _ _ _` (strip_assume_tac o REWRITE_RULE [twrites_def]) >>
             `t5.mem = ts.mem /\ t5.r 7w = k + 40w /\ t5.h 0w = mword ts.mem (k + 32w)` by chase >>
             qpat_x_assum `!y. t6.mem y <> t5.mem y ==> _` (qspec_then `z` mp_tac) >> asm_rewrite_tac [wr_def])) >>
  (`!z. ~wr p k ts.mem z ==> t6.mem z = ts.mem z` by metis_tac []) >>
  (`code_at t6.mem t6.pc exit_code`
     by (qpat_assum `t6.pc = base + 78w` (fn th => rewrite_tac [th]) >>
             match_mp_tac (Q.INST [`M` |-> `ts.mem`, `M'` |-> `t6.mem`] code_keep) >> conj_tac
             >- (qpat_assum `call_lay _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [call_lay_def]) >>
                 drule shared_parts >> strip_tac >> first_assum ACCEPT_TAC)
             >> `LENGTH exit_code = 8` by simp [exit_code_def] >>
             pop_assum (fn th => rewrite_tac [th]) >> qx_gen_tac `jj` >> strip_tac >>
             qpat_x_assum `!z. ~wr p k ts.mem z ==> _` irule >>
             qpat_assum `call_lay _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [call_lay_def]) >>
             `in_r base 108 (base + 78w + n2w jj)`
               by (rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
                       irule in_r_off >> asm_simp_tac arith_ss []) >>
             strip_tac >> qpat_x_assum `!z. wr p k ts.mem z ==> _` (qspec_then `base + 78w + n2w jj` mp_tac) >>
             asm_rewrite_tac [])) >>
  (qspecl_then [`t6`, `k`] mp_tac (Q.GENL [`ts`, `k`] exit_run)) >>
  (impl_tac >- (asm_rewrite_tac [] >> qpat_assum `call_lay _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [call_lay_def]) >>
                asm_rewrite_tac [])) >>
  (strip_tac) >>
  (qexistsl_tac [`trun exit_code t6`, `j`, `s1`]) >>
  (asm_rewrite_tac []) >>
  (rpt conj_tac) >>
  (`treach ts t1 /\ treach t1 t2 /\ treach t2 t3 /\ treach t3 t4 /\ treach t4 t5`
     by (rpt conj_tac
             >- (qpat_assum `trun ld_ops ts = t1` (SUBST1_TAC o SYM) >> irule truns_reach >> first_assum ACCEPT_TAC)
             >- (qpat_assum `trun [TBcc F 27w] t1 = t2` (SUBST1_TAC o SYM) >> irule truns_reach >> first_assum ACCEPT_TAC)
             >- (qpat_assum `trun (li7_ops _ _ ++ _) t2 = t3` (SUBST1_TAC o SYM) >> irule truns_reach >>
                 first_assum ACCEPT_TAC)
             >- (qpat_assum `trun [TBcc T 18w] t3 = t4` (SUBST1_TAC o SYM) >> irule truns_reach >> first_assum ACCEPT_TAC)
             >> qpat_assum `trun is t4 = t5` (SUBST1_TAC o SYM) >> irule truns_reach >> first_assum ACCEPT_TAC)) >>
  (`treach ts (trun exit_code t6)`
     by (irule treach_trans >> qexists_tac `t6` >> conj_tac
             >- (irule treach_trans >> qexists_tac `t5` >> conj_tac
                 >- (irule treach_trans >> qexists_tac `t4` >> conj_tac
                     >- (irule treach_trans >> qexists_tac `t3` >> conj_tac
                         >- (irule treach_trans >> qexists_tac `t2` >> conj_tac
                             >- (irule treach_trans >> qexists_tac `t1` >> conj_tac >> first_assum ACCEPT_TAC)
                             >> first_assum ACCEPT_TAC)
                         >> first_assum ACCEPT_TAC)
                     >> first_assum ACCEPT_TAC)
                 >> first_assum ACCEPT_TAC)
             >> irule truns_reach >> first_assum ACCEPT_TAC)) >>
  (`!z. in_r k 40 z ==> t6.mem z = ts.mem z`
     by (rpt strip_tac >> qpat_x_assum `!z. ~wr p k ts.mem z ==> _` irule >>
             qpat_assum `call_lay _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [call_lay_def]) >>
             strip_tac >> qpat_x_assum `!z. wr p k ts.mem z ==> _` (qspec_then `z` mp_tac) >> asm_rewrite_tac [])) >>
  (`(trun exit_code t6).mem = kw4 t6.mem k (t6.r 0w) 0w (t6.r 6w) (t6.h 1w)` by asm_rewrite_tac [kw4_def]) >>
  (qpat_x_assum `(trun exit_code t6).mem = write_word _ _ _` kall_tac) >>
  (rpt conj_tac) >>
  (TRY (first_assum ACCEPT_TAC >> NO_TAC)) >>
  (TRY (asm_rewrite_tac [] >> simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [] >> NO_TAC)) >>
  (TRY (rpt strip_tac >> Cases_on `in_r k 16 z` >> asm_rewrite_tac [] >> TRY disj1_tac >>
        qpat_x_assum `!z. t6.mem z <> ts.mem z ==> wr p k ts.mem z` irule >>
        qpat_x_assum `_ z <> ts.mem z` mp_tac >> rewrite_tac [GSYM kw4_def] >>
        asm_simp_tac std_ss [kw4_away] >> NO_TAC)) >>
  ((* the control block *)
   asm_rewrite_tac []) >>
  (rewrite_tac [GSYM kw4_def] >>
   mp_tac (Q.INST [`t` |-> `t6`, `s` |-> `s1`] kcb_exit) >> qpat_assum `t6.r 0w = n2w s1.pc` (fn th => rewrite_tac [th]) >>
   disch_then match_mp_tac) >>
  (asm_rewrite_tac []) >>
  (rpt conj_tac) >>
  (TRY (`t6.r 0w = n2w s1.pc` by first_assum ACCEPT_TAC >> NO_TAC)) >>
  (qpat_assum `call_lay _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [call_lay_def])) >>
  (qpat_assum `kcb p k s ts.mem` (strip_assume_tac o REWRITE_RULE [kcb_def])) >>
  (TRY (first_assum ACCEPT_TAC >> NO_TAC)) >>
  (TRY (match_mp_tac k_off_away >> rpt conj_tac >> EVAL_TAC >> NO_TAC)) >>
  (TRY (irule arithmeticTheory.LESS_TRANS >> qexists_tac `p.code_len` >> asm_rewrite_tac [] >> NO_TAC)) >>
  (TRY (match_mp_tac mword_in >> conj_tac >- first_assum ACCEPT_TAC >> EVAL_TAC >> NO_TAC)) >>
  (TRY (irule EQ_TRANS >> qexists_tac `mword ts.mem (k + 36w)` >> conj_tac
        >- (match_mp_tac mword_in >> conj_tac >- first_assum ACCEPT_TAC >> EVAL_TAC) >>
        first_assum ACCEPT_TAC >> NO_TAC)) >>
  ((rpt strip_tac >>
        `wr p k ts.mem (mword ts.mem (k + 32w) + n2w i)`
          by (rewrite_tac [wr_def] >> disj2_tac >> qexists_tac `i` >> asm_rewrite_tac []) >>
        qpat_assum `!z. wr p k ts.mem z ==> _` drule >> strip_tac >>
        `in_r k 40 (mword ts.mem (k + 32w) + n2w i)`
          by (match_mp_tac (Q.INST [`n` |-> `16`] in_r_mono) >> conj_tac >- first_assum ACCEPT_TAC >>
                  simp_tac arith_ss []) >>
        qpat_x_assum `~in_r k 40 _` mp_tac >> asm_rewrite_tac []))
QED

(* ---- The abstract state of a machine state ---- *)

Definition tof_def:
  tof (ms : m0_state) =
    <| r := (\i. ms.REG (lr i)); h := (\k. ms.REG (hr k)); r12 := ms.REG RName_12; mem := ms.MEM; c := ms.PSR.C;
       c_ok := F; pc := ms.REG RName_PC |>
End

Theorem tabs_tof:
  tabs ms (tof ms)
Proof
  rw [tabs_def, tof_def]
QED

Theorem tabs_regs:
  tabs ms ts ==>
    ms.REG RName_0 = ts.r 0w /\ ms.REG RName_1 = ts.r 1w /\ ms.REG RName_2 = ts.r 2w /\ ms.REG RName_3 = ts.r 3w /\
    ms.REG RName_4 = ts.r 4w /\ ms.REG RName_5 = ts.r 5w /\ ms.REG RName_6 = ts.r 6w /\ ms.REG RName_7 = ts.r 7w /\
    ms.REG RName_8 = ts.h 0w /\ ms.REG RName_9 = ts.h 1w /\ ms.REG RName_10 = ts.h 2w /\ ms.REG RName_11 = ts.h 3w /\
    ms.MEM = ts.mem /\ ms.REG RName_PC = ts.pc
Proof
  rewrite_tac [tabs_def, GSYM lr_eqs, GSYM hr_eqs] >> strip_tac >> asm_rewrite_tac []
QED

Theorem tkeep_regs:
  tkeep ms ms' ==> ms'.REG RName_SP_main = ms.REG RName_SP_main /\ ms'.REG RName_LR = ms.REG RName_LR
Proof
  rw [tkeep_def] >> first_x_assum irule >> rw [] >> metis_tac [lr_not, hr_not]
QED

Theorem lift:
  thumb_ok ms /\ truns is (tof ms) ==>
  ?ms'. RTC m0_next ms ms' /\ thumb_ok ms' /\ tabs ms' (trun is (tof ms)) /\ tkeep ms ms'
Proof
  strip_tac >> qspecl_then [`is`, `tof ms`, `ms`] mp_tac truns_correct >> asm_simp_tac std_ss [tabs_tof] >>
   strip_tac >> qexists_tac `ms'` >> asm_rewrite_tac [] >> metis_tac [arithmeticTheory.NRC_RTC]
QED

Theorem his_run:
  code_at t.mem t.pc his ==>
    truns his t /\ (trun his t).pc = t.pc + 8w /\ (trun his t).mem = t.mem /\ (trun his t).h = t.h /\
    (trun his t).r 0w = t.r 0w /\ (trun his t).r 4w = t.h 0w /\ (trun his t).r 5w = t.h 1w /\
    (trun his t).r 6w = t.h 2w /\ (trun his t).r 7w = t.h 3w
Proof
  (strip_tac) >>
  (fs [his_def, code_at_def]) >>
  (run_tac) >>
  (full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws))
QED

Theorem los_run:
  code_at t.mem t.pc los ==>
    truns los t /\ (trun los t).pc = t.pc + 8w /\ (trun los t).mem = t.mem /\ (trun los t).r = t.r /\
    (trun los t).h 0w = t.r 4w /\ (trun los t).h 1w = t.r 5w /\ (trun los t).h 2w = t.r 6w /\ (trun los t).h 3w = t.r 7w
Proof
  (strip_tac) >>
  (fs [los_def, code_at_def]) >>
  (run_tac) >>
  (full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws))
QED

(* ---- The layout and the control block do not depend on the stack ---- *)

Theorem hw_keep:
  !hs a. hw_at M a hs /\ (!j. j < 2 * LENGTH hs ==> M' (a + n2w j) = M (a + n2w j)) ==> hw_at M' a hs
Proof
  Induct >> simp [hw_at_def] >> rpt gen_tac >> strip_tac >> conj_tac
  >- (fs [half_at_def] >> `M' (a + 0w) = M (a + 0w) /\ M' (a + 1w) = M (a + 1w)` by (conj_tac >> first_x_assum irule >> simp []) >>
      fs [])
  >> first_x_assum irule >> asm_rewrite_tac [] >> rpt strip_tac >> first_x_assum (qspec_then `j + 2` mp_tac) >>
  asm_simp_tac arith_ss [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w, arithmeticTheory.ADD1]
QED

Theorem shared_len:
  LENGTH (shared n) = 54
Proof
  simp [shared_def, his_def, los_def, exit_code_def, load_code_def, li7_len, jr_disp7_def, listTheory.LENGTH_APPEND]
QED

val wsimp = TRY (rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]) >> irule in_r_off >>
            asm_simp_tac arith_ss [];

Theorem kcb_keep:
  kcb p k s M /\ mword M' k = mword M k /\ mword M' (k + 4w) = mword M (k + 4w) /\ mword M' (k + 8w) = mword M (k + 8w) /\
    mword M' (k + 12w) = mword M (k + 12w) /\ mword M' (k + 32w) = mword M (k + 32w) /\ mword M' (k + 36w) = mword M (k + 36w) /\
    (!j. j < 16 ==> mword M' (k + 40w + n2w (8 * j)) = mword M (k + 40w + n2w (8 * j)) /\
                    mword M' (k + 40w + n2w (8 * j + 4)) = mword M (k + 40w + n2w (8 * j + 4))) /\
    (!j. j < p.mem_size ==> M' (mword M (k + 32w) + n2w j) = M (mword M (k + 32w) + n2w j)) ==>
    kcb p k s M'
Proof
  (strip_tac) >>
  (qpat_x_assum `kcb _ _ _ _` (strip_assume_tac o REWRITE_RULE [kcb_def])) >>
  (rewrite_tac [kcb_def]) >>
  (asm_rewrite_tac []) >>
  (rpt strip_tac) >>
  (res_tac) >>
  (asm_rewrite_tac [])
QED

Theorem stack_keep:
  call_lay p base loc k sp M /\ kcb p k s M /\ (!z. ~in_r (sp - 36w) 36 z ==> M' z = M z) ==>
    call_lay p base loc k sp M' /\ kcb p k s M' /\ !z. wr p k M' z = wr p k M z
Proof
  (strip_tac) >>
  (`!x. in_r k 40 x ==> M' x = M x` by metis_tac [call_lay_def]) >>
  (`!x. wr p k M x ==> M' x = M x` by metis_tac [call_lay_def]) >>
  (`!x. in_r base 108 x ==> M' x = M x` by metis_tac [call_lay_def]) >>
  (`!a. (!j. j < 4 ==> in_r k 40 (a + n2w j)) ==> mword M' a = mword M a` by (rpt strip_tac >> irule mword_keep >> metis_tac [])) >>
  (`!a. (!j. j < 4 ==> wr p k M (a + n2w j)) ==> mword M' a = mword M a` by (rpt strip_tac >> irule mword_keep >> metis_tac [])) >>
  (`mword M' k = mword M k /\ mword M' (k + 4w) = mword M (k + 4w) /\ mword M' (k + 8w) = mword M (k + 8w) /\
    mword M' (k + 12w) = mword M (k + 12w) /\ mword M' (k + 32w) = mword M (k + 32w) /\ mword M' (k + 36w) = mword M (k + 36w)`
     by (rpt conj_tac >> qpat_x_assum `!a. (!j. j < 4 ==> in_r k 40 _) ==> _` irule >> rw [] >> wsimp)) >>
  (`!j. j < 16 ==> mword M' (k + 40w + n2w (8 * j)) = mword M (k + 40w + n2w (8 * j)) /\
                   mword M' (k + 40w + n2w (8 * j + 4)) = mword M (k + 40w + n2w (8 * j + 4))`
     by (rpt strip_tac >> qpat_x_assum `!a. (!j. j < 4 ==> wr p k M _) ==> _` irule >> rw [wr_def] >> disj1_tac >>
         FIRST [qexists_tac `8 * j + j'` >>
                  asm_simp_tac arith_ss [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> NO_TAC,
                qexists_tac `8 * j + 4 + j'` >>
                  asm_simp_tac arith_ss [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> NO_TAC])) >>
  (`!z. wr p k M' z = wr p k M z` by rw [wr_def]) >>
  (rpt conj_tac) >>
  (TRY (first_assum ACCEPT_TAC)) >>
  (TRY (irule kcb_keep >> qexists_tac `M` >> asm_rewrite_tac [] >> rpt strip_tac >>
        qpat_x_assum `!x. wr p k M x ==> _` irule >> rewrite_tac [wr_def] >> disj2_tac >> qexists_tac `j` >>
        asm_rewrite_tac [] >> NO_TAC)) >>
  (fs [call_lay_def] >> rpt conj_tac) >>
  (TRY (irule hw_keep >> qexists_tac `M` >> asm_rewrite_tac [shared_len] >> rpt strip_tac >> first_x_assum irule >>
        wsimp >> NO_TAC)) >>
  (TRY (rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac [] >> metis_tac [] >> NO_TAC)) >>
  (TRY (metis_tac [] >> NO_TAC))
QED

(* ---- Entry and leave on the model ---- *)

Theorem stk_append:
  !l1 l2 a. stk m a (l1 ++ l2) <=> stk m a l1 /\ stk m (a + n2w (4 * LENGTH l1)) l2
Proof
  Induct >> rw [stk_def, arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w,
                wordsTheory.WORD_ADD_ASSOC] >> metis_tac []
QED

Theorem stk_keep:
  !l a. stk M a l /\ (!j. j < 4 * LENGTH l ==> M' (a + n2w j) = M (a + n2w j)) ==> stk M' a l
Proof
  Induct >> simp [stk_def] >> rpt gen_tac >> strip_tac >> conj_tac
  >- (`mword M' a = mword M a` suffices_by (strip_tac >> fs []) >> irule mword_keep >> rpt strip_tac >>
      first_x_assum irule >> asm_simp_tac arith_ss [])
  >> first_x_assum irule >> asm_rewrite_tac [] >> rpt strip_tac >> first_x_assum (qspec_then `j + 4` mp_tac) >>
  asm_simp_tac arith_ss [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w, arithmeticTheory.ADD1]
QED

Theorem stack_in:
  (in_r (sp - 20w) 20 z ==> in_r (sp - 36w) 36 z) /\ (in_r (sp - 20w - 16w) 16 z ==> in_r (sp - 36w) 36 z) /\
  (j < 36 ==> in_r (sp - 36w) 36 (sp - 36w + n2w j))
Proof
  `!a. (in_r (a : word32) 36 z <=> z - a <+ 36w)` by rw [in_r_def, wordsTheory.WORD_LO] >>
   rpt conj_tac >> rpt strip_tac
   >- (fs [in_r_n] >> qpat_x_assum `_ <+ 20w` mp_tac >> BBLAST_TAC)
   >- (fs [in_r_n] >> qpat_x_assum `_ <+ 16w` mp_tac >> BBLAST_TAC)
   >> irule in_r_off >> asm_simp_tac arith_ss []
QED

Theorem split9:
  !a b c d e f g h i. [a; b; c; d; e; f; g; h; i] = [a; b; c; d] ++ [e; f; g; h; i : 'a]
Proof
  rewrite_tac [listTheory.APPEND]
QED

fun specregs pat regs =
  qpat_x_assum pat (fn th => strip_assume_tac (SIMP_RULE (srw_ss()) [] (LIST_CONJ (map (fn r => SPEC r th) regs))));
val allregs = [``RName_0``, ``RName_LR``, ``RName_4``, ``RName_5``, ``RName_6``, ``RName_7``, ``RName_8``, ``RName_9``,
               ``RName_10``, ``RName_11``];

(* the facts a tsem run gives about the model's state after it, without the conditional frame lemmas *)

val runfin = asm_rewrite_tac [] >> simp_tac (srw_ss()) [tof_def, lr_eqs, hr_eqs] >> asm_rewrite_tac [] >>
             simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [];
fun runby tabs_pat tkeep_pat =
  qpat_x_assum tabs_pat (strip_assume_tac o MATCH_MP tabs_regs) >>
  qpat_x_assum tkeep_pat (strip_assume_tac o MATCH_MP tkeep_regs) >> runfin;

Theorem entry_run:
  thumb_ok ms /\ ms.REG RName_PC = base /\ ms.REG RName_SP_main = sp /\ aligned 2 sp /\
    half_at ms.MEM base ^push5 /\ code_at ms.MEM (base + 2w) his /\ half_at ms.MEM (base + 10w) ^push4 /\
    (!z. in_r (sp - 36w) 36 z ==> ~in_r base 108 z) ==>
    ?ms3. RTC m0_next ms ms3 /\ thumb_ok ms3 /\ ms3.REG RName_PC = base + 12w /\ ms3.REG RName_SP_main = sp - 36w /\
          ms3.REG RName_0 = ms.REG RName_0 /\ ms3.REG RName_LR = ms.REG RName_LR /\
          ms3.REG RName_8 = ms.REG RName_8 /\ ms3.REG RName_9 = ms.REG RName_9 /\ ms3.REG RName_10 = ms.REG RName_10 /\
          ms3.REG RName_11 = ms.REG RName_11 /\
          stk ms3.MEM (sp - 36w) (MAP ms.REG [RName_8; RName_9; RName_10; RName_11; RName_4; RName_5; RName_6; RName_7; RName_LR]) /\
          !z. ~in_r (sp - 36w) 36 z ==> ms3.MEM z = ms.MEM z
Proof
  (strip_tac) >>
  (qspec_then `ms` mp_tac (Q.GEN `ms` push5_step)) >>
  (impl_tac >- fs []) >>
  (disch_then (qx_choose_then `ms1` strip_assume_tac)) >>
  (`!z. in_r base 108 z ==> ms1.MEM z = ms.MEM z` by metis_tac [stack_in]) >>
  (`code_at ms1.MEM (base + 2w) his /\ half_at ms1.MEM (base + 10w) ^push4`
     by (conj_tac
         >- (irule code_keep >> qexists_tac `ms.MEM` >> asm_rewrite_tac [his_def, listTheory.LENGTH] >> rpt strip_tac >>
             first_x_assum irule >> wsimp)
         >> fs [half_at_def] >>
         `ms1.MEM (base + 10w) = ms.MEM (base + 10w) /\ ms1.MEM (base + 10w + 1w) = ms.MEM (base + 10w + 1w)`
           by (conj_tac >> first_x_assum irule >> wsimp) >> fs [])) >>
  (`code_at (tof ms1).mem (tof ms1).pc his` by (asm_simp_tac (srw_ss()) [tof_def])) >>
  (drule his_run) >>
  (strip_tac) >>
  (qspecl_then [`ms1`, `his`] mp_tac (Q.GENL [`ms`, `is`] lift)) >>
  (impl_tac >- asm_rewrite_tac []) >>
  (disch_then (qx_choose_then `ms2` strip_assume_tac)) >>
  (specregs `!r. r <> RName_PC /\ r <> RName_SP_main ==> ms1.REG r = ms.REG r` allregs) >>
  (`ms2.MEM = ms1.MEM /\ ms2.REG RName_PC = base + 10w /\ ms2.REG RName_0 = ms.REG RName_0 /\
    ms2.REG RName_4 = ms.REG RName_8 /\ ms2.REG RName_5 = ms.REG RName_9 /\ ms2.REG RName_6 = ms.REG RName_10 /\
    ms2.REG RName_7 = ms.REG RName_11 /\ ms2.REG RName_8 = ms.REG RName_8 /\ ms2.REG RName_9 = ms.REG RName_9 /\
    ms2.REG RName_10 = ms.REG RName_10 /\ ms2.REG RName_11 = ms.REG RName_11 /\
    ms2.REG RName_SP_main = sp - 20w /\ ms2.REG RName_LR = ms.REG RName_LR` by runby `tabs ms2 _` `tkeep ms1 ms2`) >>
  (`aligned 2 (ms2.REG RName_SP_main)`
     by (asm_rewrite_tac [] >> qpat_x_assum `aligned 2 sp` mp_tac >> rewrite_tac [alignmentTheory.aligned_extract] >> BBLAST_TAC)) >>
  (qspec_then `ms2` mp_tac (Q.GEN `ms` push4_step)) >>
  (impl_tac >- (asm_rewrite_tac [] >> fs [])) >>
  (disch_then (qx_choose_then `ms3` strip_assume_tac)) >>
  (specregs `!r. r <> RName_PC /\ r <> RName_SP_main ==> ms3.REG r = ms2.REG r` allregs) >>
  (`RTC m0_next ms ms3` by metis_tac [relationTheory.RTC_RULES, relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]) >>
  (`ms2.REG RName_SP_main - 16w = sp - 36w` by (asm_rewrite_tac [] >> simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [])) >>
  (`stk ms3.MEM (sp - 36w) [ms.REG RName_8; ms.REG RName_9; ms.REG RName_10; ms.REG RName_11]`
     by (qpat_x_assum `stk ms3.MEM _ _` mp_tac >> rewrite_tac [listTheory.MAP] >> asm_rewrite_tac [])) >>
  (`stk ms1.MEM (sp - 20w) (MAP ms.REG [RName_4; RName_5; RName_6; RName_7; RName_LR])`
     by (qpat_x_assum `stk ms1.MEM _ _` mp_tac >> qpat_x_assum `ms.REG RName_SP_main = sp` (fn th => rewrite_tac [th]))) >>
  (`!j. j < 20 ==> ms3.MEM (sp - 20w + n2w j) = ms1.MEM (sp - 20w + n2w j)`
     by (rpt strip_tac >>
             `sp - 20w + n2w j = (sp - 36w) + n2w (16 + j)`
               by (rewrite_tac [GSYM wordsTheory.word_add_n2w] >> simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) []) >>
             `~in_r (sp - 36w) 16 (sp - 20w + n2w j)` by (pop_assum SUBST1_TAC >> irule k_off_away >> simp []) >>
             qpat_x_assum `!z. ~in_r (ms2.REG RName_SP_main - 16w) 16 z ==> _` (qspec_then `sp - 20w + n2w j` mp_tac) >>
             qpat_x_assum `ms2.REG RName_SP_main - 16w = sp - 36w` (fn th => rewrite_tac [th]) >>
             qpat_x_assum `ms2.MEM = ms1.MEM` (fn th => rewrite_tac [th]) >>
             disch_then irule >> first_assum ACCEPT_TAC)) >>
  (`stk ms3.MEM (sp - 20w) (MAP ms.REG [RName_4; RName_5; RName_6; RName_7; RName_LR])`
     by (match_mp_tac (Q.INST [`M` |-> `ms1.MEM`, `M'` |-> `ms3.MEM`] stk_keep) >> conj_tac
             >- first_assum ACCEPT_TAC >>
             rewrite_tac [listTheory.LENGTH_MAP, listTheory.LENGTH] >> rpt strip_tac >>
             qpat_x_assum `!j. j < 20 ==> _` irule >> asm_simp_tac arith_ss [])) >>
  (qexists_tac `ms3`) >>
  (rpt conj_tac) >>
  (TRY (first_assum ACCEPT_TAC >> NO_TAC)) >>
  (TRY (asm_rewrite_tac [] >> NO_TAC)) >>
  (TRY (asm_rewrite_tac [] >> simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [] >> NO_TAC)) >>
  ((* the nine words *)
   TRY (rewrite_tac [listTheory.MAP] >> once_rewrite_tac [split9] >> rewrite_tac [stk_append, listTheory.LENGTH] >>
        `sp - 36w + n2w (4 * SUC (SUC (SUC (SUC 0)))) = sp - 20w` by simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [] >>
        asm_rewrite_tac [] >> qpat_x_assum `stk ms3.MEM (sp - 20w) _` mp_tac >> rewrite_tac [listTheory.MAP] >> NO_TAC)) >>
  ((* what is written *)
   rpt strip_tac) >>
  (`~in_r (sp - 20w - 16w) 16 z /\ ~in_r (sp - 20w) 20 z` by (rpt conj_tac >> strip_tac >> imp_res_tac stack_in >> fs [])) >>
  (`sp - 20w - 16w = sp - 36w` by simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) []) >>
  (qpat_x_assum `!z. ~in_r (ms2.REG RName_SP_main - 16w) 16 z ==> _` (qspec_then `z` mp_tac)) >>
  (qpat_x_assum `!z. ~in_r (ms.REG RName_SP_main - 20w) 20 z ==> _` (qspec_then `z` mp_tac)) >>
  (rfs [])
QED

Theorem bit0_mword:
  word_bit 0 (mword m a) <=> word_bit 0 (m a)
Proof
  rw [mword_def] >> BBLAST_TAC
QED

Theorem leave_run:
  thumb_ok ms /\ ms.REG RName_PC = base + 94w /\ ms.REG RName_SP_main = sp - 36w /\ aligned 2 sp /\
    half_at ms.MEM (base + 94w) ^pop4 /\ code_at ms.MEM (base + 96w) los /\ half_at ms.MEM (base + 104w) ^pop5 /\
    stk ms.MEM (sp - 36w) [a8; a9; a10; a11; a4; a5; a6; a7; l] /\ word_bit 0 l ==>
    ?ms'. RTC m0_next ms ms' /\ thumb_ok ms' /\ ms'.REG RName_PC = (((31 >< 1) l : 31 word) @@ (0w : word1)) : word32 /\
          ms'.REG RName_SP_main = sp /\ ms'.REG RName_LR = ms.REG RName_LR /\ ms'.MEM = ms.MEM /\
          ms'.REG RName_4 = a4 /\ ms'.REG RName_5 = a5 /\ ms'.REG RName_6 = a6 /\ ms'.REG RName_7 = a7 /\
          ms'.REG RName_8 = a8 /\ ms'.REG RName_9 = a9 /\ ms'.REG RName_10 = a10 /\ ms'.REG RName_11 = a11
Proof
  (strip_tac) >>
  (`aligned 2 (sp - 36w) /\ aligned 2 (sp - 20w)` by (qpat_x_assum `aligned 2 sp` mp_tac >> rewrite_tac [alignmentTheory.aligned_extract] >> BBLAST_TAC)) >>
  (`stk ms.MEM (sp - 36w) [a8; a9; a10; a11] /\ stk ms.MEM (sp - 20w) [a4; a5; a6; a7; l]`
     by (qpat_x_assum `stk _ _ _` mp_tac >> once_rewrite_tac [GSYM (EVAL ``[a; b; c; d] ++ [e; f; g; h; i : 'a]``)] >>
         rewrite_tac [stk_append, listTheory.LENGTH] >>
         `sp - 36w + n2w (4 * 4) = sp - 20w` by simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [] >> simp [])) >>
  (qspec_then `ms` mp_tac (Q.GEN `ms` pop4_step)) >>
  (impl_tac >- fs []) >>
  (disch_then (qx_choose_then `ms5` strip_assume_tac)) >>
  (`ms5.REG RName_4 = a8 /\ ms5.REG RName_5 = a9 /\ ms5.REG RName_6 = a10 /\ ms5.REG RName_7 = a11 /\
    ms5.REG RName_SP_main = sp - 20w /\ ms5.REG RName_PC = base + 96w`
     by (rfs [stk_def] >> simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [])) >>
  (`code_at (tof ms5).mem (tof ms5).pc los` by (asm_simp_tac (srw_ss()) [tof_def])) >>
  (drule los_run) >>
  (strip_tac) >>
  (qspecl_then [`ms5`, `los`] mp_tac (Q.GENL [`ms`, `is`] lift)) >>
  (impl_tac >- asm_rewrite_tac []) >>
  (disch_then (qx_choose_then `ms6` strip_assume_tac)) >>
  (specregs `!r. ~MEM r _ ==> ms5.REG r = ms.REG r` [``RName_LR``, ``RName_8``, ``RName_9``, ``RName_10``, ``RName_11``]) >>
  (`ms6.MEM = ms.MEM /\ ms6.REG RName_PC = base + 104w /\ ms6.REG RName_8 = a8 /\ ms6.REG RName_9 = a9 /\
    ms6.REG RName_10 = a10 /\ ms6.REG RName_11 = a11 /\ ms6.REG RName_SP_main = sp - 20w /\
    ms6.REG RName_LR = ms.REG RName_LR`
     by runby `tabs ms6 _` `tkeep ms5 ms6`) >>
  (`mword ms.MEM (sp - 20w + 16w) = l`
     by (qpat_x_assum `stk ms.MEM (sp - 20w) _` mp_tac >> rewrite_tac [stk_def] >>
             `sp - 20w + 4w + 4w + 4w + 4w = sp - 20w + 16w`
               by simp_tac (srw_ss()) [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
             asm_rewrite_tac [] >> strip_tac >> asm_rewrite_tac [])) >>
  (`word_bit 0 (ms6.MEM (ms6.REG RName_SP_main + 16w))`
     by (qpat_x_assum `ms6.MEM = ms.MEM` (fn th => rewrite_tac [th]) >>
             qpat_x_assum `ms6.REG RName_SP_main = sp - 20w` (fn th => rewrite_tac [th]) >>
             mp_tac (Q.INST [`m` |-> `ms.MEM`, `a` |-> `sp - 20w + 16w`] bit0_mword) >> asm_rewrite_tac [])) >>
  (qspec_then `ms6` mp_tac (Q.GEN `ms` pop5_step)) >>
  (impl_tac >- asm_rewrite_tac []) >>
  (disch_then (qx_choose_then `ms7` strip_assume_tac)) >>
  (`RTC m0_next ms ms7` by (metis_tac [relationTheory.RTC_SINGLE, relationTheory.RTC_RTC])) >>
  (specregs `!r. ~MEM r _ ==> ms7.REG r = ms6.REG r` [``RName_LR``, ``RName_8``, ``RName_9``, ``RName_10``, ``RName_11``]) >>
  (`ms7.REG RName_4 = a4 /\ ms7.REG RName_5 = a5 /\ ms7.REG RName_6 = a6 /\ ms7.REG RName_7 = a7`
     by (qpat_x_assum `stk ms6.MEM _ _` mp_tac >> qpat_x_assum `stk ms.MEM (sp - 20w) _` mp_tac >>
             qpat_x_assum `ms6.MEM = ms.MEM` (fn th => rewrite_tac [th]) >>
             qpat_x_assum `ms6.REG RName_SP_main = sp - 20w` (fn th => rewrite_tac [th]) >>
             rewrite_tac [stk_def, listTheory.MAP] >>
             disch_then (fn th1 => disch_then (fn th2 =>
               rewrite_tac (map GSYM (CONJUNCTS th2)) >> rewrite_tac (CONJUNCTS th1))))) >>
  (`ms7.REG RName_PC = (((31 >< 1) l : 31 word) @@ (0w : word1)) : word32`
     by (qpat_x_assum `ms7.REG RName_PC = _` (fn th => rewrite_tac [th]) >>
             qpat_x_assum `ms6.MEM = ms.MEM` (fn th => rewrite_tac [th]) >>
             qpat_x_assum `ms6.REG RName_SP_main = sp - 20w` (fn th => rewrite_tac [th]) >>
             qpat_x_assum `mword ms.MEM (sp - 20w + 16w) = l` (fn th => rewrite_tac [th]))) >>
  (`ms7.REG RName_SP_main = sp`
     by (qpat_x_assum `ms7.REG RName_SP_main = _` (fn th => rewrite_tac [th]) >>
             qpat_x_assum `ms6.REG RName_SP_main = sp - 20w` (fn th => rewrite_tac [th]) >>
             simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [])) >>
  (`ms7.MEM = ms.MEM` by (qpat_x_assum `ms7.MEM = ms6.MEM` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC)) >>
  (qexists_tac `ms7`) >>
  (asm_rewrite_tac [])
QED

(* ---- A call ---- *)

(* A call of the code at base, by AAPCS with the control block's address in r0, for a running machine state s that the control block
   holds: it returns to the caller with the control block holding a state that run reaches from s, still running (the C side then
   runs one machine step on it, a host call or an operation the code hands over), r4 to r11, the stack pointer and the link register
   as they were, and nothing written but the register file, the instance's memory, the first 16 bytes of the control block and the
   36 bytes below the stack pointer. *)
Theorem thumb_call_correct:
  thumb_ok ms /\ ms.REG RName_PC = base /\ ms.REG RName_0 = k /\ ms.REG RName_SP_main = sp /\ word_bit 0 (ms.REG RName_LR) /\
    call_lay p base loc k sp ms.MEM /\ kcb p k s ms.MEM /\ s.stat = Running ==>
    ?ms' j s'. RTC m0_next ms ms' /\ run fo host j p s (w : 'w) = (s', w) /\ s'.stat = Running /\ kcb p k s' ms'.MEM /\
               thumb_ok ms' /\ ms'.REG RName_PC = (((31 >< 1) (ms.REG RName_LR) : 31 word) @@ (0w : word1)) : word32 /\
               ms'.REG RName_SP_main = sp /\ ms'.REG RName_LR = ms.REG RName_LR /\
               ms'.REG RName_4 = ms.REG RName_4 /\ ms'.REG RName_5 = ms.REG RName_5 /\ ms'.REG RName_6 = ms.REG RName_6 /\
               ms'.REG RName_7 = ms.REG RName_7 /\ ms'.REG RName_8 = ms.REG RName_8 /\ ms'.REG RName_9 = ms.REG RName_9 /\
               ms'.REG RName_10 = ms.REG RName_10 /\ ms'.REG RName_11 = ms.REG RName_11 /\
               !z. ms'.MEM z <> ms.MEM z ==> wr p k ms.MEM z \/ in_r k 16 z \/ in_r (sp - 36w) 36 z
Proof
  (strip_tac) >>
  (`aligned 2 sp /\ hw_at ms.MEM base (shared p.code_len) /\ (!z. in_r (sp - 36w) 36 z ==> ~in_r base 108 z)`
     by fs [call_lay_def]) >>
  (drule shared_parts) >>
  (strip_tac) >>
  (qspecl_then [`ms`, `base`, `sp`] mp_tac (Q.GENL [`ms`, `base`, `sp`] entry_run)) >>
  (impl_tac >- asm_rewrite_tac []) >>
  (disch_then (qx_choose_then `ms3` strip_assume_tac)) >>
  (qspecl_then [`p`, `base`, `loc`, `k`, `sp`, `ms.MEM`, `s`, `ms3.MEM`] mp_tac
     (Q.GENL [`p`, `base`, `loc`, `k`, `sp`, `M`, `s`, `M'`] stack_keep)) >>
  (impl_tac >- asm_rewrite_tac []) >>
  (strip_tac) >>
  (qspecl_then [`p`, `base`, `loc`, `k`, `sp`, `tof ms3`, `s`, `fo`, `host`, `w`] mp_tac
     (Q.GENL [`p`, `base`, `loc`, `k`, `sp`, `ts`, `s`, `fo`, `host`, `w`] core)) >>
  (impl_tac >- (asm_simp_tac (srw_ss()) [tof_def] >> fs [lr_eqs])) >>
  (disch_then (qx_choosel_then [`ts4`, `j`, `s1`] strip_assume_tac)) >>
  (qpat_x_assum `treach _ _` (strip_assume_tac o REWRITE_RULE [treach_def])) >>
  (qspecl_then [`ms3`, `is`] mp_tac (Q.GENL [`ms`, `is`] lift)) >>
  (impl_tac >- asm_rewrite_tac []) >>
  (disch_then (qx_choose_then `ms4` strip_assume_tac)) >>
  (`ms4.MEM = ts4.mem /\ ms4.REG RName_PC = base + 94w /\ ms4.REG RName_SP_main = sp - 36w /\
    ms4.REG RName_LR = ms.REG RName_LR`
     by runby `tabs ms4 _` `tkeep ms3 ms4`) >>
  ((* what the code between wrote, against ms3 *)
   `!z. ms4.MEM z <> ms3.MEM z ==> wr p k ms.MEM z \/ in_r k 16 z`
     by (rpt strip_tac >> qpat_x_assum `!z. ts4.mem z <> _ ==> _` (qspec_then `z` mp_tac) >>
             fs [tof_def] >> disch_then irule >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
             qpat_x_assum `ms4.MEM z <> ms3.MEM z` mp_tac >> qpat_assum `ms4.MEM = ts4.mem` (fn th => rewrite_tac [th]))) >>
  (`!z. in_r (sp - 36w) 36 z \/ in_r base 108 z ==> ms4.MEM z = ms3.MEM z`
     by (rpt strip_tac >> CCONTR_TAC >> res_tac >> fs [call_lay_def] >> res_tac >>
         metis_tac [in_r_mono, (DECIDE ``(16:num) <= 40``)])) >>
  (`!z. in_r base 108 z ==> ms4.MEM z = ms.MEM z`
     by (rpt strip_tac >> `ms4.MEM z = ms3.MEM z` by metis_tac [] >> asm_rewrite_tac [] >>
         qpat_x_assum `!z. ~in_r (sp - 36w) 36 z ==> ms3.MEM z = ms.MEM z` irule >> metis_tac [])) >>
  (`stk ms4.MEM (sp - 36w) (MAP ms.REG [RName_8; RName_9; RName_10; RName_11; RName_4; RName_5; RName_6; RName_7; RName_LR])`
     by (match_mp_tac (Q.INST [`M` |-> `ms3.MEM`, `M'` |-> `ms4.MEM`] stk_keep) >> conj_tac
             >- first_assum ACCEPT_TAC >>
             rpt strip_tac >>
             qpat_x_assum `!z. in_r (sp - 36w) 36 z \/ _ ==> _` irule >> disj1_tac >> irule in_r_off >>
             pop_assum mp_tac >> simp_tac (srw_ss()) [])) >>
  (`!a h. in_r base 108 a /\ in_r base 108 (a + 1w) /\ half_at ms.MEM a h ==> half_at ms4.MEM a h`
     by (rw [half_at_def] >> res_tac >> asm_rewrite_tac [])) >>
  (`!c is. c + 2 * LENGTH is <= 108 /\ code_at ms.MEM (base + n2w c) is ==> code_at ms4.MEM (base + n2w c) is`
     by (rpt strip_tac >> match_mp_tac (Q.INST [`M` |-> `ms.MEM`, `M'` |-> `ms4.MEM`] code_keep) >>
             conj_tac >- first_assum ACCEPT_TAC >> rpt strip_tac >>
         qpat_x_assum `!z. in_r base 108 z ==> _` irule >>
         rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> irule in_r_off >> asm_simp_tac arith_ss [])) >>
  (`half_at ms4.MEM (base + 94w) ^pop4 /\ half_at ms4.MEM (base + 104w) ^pop5 /\ code_at ms4.MEM (base + 96w) los`
     by (rpt conj_tac
         >- (qpat_x_assum `!a h. _` irule >> asm_rewrite_tac [] >>
             rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> rpt conj_tac >>
             irule in_r_off >> simp [])
         >- (qpat_x_assum `!a h. _` irule >> asm_rewrite_tac [] >>
             rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> rpt conj_tac >>
             irule in_r_off >> simp [])
         >> `LENGTH los = 4` by rw [los_def] >> qpat_x_assum `!c is. _` (qspecl_then [`96`, `los`] mp_tac) >>
         asm_simp_tac std_ss [])) >>
  (qspecl_then [`ms4`, `base`, `sp`, `ms.REG RName_8`, `ms.REG RName_9`, `ms.REG RName_10`, `ms.REG RName_11`,
                `ms.REG RName_4`, `ms.REG RName_5`, `ms.REG RName_6`, `ms.REG RName_7`, `ms.REG RName_LR`] mp_tac
     (Q.GENL [`ms`, `base`, `sp`, `a8`, `a9`, `a10`, `a11`, `a4`, `a5`, `a6`, `a7`, `l`] leave_run)) >>
  (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                qpat_assum `stk ms4.MEM (sp - 36w) _` (ACCEPT_TAC o REWRITE_RULE [listTheory.MAP]))) >>
  (disch_then (qx_choose_then `ms7` strip_assume_tac)) >>
  (`RTC m0_next ms ms7` by metis_tac [relationTheory.RTC_RULES, relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]) >>
  (qexistsl_tac [`ms7`, `j`, `s1`]) >>
  (asm_rewrite_tac []) >>
  (rpt conj_tac) >>
  (TRY (first_assum ACCEPT_TAC >> NO_TAC)) >>
  (TRY (asm_rewrite_tac [] >> NO_TAC)) >>
  (rpt strip_tac) >>
  (Cases_on `ms4.MEM z = ms3.MEM z`) >>
  (TRY (disj2_tac >> disj2_tac >> CCONTR_TAC >>
        qpat_x_assum `!z. ~in_r (sp - 36w) 36 z ==> ms3.MEM z = ms.MEM z` (qspec_then `z` mp_tac) >> asm_rewrite_tac [] >>
        qpat_x_assum `ms4.MEM z = ms3.MEM z` (fn th => rewrite_tac [GSYM th]) >>
        qpat_assum `ms4.MEM = ts4.mem` (fn th => rewrite_tac [th]) >> asm_rewrite_tac [] >> NO_TAC)) >>
  (qpat_x_assum `!z. ms4.MEM z <> ms3.MEM z ==> _` (qspec_then `z` mp_tac) >>
   disch_then (fn th => qpat_assum `~(ms4.MEM z = ms3.MEM z)` (fn h => strip_assume_tac (MP th h))) >>
   asm_rewrite_tac [])
QED
