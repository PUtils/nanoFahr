(* The NTL backend for 32-bit ARM (docs/design/translator-armv6k.md): the whole function for a program, and what a call of it does.

   arm32_words is the function: the shared code first, which saves the caller's registers, loads the VM's, finds the block for the pc,
   and calls vm_step for a hand-over; then the table for jr; then a block for every pc. A program too large for the branches' reach gets
   the shared code alone, which then runs every instruction by vm_step.

   arm32_run_correct: a call of it, with a control block at k that holds a machine state, returns with one that holds the state the
   machine stops in, the same world, and the caller's registers as they were. It is for any program, any fuel and any choice of
   blocks (cov). The steps are the model's own, NextStateARM. The one thing assumed is vm_call_ok: that the blx of the step's address
   runs one machine step on the control block, as vm_step does, under AAPCS. *)
Theory arm32Run
Ancestors
  list rich_list machine theorems ntl arm_step arm32Step arm32Ops arm32Check arm32Mem arm32Exit arm32Ins arm32Block arm32RunStep
Libs
  wordsLib blastLib arm32ChainLib

val _ = augment_srw_ss [rewrites [combinTheory.APPLY_UPDATE_THM]];

Theorem rtc_trans[local]:
  RTC arm32_next x y /\ RTC arm32_next y z ==> RTC arm32_next x z
Proof
  metis_tac [relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]
QED

(* ---- The shared code ---- *)

Definition ldri_def:
  ldri (t : word4) (n : word4) (i : num) = (14w : word4, Load (LoadWord (T, T, F, t, n, immediate_form1 (w2w (n2w i : word12)))))
End

Definition stri_def:
  stri (t : word4) (n : word4) (i : num) = (14w : word4, Store (StoreWord (T, T, F, t, n, immediate_form1 (w2w (n2w i : word12)))))
End

(* The caller's registers this function changes, and where on the stack they go: r4 to r8, r10, r11 and lr, from sp + 8. r9 is never
   touched. *)
Definition saved_def:
  saved = [RName_4usr; RName_5usr; RName_6usr; RName_7usr; RName_8usr; RName_10usr; RName_11usr; RName_LRusr]
End

Definition saved_no_def:
  saved_no = [4w; 5w; 6w; 7w; 8w; 10w; 11w; 14w : word4]
End

(* 0: 48 bytes of stack, k and the step's address at sp and sp + 4, the caller's registers above; then to 35. *)
Definition enter_code_def:
  enter_code =
    [(14w : word4, Data (ArithLogicImmediate (2w, F, 13w, 13w, 48w))); stri 0w 13w 0; stri 1w 13w 4] ++
    GENLIST (\j. stri (EL j saved_no) 13w (8 + 4 * j)) 8 ++ goto_code 11 35
End

(* 12: a hand-over whose pc is in the control block already. *)
Definition miss_code_def:
  miss_code = [ldri 12w 13w 0] ++ goto_code 13 18
End

(* 14, p_step: the pc from r0 into the control block; 18: the fuel, and the call; then to 35. *)
Definition step_code_def:
  step_code = [ldri 12w 13w 0; stri 0w 12w 0; (14w, Data (Move (F, F, 1w, 0w))); stri 1w 12w 4]
End

Definition call_code_def:
  call_code =
    [stri 6w 12w 8; stri 7w 12w 12; (14w, Data (Register (13w, F, 0w, 0w, 12w, SRType_LSL, 0)));
     (14w, Data (Move (F, F, 1w, 0w))); ldri 12w 13w 4; (14w, Branch (BranchLinkExchangeRegister 12w))] ++ goto_code 24 35
End

(* 25: the caller's registers back, and return. *)
Definition leave_code_def:
  leave_code =
    GENLIST (\j. ldri (EL j saved_no) 13w (8 + 4 * j)) 8 ++
    [(14w, Data (ArithLogicImmediate (4w, F, 13w, 13w, 48w))); (14w, Branch (BranchExchange 14w))]
End

(* 35: out when the status is not Running. *)
Definition status_code_def:
  status_code = [ldri 12w 13w 0; ldri 0w 12w 16; ldri 1w 12w 20; (14w, Data (Register (12w, T, 0w, 0w, 1w, SRType_LSL, 0)));
                 br_at 1w 39 25]
End

(* 40: the register block, the memory, the fuel, the limits from the size, and the pc. *)
Definition reload_code_def:
  reload_code =
    [ldri 4w 12w 32; ldri 5w 12w 40; ldri 6w 12w 8; ldri 7w 12w 12; ldri 8w 12w 48;
     (14w, Data (ArithLogicImmediate (2w, T, 10w, 8w, 1w))); (3w, Data (Move (F, F, 10w, 0w)));
     (14w, Data (ArithLogicImmediate (2w, T, 11w, 8w, 3w))); (3w, Data (Move (F, F, 11w, 0w)));
     (14w, Data (ArithLogicImmediate (2w, T, 14w, 8w, 7w))); (3w, Data (Move (F, F, 14w, 0w)));
     ldri 0w 12w 0; ldri 1w 12w 4]
End

(* 53, with the pc in r0 and r1: to the hand-over at 12 at or above n; 60 is p_jump, and the table is at 62. *)
Definition dispatch_code_def:
  dispatch_code n =
    [(14w : word4, Data (TestCompareImmediate (2w, 1w, 0w)));
     (14w, Data (Move (F, F, 12w, w2w ((7 >< 0) (n2w n : word32) : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, 12w, 12w, 0xC00w || w2w ((15 >< 8) (n2w n : word32) : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, 12w, 12w, 0x800w || w2w ((23 >< 16) (n2w n : word32) : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, 12w, 12w, 0x400w || w2w ((31 >< 24) (n2w n : word32) : word8))));
     (0w, Data (TestCompareRegister (2w, 0w, 12w, SRType_LSL, 0)));
     br_at 2w 59 12;
     (14w, Data (Register (4w, F, 12w, 15w, 0w, SRType_LSL, 2))); (14w, Branch (BranchExchange 12w))]
End

Definition shared_def:
  shared = enter_code ++ miss_code ++ step_code ++ call_code ++ leave_code ++ status_code ++ reload_code
End

(* ---- The function ---- *)

Definition blen_def:
  blen cov p i = LENGTH (block (K 0) cov p 0 i)
End

(* Where the block for pc i starts. *)
Definition loc_def:
  loc cov p i = 62 + p.code_len + SUM (GENLIST (blen cov p) i)
End

(* Whether every branch reaches: every position below 2^22. *)
Definition fits_def:
  fits cov p <=> loc cov p p.code_len < 4194304
End

Definition blk_words_def:
  blk_words cov p i = MAP enc (block (loc cov p) cov p (loc cov p i) i)
End

Definition arm32_words_def:
  arm32_words cov p =
    if fits cov p then
      MAP enc (shared ++ dispatch_code p.code_len ++ tbl 62 (loc cov p) 0 p.code_len) ++
      FLAT (GENLIST (blk_words cov p) p.code_len)
    else MAP enc (shared ++ goto_code 53 12)
End

(* ---- Memory ---- *)

Definition in_rng_def:
  in_rng (a : word32) (n : num) z <=> w2n (z - a) < n
End

Definition apart_def:
  apart a n b m <=> !z. ~(in_rng a n z /\ in_rng b m z)
End

(* A 64-bit field, as two words, low first. *)
Definition dword_at_def:
  dword_at m a (v : word64) <=> word_at m a ((31 >< 0) v) /\ word_at m (a + 4w) ((63 >< 32) v)
End

(* The control block at k, as nf_vm.c lays it out: the pc, the fuel, the status by its code sc, the halt value, then the register
   block, the memory and its size, each in the low word of its field; and the registers and the memory themselves. *)
Definition cb_def:
  cb sc k cx p (s : state) M <=>
    dword_at M k (n2w s.pc) /\ dword_at M (k + 8w) (n2w s.fuel) /\ dword_at M (k + 16w) (sc s.stat) /\
    (!v. s.stat = Halted v ==> dword_at M (k + 24w) v) /\
    word_at M (k + 32w) cx.cx_r /\ word_at M (k + 40w) cx.cx_m /\ word_at M (k + 48w) (n2w p.mem_size) /\
    regs_at M cx.cx_r s.regs /\ (!j. j < p.mem_size ==> M (cx.cx_m + n2w j) = s.mem j) /\
    s.pc < dimword (:64) /\ s.fuel < dimword (:64)
End

(* What of it the blocks leave alone. *)
Definition ctl_def:
  ctl k cx p M <=>
    dword_at M (k + 16w) 0w /\ word_at M (k + 32w) cx.cx_r /\ word_at M (k + 40w) cx.cx_m /\ word_at M (k + 48w) (n2w p.mem_size)
End

(* Addresses are aligned, and nothing overlaps: the control block, the registers, the memory, this function's 48 bytes of stack, and
   its code. *)
Definition lay_ok_def:
  lay_ok k cx p base (ws : word32 list) <=>
    aligned 3 k /\ aligned 3 cx.cx_r /\ aligned 3 cx.cx_m /\ aligned 3 cx.cx_sp /\ aligned 2 base /\
    4 * LENGTH ws < dimword (:32) /\ w2n cx.cx_m + p.mem_size <= dimword (:32) /\ p.mem_size + 1 < dimword (:32) /\
    apart k 56 cx.cx_r 128 /\ apart k 56 cx.cx_m p.mem_size /\ apart k 56 cx.cx_sp 48 /\ apart k 56 base (4 * LENGTH ws) /\
    apart cx.cx_r 128 cx.cx_m p.mem_size /\ apart cx.cx_r 128 cx.cx_sp 48 /\ apart cx.cx_r 128 base (4 * LENGTH ws) /\
    apart cx.cx_m p.mem_size cx.cx_sp 48 /\ apart cx.cx_m p.mem_size base (4 * LENGTH ws) /\
    apart cx.cx_sp 48 base (4 * LENGTH ws)
End

(* What this function writes: the pc and fuel, the registers, the memory and its stack. Inv is whatever else vm_step needs of memory,
   and it holds of any memory that differs only there. *)
Definition own_def:
  own k cx (p : prog) z <=> in_rng k 16 z \/ in_rng cx.cx_r 128 z \/ in_rng cx.cx_m p.mem_size z \/ in_rng cx.cx_sp 48 z
End

Definition inv_ok_def:
  inv_ok k cx p Inv <=> !M M'. Inv M /\ (!z. ~own k cx p z ==> M' z = M z) ==> Inv M'
End

(* What holds of memory all through the run: the code, k and the step's address and the caller's registers on the stack, and Inv. *)
Definition keep_def:
  keep k stp cx base ws Inv sav M <=>
    words_at M base ws /\ Inv M /\ word_at M cx.cx_sp k /\ word_at M (cx.cx_sp + 4w) stp /\
    !j. j < 8 ==> word_at M (cx.cx_sp + n2w (8 + 4 * j)) (EL j sav)
End

(* ---- Steps of the processor and of the host's world ---- *)

Definition sys_def:
  sys ext (a : arm_state # 'w) (b : arm_state # 'w) <=> (arm32_next (FST a) (FST b) /\ SND b = SND a) \/ ext a b
End

Theorem sys_lift:
  RTC arm32_next ms ms' ==> !w. RTC (sys ext) (ms, w) (ms', w)
Proof
  qid_spec_tac `ms'` >> qid_spec_tac `ms` >> ho_match_mp_tac relationTheory.RTC_INDUCT >> rw [relationTheory.RTC_REFL] >>
  irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> qexists_tac `(ms', w)` >> simp [sys_def]
QED

Theorem sys_trans:
  RTC (sys ext) a b /\ RTC (sys ext) b c ==> RTC (sys ext) a c
Proof
  metis_tac [relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]
QED

(* The assumption. From the blx of the step's address in r12, with r0 the control block holding a running state s and r1 clear, the
   processor and the world reach the instruction after it, with the control block holding the state one step leaves and the world
   that step leaves. r4 to r11 and sp are kept, and so are this function's stack and code. *)
Definition vm_call_ok_def:
  vm_call_ok ext sc fo host k stp cx p base ws Inv <=>
    !ms s (w : 'w).
      cb sc k cx p s ms.MEM /\ s.stat = Running /\ Inv ms.MEM /\ arm32_ok ms /\
      word_at ms.MEM (ms.REG RName_PC) (enc (14w, Branch (BranchLinkExchangeRegister 12w))) /\
      ms.REG RName_12usr = stp /\ ms.REG RName_0usr = k /\ ms.REG RName_1usr = 0w /\ ms.REG RName_SPusr = cx.cx_sp ==>
      ?ms'. RTC (sys ext) (ms, w) (ms', SND (step fo host p s w)) /\ arm32_ok ms' /\
            ms'.REG RName_PC = ms.REG RName_PC + 4w /\ ms'.REG RName_SPusr = ms.REG RName_SPusr /\
            (!n. n = RName_4usr \/ n = RName_5usr \/ n = RName_6usr \/ n = RName_7usr \/ n = RName_8usr \/ n = RName_9usr \/
                 n = RName_10usr \/ n = RName_11usr ==> ms'.REG n = ms.REG n) /\
            cb sc k cx p (FST (step fo host p s w)) ms'.MEM /\ Inv ms'.MEM /\
            !z. in_rng cx.cx_sp 48 z \/ in_rng base (4 * LENGTH ws) z ==> ms'.MEM z = ms.MEM z
End

(* ---- Memory facts ---- *)

Theorem bytes_word:
  !v : word32. ((((31 >< 24) v : word8) @@ ((((23 >< 16) v : word8) @@ ((((15 >< 8) v : word8) @@ ((7 >< 0) v : word8)) : word16)) : word24)) : word32) = v
Proof
  BBLAST_TAC
QED

(* A load reads the word there. *)
Theorem word_read:
  word_at m a v ==> ((m (a + 3w) @@ ((m (a + 2w) @@ ((m (a + 1w) @@ m a) : word16)) : word24)) : word32) = v
Proof
  rw [word_at_def, bytes_word]
QED

Theorem in_rng_at:
  off < n /\ n <= dimword (:32) ==> in_rng a n (a + n2w off)
Proof
  rw [in_rng_def] >> `a + n2w off - a = n2w off` by BBLAST_TAC >> fs []
QED

(* A store writes its 4 bytes only. *)
Theorem write_other:
  ~in_rng a 4 z ==>
  ((a + 3w =+ b3) ((a + 2w =+ b2) ((a + 1w =+ b1) ((a =+ b0) m)))) z = m z
Proof
  rw [combinTheory.APPLY_UPDATE_THM] >> fs [in_rng_def]
QED

Theorem word_same:
  word_at m a v /\ (!j. j < 4 ==> m' (a + n2w j) = m (a + n2w j)) ==> word_at m' a v
Proof
  rw [word_at_def] >>
  first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >> first_assum (qspec_then `2` mp_tac) >>
  first_x_assum (qspec_then `3` mp_tac) >> simp []
QED

(* A word in a range is kept by any write outside it. *)
Theorem word_keep:
  word_at m (a + n2w off) v /\ off + 4 <= n /\ n <= dimword (:32) /\ (!z. in_rng a n z ==> m' z = m z) ==>
  word_at m' (a + n2w off) v
Proof
  strip_tac >> irule word_same >> qexists_tac `m` >> asm_rewrite_tac [] >> rpt strip_tac >> first_x_assum irule >>
  `a + n2w off + n2w j = a + n2w (off + j)` by rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  asm_rewrite_tac [] >> irule in_rng_at >> decide_tac
QED

Theorem word_keep0:
  word_at m a v /\ 4 <= n /\ n <= dimword (:32) /\ (!z. in_rng a n z ==> m' z = m z) ==> word_at m' a v
Proof
  strip_tac >> mp_tac (Q.INST [`off` |-> `0`] word_keep) >> simp [] >> disch_then irule >> metis_tac []
QED

(* ---- One instruction of the shared code ---- *)

Definition write4_def:
  write4 (m : word32 -> word8) a (v : word32) =
    (a + 3w =+ (31 >< 24) v) ((a + 2w =+ (23 >< 16) v) ((a + 1w =+ (15 >< 8) v) ((a =+ (7 >< 0) v) m)))
End

Theorem write4_at:
  word_at (write4 m a v) a v
Proof
  rw [word_at_def, write4_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem write4_other:
  ~in_rng a 4 z ==> write4 m a v z = m z
Proof
  rw [write4_def, combinTheory.APPLY_UPDATE_THM] >> fs [in_rng_def]
QED

val rnames = Vector.fromList [``RName_0usr``, ``RName_1usr``, ``RName_2usr``, ``RName_3usr``, ``RName_4usr``, ``RName_5usr``,
  ``RName_6usr``, ``RName_7usr``, ``RName_8usr``, ``RName_9usr``, ``RName_10usr``, ``RName_11usr``, ``RName_12usr``,
  ``RName_SPusr``, ``RName_LRusr``];
fun rn i = Vector.sub (rnames, i);
val w4 = fn i => wordsSyntax.mk_wordii (i, 4);

val upd_ss = std_ss ++ simpLib.type_ssfrag ``:RName``;
val upd_rws = [armTheory.arm_state_accfupds, armTheory.PSR_accfupds, combinTheory.K_THM, combinTheory.APPLY_UPDATE_THM];

Theorem imm_w2w[local]:
  i < 4096 ==> (w2w (n2w i : word12) : word32) = n2w i
Proof
  simp [wordsTheory.w2w_n2w, wordsTheory.dimword_def, bitTheory.BITS_def, bitTheory.MOD_2EXP_def, bitTheory.DIV_2EXP_def] >>
  rw [arithmeticTheory.LESS_MOD]
QED

(* What a step to the next instruction leaves of arm32_ok. *)
Theorem ok_next[local]:
  arm32_ok ms ==>
  !r m c. arm32_ok (ms with <| CurrentCondition := c; Encoding := Encoding_ARM; REG := (RName_PC =+ ms.REG RName_PC + 4w) r;
                               MEM := m; undefined := F |>) /\
          arm32_ok (ms with <| CurrentCondition := c; Encoding := Encoding_ARM; REG := (RName_PC =+ ms.REG RName_PC + 4w) r;
                               undefined := F |>)
Proof
  rw [arm32_ok_def, combinTheory.APPLY_UPDATE_THM] >> metis_tac [aligned4]
QED

fun ld_lemma (t, n) =
  let val lem = DB.fetch "arm32RunStep" ("step_ldr_" ^ Int.toString t ^ "_" ^ Int.toString n)
      val goal = ``!ms i v. arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (ldri ^(w4 t) ^(w4 n) i)) /\ i < 4096 /\
                   aligned 2 (ms.REG ^(rn n) + n2w i) /\ word_at ms.MEM (ms.REG ^(rn n) + n2w i) v ==>
                   ?ms'. arm32_next ms ms' /\ arm32_ok ms' /\ ms'.MEM = ms.MEM /\
                         ms'.REG = (RName_PC =+ ms.REG RName_PC + 4w) ((^(rn t) =+ v) ms.REG)``
      val cm = prove (``ms.REG ^(rn n) + n2w i = n2w i + ms.REG ^(rn n)``, MATCH_ACCEPT_TAC wordsTheory.WORD_ADD_COMM)
      val tac = rpt gen_tac >> rewrite_tac [cm] >> strip_tac >> imp_res_tac imm_w2w >> imp_res_tac word_read >>
                qpat_x_assum `word_at _ _ (enc _)` (assume_tac o REWRITE_RULE [ldri_def]) >>
                mp_tac (Q.SPEC `ms` (Q.INST [`imm` |-> `n2w i : word12`] lem)) >> asm_rewrite_tac [] >>
                disch_then (fn th => rewrite_tac [arm32_next_def, th]) >>
                simp_tac std_ss [optionTheory.SOME_11] >> asm_simp_tac upd_ss upd_rws >>
                metis_tac [ok_next, combinTheory.UPDATE_COMMUTES]
  in save_thm ("ld_" ^ Int.toString t ^ "_" ^ Int.toString n, prove (goal, tac)) end;

fun st_lemma (t, n) =
  let val lem = DB.fetch "arm32RunStep" ("step_str_" ^ Int.toString t ^ "_" ^ Int.toString n)
      val goal = ``!ms i. arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (stri ^(w4 t) ^(w4 n) i)) /\ i < 4096 /\
                   aligned 2 (ms.REG ^(rn n) + n2w i) ==>
                   ?ms'. arm32_next ms ms' /\ arm32_ok ms' /\ ms'.MEM = write4 ms.MEM (ms.REG ^(rn n) + n2w i) (ms.REG ^(rn t)) /\
                         ms'.REG = (RName_PC =+ ms.REG RName_PC + 4w) ms.REG``
      val cm = prove (``ms.REG ^(rn n) + n2w i = n2w i + ms.REG ^(rn n)``, MATCH_ACCEPT_TAC wordsTheory.WORD_ADD_COMM)
      val tac = rpt gen_tac >> rewrite_tac [cm] >> strip_tac >> imp_res_tac imm_w2w >>
                qpat_x_assum `word_at _ _ (enc _)` (assume_tac o REWRITE_RULE [stri_def]) >>
                mp_tac (Q.SPEC `ms` (Q.INST [`imm` |-> `n2w i : word12`] lem)) >> asm_rewrite_tac [] >>
                disch_then (fn th => rewrite_tac [arm32_next_def, th]) >>
                simp_tac std_ss [optionTheory.SOME_11] >> asm_simp_tac upd_ss (write4_def :: upd_rws) >>
                qpat_x_assum `arm32_ok ms` mp_tac >> simp_tac upd_ss (arm32_ok_def :: upd_rws) >> metis_tac [aligned4]
  in save_thm ("st_" ^ Int.toString t ^ "_" ^ Int.toString n, prove (goal, tac)) end;

val ld_thms = List.map ld_lemma
  [(12, 13), (0, 12), (1, 12), (4, 12), (5, 12), (6, 12), (7, 12), (8, 12),
   (4, 13), (5, 13), (6, 13), (7, 13), (8, 13), (10, 13), (11, 13), (14, 13)];
val st_thms = List.map st_lemma
  [(0, 13), (1, 13), (4, 13), (5, 13), (6, 13), (7, 13), (8, 13), (10, 13), (11, 13), (14, 13),
   (0, 12), (1, 12), (6, 12), (7, 12)];

(* mov r1, #0 and mov r0, r12. *)
Theorem mov1_run:
  arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (14w, Data (Move (F, F, 1w, 0w)))) ==>
  ?ms'. arm32_next ms ms' /\ arm32_ok ms' /\ ms'.MEM = ms.MEM /\
        ms'.REG = (RName_PC =+ ms.REG RName_PC + 4w) ((RName_1usr =+ 0w) ms.REG)
Proof
  strip_tac >> mp_tac (Q.SPEC `ms` step_mov1_0) >> asm_rewrite_tac [] >>
  disch_then (fn th => rewrite_tac [arm32_next_def, th]) >>
  simp_tac std_ss [optionTheory.SOME_11] >> asm_simp_tac upd_ss upd_rws >> metis_tac [ok_next]
QED

Theorem mov0_run:
  arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (14w, Data (Register (13w, F, 0w, 0w, 12w, SRType_LSL, 0)))) ==>
  ?ms'. arm32_next ms ms' /\ arm32_ok ms' /\ ms'.MEM = ms.MEM /\
        ms'.REG = (RName_PC =+ ms.REG RName_PC + 4w) ((RName_0usr =+ ms.REG RName_12usr) ms.REG)
Proof
  strip_tac >> mp_tac (Q.SPEC `ms` step_mov0_12) >> asm_rewrite_tac [] >>
  disch_then (fn th => rewrite_tac [arm32_next_def, th]) >>
  simp_tac std_ss [optionTheory.SOME_11] >> asm_simp_tac upd_ss upd_rws >> metis_tac [ok_next]
QED

(* b, anywhere in code below 2^22 words. *)
Theorem b_run:
  arm32_ok ms /\ ms.REG RName_PC = at base h /\ h < 4194304 /\ t < 4194304 /\
  word_at ms.MEM (ms.REG RName_PC) (enc (br_at 14w h t)) ==>
  ?ms'. arm32_next ms ms' /\ arm32_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.REG = (RName_PC =+ at base t) ms.REG
Proof
  rewrite_tac [br_at_def] >> strip_tac >>
  `at base h + (sw2sw (rel24 h t) : word32) << 2 + 8w = at base t`
    by (mp_tac (Q.INST [`t` |-> `t`] (SIMP_RULE std_ss [] (Q.SPEC `0` at_rel))) >> impl_tac >- decide_tac >> simp []) >>
  mp_tac (Q.SPEC `ms` (Q.INST [`w` |-> `rel24 h t`] step_b)) >> asm_rewrite_tac [] >>
  disch_then (fn th => rewrite_tac [arm32_next_def, th]) >>
  simp_tac std_ss [optionTheory.SOME_11] >> asm_simp_tac upd_ss upd_rws >>
  `aligned 2 (at base h)` by metis_tac [arm32_ok_def] >>
  qpat_x_assum `arm32_ok ms` mp_tac >> rw [arm32_ok_def, combinTheory.APPLY_UPDATE_THM] >> metis_tac [at_al]
QED

(* ---- Runs with flags: the limits, the status test, the dispatch ---- *)

val upd = SIMP_TAC upd_ss upd_rws;

fun step lem (asl, g) =
  let val count_conv = QUANT_CONV (LAND_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.num_CONV))))
      val al = [arm32_ok_def, aligned4, aligned_add, aligned_lits]
      fun go (asl, g) =
        let val X = rand (find_term (fn t => is_comb t andalso is_const (rator t) andalso
                                             fst (dest_const (rator t)) = "NextStateARM") g) in
          (mp_tac (lem X) >> impl_tac
           >- (rpt conj_tac >> ((fs al >> NO_TAC) ORELSE (fs (COND_RAND :: al) >> NO_TAC))) >>
           strip_tac >> asm_simp_tac (srw_ss()) []) (asl, g)
        end
  in (TRY (CONV_TAC count_conv) >>
      rewrite_tac [arithmeticTheory.NRC, arm32_next_def] >> simp_tac bool_ss [PULL_EXISTS] >> go) (asl, g) end;

fun at th = fn X => SPEC X th;
fun bw q th = at (Q.INST [`w` |-> q] th);
fun at_rel_k k = SIMP_RULE std_ss [] (Q.SPEC [QUOTE (Int.toString k)] at_rel);

Theorem imm_not[local]:
  !imm : word32. (((~w2w ((7 >< 0) imm : word8) && ~(w2w ((15 >< 8) imm : word8) #>> 24)) &&
    ~(w2w ((31 >< 24) imm : word8) #>> 8)) && ~(w2w ((23 >< 16) imm : word8) #>> 16)) = ~imm
Proof
  BBLAST_TAC
QED

Theorem cond_C[local]:
  !c (a : PSR) b. (if c then a else b).C = if c then a.C else b.C
Proof
  rw []
QED

Theorem carry_m1[local]:
  !a : word32. CARRY_OUT a (-1w) T
Proof
  gen_tac >> `(-1w : word32) = ~0w` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac [carry_sub] >> BBLAST_TAC
QED

Theorem jump_lt[local]:
  n < dimword (:32) ==>
  (w2n (v : word64) < n <=> ((63 >< 32) v : word32) = 0w /\ ((31 >< 0) v : word32) <+ n2w n)
Proof
  strip_tac >> `?m : word32. n = w2n m` by (qexists_tac `n2w n` >> simp []) >>
  pop_assum SUBST_ALL_TAC >> rewrite_tac [wordsTheory.n2w_w2n] >>
  `w2n m = w2n (w2w m : word64)` by simp [wordsTheory.w2n_w2w] >> pop_assum SUBST1_TAC >>
  rewrite_tac [GSYM wordsTheory.WORD_LO] >> BBLAST_TAC
QED

Theorem al_bits[local]:
  !x : word32. aligned 2 x ==> ~word_bit 0 x /\ ~word_bit 1 x
Proof
  simp [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

Theorem lim_carry[local]:
  !a : word32. (CARRY_OUT a 0xFFFFFFFEw T <=> 1w <=+ a) /\ (CARRY_OUT a 0xFFFFFFFCw T <=> 3w <=+ a) /\
               (CARRY_OUT a 0xFFFFFFF8w T <=> 7w <=+ a)
Proof
  gen_tac >> `(0xFFFFFFFEw : word32) = ~1w /\ (0xFFFFFFFCw : word32) = ~3w /\ (0xFFFFFFF8w : word32) = ~7w` by EVAL_TAC >>
  asm_rewrite_tac [carry_sub]
QED

(* Close the goals left after a run: arm32_ok, then the registers. *)
val ok_tac =
  rpt conj_tac >> upd >>
  TRY (qpat_x_assum `arm32_ok ms` mp_tac >> simp_tac upd_ss (arm32_ok_def :: COND_RAND :: COND_ID :: upd_rws) >> rpt strip_tac >>
       (FIRST_ASSUM (fn th => simp_tac std_ss [MATCH_MP aligned_add th, aligned_lits] >> NO_TAC) ORELSE
        (rw [] >> FIRST_ASSUM (fn th => simp_tac std_ss [MATCH_MP at_al th]) >> NO_TAC)));
val ok_fin = ok_tac >> rw [combinTheory.APPLY_UPDATE_THM] >> fs [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w];

fun lim_lemma (d, k) =
  let val subs = DB.fetch "arm32RunStep" ("step_subs_" ^ Int.toString d)
      val tt = DB.fetch "arm32RunStep" ("step_movcc_" ^ Int.toString d ^ "_t")
      val tf = DB.fetch "arm32RunStep" ("step_movcc_" ^ Int.toString d ^ "_f")
      val kw = wordsSyntax.mk_wordii (k, 32)
      val goal = ``!ms. arm32_ok ms /\
          code_at ms.MEM (ms.REG RName_PC) [(14w, Data (ArithLogicImmediate (2w, T, ^(w4 d), 8w, ^(wordsSyntax.mk_wordii (k, 12)))));
                                            (3w, Data (Move (F, F, ^(w4 d), 0w)))] ==>
          ?ms'. NRC arm32_next 2 ms ms' /\ arm32_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.REG RName_PC = ms.REG RName_PC + 8w /\
                ms'.REG ^(rn d) = (if ^kw <=+ ms.REG RName_8usr then ms.REG RName_8usr - ^kw else 0w) /\
                !r. r <> RName_PC /\ r <> ^(rn d) ==> ms'.REG r = ms.REG r``
      val tac = gen_tac >> rewrite_tac [code_at_def] >> strip_tac >> step (at subs) >> pure_rewrite_tac [lim_carry] >>
                Cases_on `^kw <=+ ms.REG RName_8usr` >| [step (at tf), step (at tt)] >> ok_fin
  in save_thm ("lim_" ^ Int.toString d, prove (goal, tac)) end;

val lim_thms = List.map lim_lemma [(10, 1), (11, 3), (14, 7)];

(* orrs r0, r0, r1; bne, at 38: out to 25 when the status is not 0. *)
Theorem status_test:
  arm32_ok ms /\ ms.REG RName_PC = at base 38 /\
  code_at ms.MEM (ms.REG RName_PC) [(14w, Data (Register (12w, T, 0w, 0w, 1w, SRType_LSL, 0))); br_at 1w 39 25] ==>
  ?ms'. NRC arm32_next 2 ms ms' /\ arm32_ok ms' /\ ms'.MEM = ms.MEM /\
        ms'.REG RName_PC = (if ms.REG RName_0usr || ms.REG RName_1usr = 0w then at base 40 else at base 25) /\
        !r. r <> RName_PC /\ r <> RName_0usr ==> ms'.REG r = ms.REG r
Proof
  rewrite_tac [br_at_def, code_at_def] >> strip_tac >>
  `aligned 2 (at base 38)` by metis_tac [arm32_ok_def] >>
  `at base 38 + (sw2sw (rel24 39 25) : word32) << 2 + 12w = at base 25` by
    (mp_tac (Q.INST [`h` |-> `38`, `t` |-> `25`] (at_rel_k 1)) >> simp []) >>
  `at base 38 + 8w = at base 40` by (mp_tac (Q.INST [`h` |-> `38`, `k` |-> `2`] at_add) >> simp []) >>
  qpat_x_assum `ms.REG RName_PC = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >>
  map_every step [at step_orrs0_1, bw `rel24 39 25` step_bne] >> ok_fin
QED

fun bn k th = Q.INST [`b` |-> [QUOTE ("(" ^ Int.toString (k+7) ^ " >< " ^ Int.toString k ^ ") (n2w n : word32)")]] th;

(* The first seven of dispatch_code: a pc in range goes on to the table, any other to the miss. *)
Theorem dispatch_test:
  arm32_ok ms /\ ms.REG RName_PC = at base 53 /\ n < dimword (:32) /\
  code_at ms.MEM (ms.REG RName_PC) (dispatch_code n) ==>
  ?ms'. NRC arm32_next 7 ms ms' /\ arm32_ok ms' /\ ms'.MEM = ms.MEM /\
        ms'.REG RName_PC = (if ms.REG RName_1usr = 0w /\ ms.REG RName_0usr <+ n2w n then at base 60 else at base 12) /\
        !r. r <> RName_PC /\ r <> RName_12usr ==> ms'.REG r = ms.REG r
Proof
  rewrite_tac [dispatch_code_def, br_at_def, code_at_def] >> strip_tac >>
  `aligned 2 (at base 53)` by metis_tac [arm32_ok_def] >>
  `at base 53 + (sw2sw (rel24 59 12) : word32) << 2 + 32w = at base 12` by
    (mp_tac (Q.INST [`h` |-> `53`, `t` |-> `12`] (at_rel_k 6)) >> simp []) >>
  `at base 53 + 28w = at base 60` by (mp_tac (Q.INST [`h` |-> `53`, `k` |-> `7`] at_add) >> simp []) >>
  qpat_x_assum `ms.REG RName_PC = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >>
  map_every step [at step_cmp1_0, at (bn 0 step_mov12_b), at (bn 8 step_orr12_b8), at (bn 16 step_orr12_b16),
                  at (bn 24 step_orr12_b24), at step_cmpeq0_12, bw `rel24 59 12` step_bcs] >>
  ok_tac >>
  TRY (simp_tac std_ss [cond_C, armTheory.PSR_accfupds, combinTheory.K_THM] >>
       rewrite_tac [imm_not, carry_sub, carry_m1, GSYM wordsTheory.WORD_NOT_LOWER] >>
       Cases_on `ms.REG RName_1usr = 0w` >> Cases_on `ms.REG RName_0usr <+ n2w n` >> asm_rewrite_tac [] >> NO_TAC) >>
  rw [combinTheory.APPLY_UPDATE_THM]
QED

(* add r12, pc, r0, lsl #2; bx r12; then the table entry for r0. *)
Theorem tbl_jump:
  arm32_ok ms /\ ms.REG RName_PC = at base 60 /\ ms.REG RName_0usr = n2w j /\ j < n /\ 62 + n < 4194304 /\
  lc j < 4194304 /\
  code_at ms.MEM (at base 60)
    ([(14w, Data (Register (4w, F, 12w, 15w, 0w, SRType_LSL, 2))); (14w, Branch (BranchExchange 12w))] ++ tbl 62 lc 0 n) ==>
  ?ms'. NRC arm32_next 3 ms ms' /\ arm32_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.REG RName_PC = at base (lc j) /\
        !r. r <> RName_PC /\ r <> RName_12usr ==> ms'.REG r = ms.REG r
Proof
  rewrite_tac [code_at_append] >> strip_tac >>
  `aligned 2 (at base 60)` by metis_tac [arm32_ok_def] >>
  `at base 60 + 8w = at base 62 /\ at base 60 + 4w = at base 61` by
    (conj_tac >| [mp_tac (Q.INST [`h` |-> `60`, `k` |-> `2`] at_add), mp_tac (Q.INST [`h` |-> `60`, `k` |-> `1`] at_add)] >> simp []) >>
  `align 2 (at base 62) = at base 62` by metis_tac [alignmentTheory.aligned_def, at_al] >>
  `(n2w j : word32) << 2 = n2w (4 * j)` by simp [wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w] >>
  `n2w (4 * j) + at base 62 = at base (62 + j)` by rewrite_tac [at_add, Once wordsTheory.WORD_ADD_COMM] >>
  `word_at ms.MEM (at base (62 + j)) (enc (br_at 14w (62 + j) (lc j)))`
    by (mp_tac (INST [mk_var ("loc", ``:num -> num``) |-> ``lc : num -> num``]
          (Q.INST [`h` |-> `62`, `mm` |-> `ms.MEM`] (Q.SPECL [`n`, `0`] tbl_at))) >> impl_tac
        >- (qpat_x_assum `code_at _ (_ + _) (tbl _ _ _ _)` mp_tac >> asm_simp_tac std_ss [listTheory.LENGTH]) >>
        simp []) >>
  `at base (62 + j) + (sw2sw (rel24 (62 + j) (lc j)) : word32) << 2 + 8w = at base (lc j)`
    by (mp_tac (Q.INST [`h` |-> `62 + j`, `t` |-> `(lc : num -> num) j`] (at_rel_k 0)) >> impl_tac >- decide_tac >> simp []) >>
  `aligned 2 (at base (62 + j))` by metis_tac [at_al] >>
  `~word_bit 0 (at base (62 + j)) /\ ~word_bit 1 (at base (62 + j))` by metis_tac [al_bits] >>
  `aligned 2 (at base 61)` by metis_tac [at_al] >>
  qpat_x_assum `code_at _ (at base 60) _` mp_tac >> asm_rewrite_tac [code_at_def] >> strip_tac >>
  RULE_ASSUM_TAC (REWRITE_RULE [br_at_def]) >>
  map_every step [at step_add12pc, at step_bx12, bw `rel24 (62 + j) (lc j)` step_b] >> ok_fin
QED

(* ---- Ranges ---- *)

Theorem in_rng_ex:
  in_rng a n z /\ n <= dimword (:32) ==> ?d. d < n /\ z = a + n2w d
Proof
  rw [in_rng_def] >> qexists_tac `w2n (z - a)` >> simp [wordsTheory.n2w_w2n] >>
  metis_tac [wordsTheory.WORD_SUB_ADD2, wordsTheory.WORD_ADD_COMM]
QED

Theorem rng_disj:
  in_rng (a + n2w i) n z /\ in_rng (a + n2w j) m z /\ i + n <= j /\ j + m <= dimword (:32) ==> F
Proof
  rpt strip_tac >> RULE_ASSUM_TAC (REWRITE_RULE [wordsTheory.dimword_32]) >>
  `n <= dimword (:32) /\ m <= dimword (:32)` by (rewrite_tac [wordsTheory.dimword_32] >> decide_tac) >>
  qpat_x_assum `in_rng (a + n2w i) _ _` (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] in_rng_ex)) >>
  impl_tac >- simp [] >> disch_then (qx_choose_then `o1` strip_assume_tac) >>
  qpat_x_assum `in_rng (a + n2w j) _ _` (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] in_rng_ex)) >>
  impl_tac >- simp [] >> disch_then (qx_choose_then `o2` strip_assume_tac) >>
  `i + o1 < dimword (:32) /\ j + o2 < dimword (:32)` by (rewrite_tac [wordsTheory.dimword_32] >> decide_tac) >>
  qpat_x_assum `z = a + n2w j + _` mp_tac >> qpat_x_assum `z = _` SUBST1_TAC >>
  rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w, wordsTheory.WORD_EQ_ADD_LCANCEL] >>
  asm_simp_tac std_ss [wordsTheory.n2w_11, arithmeticTheory.LESS_MOD] >> decide_tac
QED

Theorem rng_sub:
  in_rng (a + n2w i) k z /\ i + k <= n /\ n <= dimword (:32) ==> in_rng a n z
Proof
  rpt strip_tac >> `k <= dimword (:32)` by decide_tac >> drule_all in_rng_ex >>
  disch_then (qx_choose_then `d` strip_assume_tac) >> asm_rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  irule in_rng_at >> decide_tac
QED

(* A store at offset i from a keeps a word at offset j, when the two do not meet. *)
Theorem word_write:
  word_at M (a + n2w j) v /\ (i + 4 <= j \/ j + 4 <= i) /\ i + 4 <= dimword (:32) /\ j + 4 <= dimword (:32) ==>
  word_at (write4 M (a + n2w i) x) (a + n2w j) v
Proof
  strip_tac >> irule word_keep0 >> qexistsl_tac [`M`, `4`] >> simp [] >> rpt strip_tac >> irule write4_other >>
  strip_tac >> metis_tac [rng_disj]
QED

Theorem word_write0:
  word_at M a v /\ 4 <= i /\ i + 4 <= dimword (:32) ==> word_at (write4 M (a + n2w i) x) a v
Proof
  strip_tac >> mp_tac (Q.INST [`j` |-> `0`] word_write) >> simp []
QED

Theorem word_write0':
  word_at M (a + n2w j) v /\ 4 <= j /\ j + 4 <= dimword (:32) ==> word_at (write4 M a x) (a + n2w j) v
Proof
  strip_tac >> mp_tac (Q.INST [`i` |-> `0`] word_write) >> simp []
QED

(* A store inside a range a, n keeps memory in any range apart from it. *)
Theorem write_apart:
  apart a n b m /\ i + 4 <= n /\ n <= dimword (:32) /\ in_rng b m z ==> write4 M (a + n2w i) v z = M z
Proof
  rw [apart_def] >> irule write4_other >> strip_tac >>
  `in_rng a n z` by (ex_tac rng_sub [`i`, `4`] >> fs []) >> metis_tac []
QED

Theorem write_apart0:
  apart a n b m /\ 4 <= n /\ n <= dimword (:32) /\ in_rng b m z ==> write4 M a v z = M z
Proof
  strip_tac >> mp_tac (Q.INST [`i` |-> `0`] write_apart) >> simp []
QED

Theorem apart_sym:
  apart a n b m ==> apart b m a n
Proof
  rw [apart_def] >> metis_tac []
QED

Theorem apart_sub:
  apart a n b m /\ n' <= n ==> apart a n' b m
Proof
  rw [apart_def, in_rng_def] >> first_x_assum (qspec_then `z` mp_tac) >> strip_tac >> fs [] >> decide_tac
QED

(* Code kept by any write outside it. *)
Theorem words_keep:
  words_at M base ws /\ 4 * LENGTH ws <= dimword (:32) /\ (!z. in_rng base (4 * LENGTH ws) z ==> M' z = M z) ==>
  words_at M' base ws
Proof
  rw [words_at_def] >> `word_at M (at base i) (EL i ws)` by fs [] >> fs [at_def] >>
  ex_tac word_keep [`M`, `4 * LENGTH ws`] >> fs []
QED

(* ---- The shared code, word by word ---- *)

val restr = computeLib.RESTR_EVAL_CONV [``stri``, ``ldri``, ``br_at``, ``enc``];

Theorem enter_list:
  enter_code =
    [(14w, Data (ArithLogicImmediate (2w, F, 13w, 13w, 48w))); stri 0w 13w 0; stri 1w 13w 4;
     stri 4w 13w 8; stri 5w 13w 12; stri 6w 13w 16; stri 7w 13w 20; stri 8w 13w 24; stri 10w 13w 28; stri 11w 13w 32;
     stri 14w 13w 36; br_at 14w 11 35]
Proof
  CONV_TAC restr
QED

Theorem leave_list:
  leave_code =
    [ldri 4w 13w 8; ldri 5w 13w 12; ldri 6w 13w 16; ldri 7w 13w 20; ldri 8w 13w 24; ldri 10w 13w 28; ldri 11w 13w 32;
     ldri 14w 13w 36; (14w, Data (ArithLogicImmediate (4w, F, 13w, 13w, 48w))); (14w, Branch (BranchExchange 14w))]
Proof
  CONV_TAC restr
QED

Theorem code_app[local]:
  (code_at m (at base h) (xs ++ ys) <=> code_at m (at base h) xs /\ code_at m (at base (h + LENGTH xs)) ys) /\
  (code_at m (at base h) (i :: is) <=> word_at m (at base h) (enc i) /\ code_at m (at base (h + 1)) is)
Proof
  rewrite_tac [code_at_append, at_add, code_at_def] >> simp [] >>
  `at base h + 4w = at base (h + 1)` by (mp_tac (Q.INST [`k` |-> `1`] at_add) >> simp []) >> simp []
QED

Theorem at_suc:
  at base h + 4w = at base (h + 1)
Proof
  mp_tac (Q.INST [`k` |-> `1`] at_add) >> simp []
QED

Theorem shared_lens[local]:
  LENGTH enter_code = 12 /\ LENGTH miss_code = 2 /\ LENGTH step_code = 4 /\ LENGTH call_code = 7 /\ LENGTH leave_code = 10 /\
  LENGTH status_code = 5 /\ LENGTH reload_code = 13 /\ LENGTH shared = 53
Proof
  simp [shared_def, enter_list, leave_list, miss_code_def, step_code_def, call_code_def, status_code_def, reload_code_def,
        goto_code_def]
QED

Definition parts_def:
  parts M base <=>
    code_at M (at base 0) enter_code /\ code_at M (at base 12) miss_code /\ code_at M (at base 14) step_code /\
    code_at M (at base 18) call_code /\ code_at M (at base 25) leave_code /\ code_at M (at base 35) status_code /\
    code_at M (at base 40) reload_code
End

Theorem words_parts:
  words_at M base ws /\ sub_at ws 0 (MAP enc shared) ==> parts M base
Proof
  strip_tac >> drule_all code_of_sub >> rewrite_tac [shared_def, code_app, parts_def, shared_lens, LENGTH_APPEND] >>
  simp_tac std_ss []
QED

(* Stores off the code keep it. *)
Theorem code_stays:
  words_at M base ws /\ 4 * LENGTH ws <= dimword (:32) /\ sub_at ws 0 (MAP enc shared) /\ apart a n base (4 * LENGTH ws) /\
  (!z. ~in_rng a n z ==> M' z = M z) ==> words_at M' base ws /\ parts M' base
Proof
  strip_tac >> `words_at M' base ws`
    by (ex_tac words_keep [`M`] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >> first_x_assum irule >>
        fs [apart_def] >> metis_tac []) >>
  metis_tac [words_parts]
QED

fun parts_lemma name code first =
  let val tm = ``parts M base ==> code_at M (at base ^(numSyntax.term_of_int first)) ^code``
      val th = prove (tm, rw [parts_def])
      val th' = SIMP_RULE std_ss [code_app, enter_list, leave_list, miss_code_def, step_code_def, call_code_def,
                                  status_code_def, reload_code_def, goto_code_def, code_at_def] th
  in save_thm (name, th') end;

val enter_at = parts_lemma "enter_at" ``enter_code`` 0;
val miss_at = parts_lemma "miss_at" ``miss_code`` 12;
val step_at = parts_lemma "step_at" ``step_code`` 14;
val call_at = parts_lemma "call_at" ``call_code`` 18;
val leave_at = parts_lemma "leave_at" ``leave_code`` 25;
val status_at = parts_lemma "status_at" ``status_code`` 35;
val reload_at = parts_lemma "reload_at" ``reload_code`` 40;

(* ---- Segments ---- *)

Theorem al32:
  aligned 3 (x : word32) ==> aligned 2 x
Proof
  rw [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC
QED

Theorem at_two:
  at base h + 8w = at base (h + 2)
Proof
  mp_tac (Q.INST [`k` |-> `2`] at_add) >> simp []
QED

Theorem or_zero:
  (((31 >< 0) (v : word64) : word32) || (63 >< 32) v = 0w) <=> v = 0w
Proof
  BBLAST_TAC
QED

Theorem split64:
  (((63 >< 32) (v : word64) : word32) @@ ((31 >< 0) v : word32)) : word64 = v
Proof
  BBLAST_TAC
QED

Theorem lims:
  n + 1 < dimword (:32) ==>
  (if 1w <=+ (n2w n : word32) then n2w n - 1w else 0w) = n2w (n + 1 - 2) : word32 /\
  (if 3w <=+ (n2w n : word32) then n2w n - 3w else 0w) = n2w (n + 1 - 4) : word32 /\
  (if 7w <=+ (n2w n : word32) then n2w n - 7w else 0w) = n2w (n + 1 - 8) : word32
Proof
  strip_tac >> `n < dimword (:32)` by decide_tac >>
  `!i. i < 8 ==> ((if n2w i <=+ (n2w n : word32) then n2w n - n2w i else 0w) = n2w (n + 1 - (i + 1)) : word32)`
    by (rpt strip_tac >> `i < dimword (:32)` by fs [] >> `n + 1 - (i + 1) = n - i` by decide_tac >> pop_assum SUBST1_TAC >>
        asm_simp_tac std_ss [wordsTheory.WORD_LS, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
        Cases_on `i <= n` >> asm_simp_tac std_ss [wordsTheory.n2w_sub] >>
        `n - i = 0` by decide_tac >> asm_rewrite_tac []) >>
  rpt conj_tac
  >- (first_x_assum (qspec_then `1` mp_tac) >> simp_tac std_ss [])
  >- (first_x_assum (qspec_then `3` mp_tac) >> simp_tac std_ss [])
  >> first_x_assum (qspec_then `7` mp_tac) >> simp_tac std_ss []
QED

Theorem block_rng:
  in_block b x ==> in_rng b 128 x
Proof
  rw [in_block_def] >> irule in_rng_at >> simp []
QED

val run_ss = upd_ss ++ simpLib.rewrites
  ([at_suc, at_two, aligned_add, aligned_lits, alignmentTheory.aligned_0, wordsTheory.WORD_ADD_0, code_at_def,
    GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_SUB] @ upd_rws);

(* Offsets from one address as one literal: k + 16w + 4w as k + 20w. *)
val norm_asm = RULE_ASSUM_TAC (SIMP_RULE std_ss [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]);

(* The side goals of a lemma for the next instruction: the code, the address, the value. *)
fun side ths = rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_simp_tac run_ss ths;

(* Run the lemma th, instantiated, from the state the assumptions describe, to a state called nm. *)
fun go th args nm ths =
  qspecl_then args mp_tac th >> impl_tac >- side ths >> disch_then (qx_choose_then nm strip_assume_tac);
fun goi th insts nm ths =
  inst_mp th insts >> impl_tac >- side ths >> disch_then (qx_choose_then nm strip_assume_tac);

fun LD t n = DB.fetch "-" ("ld_" ^ Int.toString t ^ "_" ^ Int.toString n);
fun ST t n = DB.fetch "-" ("st_" ^ Int.toString t ^ "_" ^ Int.toString n);

val rtc1 = prove (``arm32_next x y ==> RTC arm32_next x y``, rw [relationTheory.RTC_SINGLE]);
val rtcn = prove (``NRC arm32_next n x y ==> RTC arm32_next x y``, metis_tac [arithmeticTheory.NRC_RTC]);
val rtc_facts = imp_res_tac rtc1 >> imp_res_tac rtcn;

(* ---- 35: the status ---- *)

Definition at_status_def:
  at_status sc k stp cx p base ws Inv sav s ms <=>
    cb sc k cx p s ms.MEM /\ keep k stp cx base ws Inv sav ms.MEM /\ arm32_ok ms /\ ms.REG RName_PC = at base 35 /\
    ms.REG RName_SPusr = cx.cx_sp /\ ms.REG RName_9usr = cx.cx_r9
End

Theorem status_correct:
  at_status sc k stp cx p base ws Inv sav s ms /\ lay_ok k cx p base ws /\ parts ms.MEM base ==>
  ?ms'. RTC arm32_next ms ms' /\ ms'.MEM = ms.MEM /\ arm32_ok ms' /\ ms'.REG RName_12usr = k /\
        (!r. r <> RName_PC /\ r <> RName_0usr /\ r <> RName_1usr /\ r <> RName_12usr ==> ms'.REG r = ms.REG r) /\
        ms'.REG RName_PC = if sc s.stat = 0w then at base 40 else at base 25
Proof
  rewrite_tac [at_status_def, keep_def, cb_def, dword_at_def] >> strip_tac >> imp_res_tac status_at >> norm_asm >>
  `aligned 2 k /\ aligned 2 cx.cx_sp` by (fs [lay_ok_def] >> metis_tac [al32]) >>
  go (LD 12 13) [`ms`, `0`, `k`] `ms1` [] >>
  go (LD 0 12) [`ms1`, `16`, `(31 >< 0) (sc s.stat)`] `ms2` [] >>
  go (LD 1 12) [`ms2`, `20`, `(63 >< 32) (sc s.stat)`] `ms3` [] >>
  goi status_test [`ms` |-> `ms3`, `base` |-> `base`] `ms4` [] >>
  qexists_tac `ms4` >> rtc_facts >> rpt conj_tac
  >- chain_tac rtc_trans []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_simp_tac run_ss []
  >- (rpt strip_tac >> asm_simp_tac run_ss [])
  >> asm_simp_tac run_ss [or_zero]
QED

(* ---- 40: the VM's state into registers ---- *)

fun LIM d = DB.fetch "-" ("lim_" ^ Int.toString d);

Theorem lim_regs:
  ms.REG RName_8usr = n2w (p.mem_size + 1 - 1) /\ ms.REG RName_10usr = n2w (p.mem_size + 1 - 2) /\
  ms.REG RName_11usr = n2w (p.mem_size + 1 - 4) /\ ms.REG RName_LRusr = n2w (p.mem_size + 1 - 8) ==>
  !wd. ms.REG (lim_reg wd) = n2w (lim p wd)
Proof
  strip_tac >> Cases >> asm_rewrite_tac [lim_reg_def, lim_def, width_bytes_def]
QED

Theorem reload_correct:
  cb sc k cx p s ms.MEM /\ arm32_ok ms /\ ms.REG RName_PC = at base 40 /\ ms.REG RName_12usr = k /\
  ms.REG RName_SPusr = cx.cx_sp /\ ms.REG RName_9usr = cx.cx_r9 /\ lay_ok k cx p base ws /\ parts ms.MEM base ==>
  ?ms'. RTC arm32_next ms ms' /\ ms'.MEM = ms.MEM /\ arm32_rel cx p s ms' /\ ms'.REG RName_PC = at base 53 /\
        ms'.REG RName_0usr = (31 >< 0) (n2w s.pc : word64) /\ ms'.REG RName_1usr = (63 >< 32) (n2w s.pc : word64)
Proof
  rewrite_tac [cb_def, dword_at_def] >> strip_tac >> imp_res_tac reload_at >> norm_asm >>
  `aligned 2 k /\ aligned 2 cx.cx_r /\ p.mem_size + 1 < dimword (:32) /\ w2n cx.cx_m + p.mem_size <= dimword (:32) /\
   apart cx.cx_r 128 cx.cx_m p.mem_size` by (fs [lay_ok_def] >> metis_tac [al32]) >>
  imp_res_tac lims >>
  go (LD 4 12) [`ms`, `32`, `cx.cx_r`] `ms1` [] >>
  go (LD 5 12) [`ms1`, `40`, `cx.cx_m`] `ms2` [] >>
  go (LD 6 12) [`ms2`, `8`, `(31 >< 0) (n2w s.fuel : word64)`] `ms3` [] >>
  go (LD 7 12) [`ms3`, `12`, `(63 >< 32) (n2w s.fuel : word64)`] `ms4` [] >>
  go (LD 8 12) [`ms4`, `48`, `n2w p.mem_size`] `ms5` [] >>
  go (LIM 10) [`ms5`] `ms6` [] >>
  go (LIM 11) [`ms6`] `ms7` [] >>
  go (LIM 14) [`ms7`] `ms8` [] >>
  go (LD 0 12) [`ms8`, `0`, `(31 >< 0) (n2w s.pc : word64)`] `ms9` [] >>
  go (LD 1 12) [`ms9`, `4`, `(63 >< 32) (n2w s.pc : word64)`] `ms10` [] >>
  `ms10.MEM = ms.MEM /\ ms10.REG RName_PC = at base 53 /\
   ms10.REG RName_0usr = (31 >< 0) (n2w s.pc : word64) /\ ms10.REG RName_1usr = (63 >< 32) (n2w s.pc : word64) /\
   ms10.REG RName_4usr = cx.cx_r /\ ms10.REG RName_5usr = cx.cx_m /\ ms10.REG RName_SPusr = cx.cx_sp /\
   ms10.REG RName_9usr = cx.cx_r9 /\
   ms10.REG RName_6usr = (31 >< 0) (n2w s.fuel : word64) /\ ms10.REG RName_7usr = (63 >< 32) (n2w s.fuel : word64) /\
   ms10.REG RName_8usr = n2w (p.mem_size + 1 - 1) /\ ms10.REG RName_10usr = n2w (p.mem_size + 1 - 2) /\
   ms10.REG RName_11usr = n2w (p.mem_size + 1 - 4) /\ ms10.REG RName_LRusr = n2w (p.mem_size + 1 - 8)`
    by (rpt conj_tac >> asm_simp_tac run_ss []) >>
  rpt (qpat_x_assum `(_ : arm_state).REG = _` kall_tac) >>
  qexists_tac `ms10` >> rtc_facts >> rpt conj_tac
  >- chain_tac rtc_trans []
  >- asm_rewrite_tac []
  >- (asm_rewrite_tac [arm32_rel_def, arm32_st_def, arm32_mem_def, fuel_of_def, split64] >> rpt conj_tac
      >- (qx_gen_tac `j` >> strip_tac >> conj_tac >- fs [] >>
          `in_rng cx.cx_m p.mem_size (cx.cx_m + n2w j)` by (irule in_rng_at >> fs []) >>
          strip_tac >> imp_res_tac block_rng >> fs [apart_def] >> metis_tac [])
      >- (irule lim_regs >> asm_rewrite_tac [])
      >> fs [])
  >> asm_rewrite_tac []
QED

(* ---- 25: out ---- *)

Theorem sub_sp_run:
  arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (14w, Data (ArithLogicImmediate (2w, F, 13w, 13w, 48w)))) ==>
  ?ms'. arm32_next ms ms' /\ arm32_ok ms' /\ ms'.MEM = ms.MEM /\
        ms'.REG = (RName_PC =+ ms.REG RName_PC + 4w) ((RName_SPusr =+ ms.REG RName_SPusr - 48w) ms.REG)
Proof
  strip_tac >> `!x : word32. x + 0xFFFFFFD0w = x - 48w` by (rw [wordsTheory.word_sub_def] >> EVAL_TAC) >>
  mp_tac (Q.SPEC `ms` step_sub_sp) >> asm_rewrite_tac [] >>
  disch_then (fn th => rewrite_tac [arm32_next_def, th]) >>
  simp_tac std_ss [optionTheory.SOME_11] >> asm_simp_tac upd_ss upd_rws >>
  metis_tac [ok_next, combinTheory.UPDATE_COMMUTES]
QED

Theorem add_sp_run:
  arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (14w, Data (ArithLogicImmediate (4w, F, 13w, 13w, 48w)))) ==>
  ?ms'. arm32_next ms ms' /\ arm32_ok ms' /\ ms'.MEM = ms.MEM /\
        ms'.REG = (RName_PC =+ ms.REG RName_PC + 4w) ((RName_SPusr =+ ms.REG RName_SPusr + 48w) ms.REG)
Proof
  strip_tac >> mp_tac (Q.SPEC `ms` step_add_sp) >> asm_rewrite_tac [] >>
  disch_then (fn th => rewrite_tac [arm32_next_def, th]) >>
  simp_tac std_ss [optionTheory.SOME_11] >> asm_simp_tac upd_ss upd_rws >>
  metis_tac [ok_next, combinTheory.UPDATE_COMMUTES]
QED

Theorem bx_lr_run:
  arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (14w, Branch (BranchExchange 14w))) /\ aligned 2 (ms.REG RName_LRusr) ==>
  ?ms'. arm32_next ms ms' /\ arm32_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.REG = (RName_PC =+ ms.REG RName_LRusr) ms.REG
Proof
  strip_tac >> imp_res_tac al_bits >> mp_tac (Q.SPEC `ms` step_bx14) >> asm_rewrite_tac [] >>
  disch_then (fn th => rewrite_tac [arm32_next_def, th]) >>
  simp_tac std_ss [optionTheory.SOME_11] >> asm_simp_tac upd_ss upd_rws >>
  qpat_x_assum `arm32_ok ms` mp_tac >> simp_tac upd_ss (arm32_ok_def :: upd_rws) >> rw []
QED

(* What a call returns with: the state the machine stopped in, and the caller's registers back. *)
Definition at_end_def:
  at_end sc k cx p Inv sav s ms <=>
    cb sc k cx p s ms.MEM /\ Inv ms.MEM /\ arm32_ok ms /\ ms.REG RName_PC = EL 7 sav /\ ms.REG RName_SPusr = cx.cx_sp + 48w /\
    ms.REG RName_9usr = cx.cx_r9 /\ !j. j < 8 ==> ms.REG (EL j saved) = EL j sav
End

fun sav_facts (asl, g) =
  (qpat_assum `!j. j < 8 ==> word_at _ _ (EL j _)` (fn th =>
     strip_assume_tac (SIMP_RULE std_ss [] (LIST_CONJ (List.tabulate (8, fn j => SPEC (numSyntax.term_of_int j) th)))))) (asl, g);

Theorem leave_correct:
  keep k stp cx base ws Inv sav ms.MEM /\ parts ms.MEM base /\ lay_ok k cx p base ws /\ arm32_ok ms /\
  ms.REG RName_PC = at base 25 /\ ms.REG RName_SPusr = cx.cx_sp /\ aligned 2 (EL 7 sav) ==>
  ?ms'. RTC arm32_next ms ms' /\ ms'.MEM = ms.MEM /\ arm32_ok ms' /\ ms'.REG RName_SPusr = cx.cx_sp + 48w /\
        ms'.REG RName_PC = EL 7 sav /\ ms'.REG RName_9usr = ms.REG RName_9usr /\
        !j. j < 8 ==> ms'.REG (EL j saved) = EL j sav
Proof
  rewrite_tac [keep_def] >> strip_tac >> imp_res_tac leave_at >> sav_facts >>
  `aligned 2 cx.cx_sp` by (fs [lay_ok_def] >> metis_tac [al32]) >>
  go (LD 4 13) [`ms`, `8`, `EL 0 sav`] `ms1` [] >>
  go (LD 5 13) [`ms1`, `12`, `EL 1 sav`] `ms2` [] >>
  go (LD 6 13) [`ms2`, `16`, `EL 2 sav`] `ms3` [] >>
  go (LD 7 13) [`ms3`, `20`, `EL 3 sav`] `ms4` [] >>
  go (LD 8 13) [`ms4`, `24`, `EL 4 sav`] `ms5` [] >>
  go (LD 10 13) [`ms5`, `28`, `EL 5 sav`] `ms6` [] >>
  go (LD 11 13) [`ms6`, `32`, `EL 6 sav`] `ms7` [] >>
  go (LD 14 13) [`ms7`, `36`, `EL 7 sav`] `ms8` [] >>
  goi add_sp_run [`ms` |-> `ms8`] `ms9` [] >>
  goi bx_lr_run [`ms` |-> `ms9`] `ms10` [] >>
  qexists_tac `ms10` >> rtc_facts >> rpt conj_tac
  >- chain_tac rtc_trans []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_simp_tac run_ss []
  >- asm_simp_tac run_ss []
  >- asm_simp_tac run_ss []
  >> rpt strip_tac >> `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7` by decide_tac >>
  asm_simp_tac (run_ss ++ listSimps.LIST_ss) [saved_def]
QED

(* ---- 0: in ---- *)

Theorem code_keep:
  word_at M (at base h) v /\ h < LENGTH (ws : word32 list) /\ 4 * LENGTH ws <= dimword (:32) /\
  (!z. in_rng base (4 * LENGTH ws) z ==> M' z = M z) ==> word_at M' (at base h) v
Proof
  rw [at_def] >> ex_tac word_keep [`M`, `4 * LENGTH ws`] >> fs []
QED

Theorem write_out:
  ~in_rng a n z /\ i + 4 <= n /\ n <= dimword (:32) ==> write4 M (a + n2w i) v z = M z
Proof
  strip_tac >> irule write4_other >> strip_tac >> `in_rng a n z` by (ex_tac rng_sub [`i`, `4`] >> fs []) >> fs []
QED

Theorem write_out0:
  ~in_rng a n z /\ 4 <= n /\ n <= dimword (:32) ==> write4 M a v z = M z
Proof
  strip_tac >> mp_tac (Q.INST [`i` |-> `0`] write_out) >> simp []
QED

Theorem sub_len:
  sub_at ws h xs ==> h + LENGTH xs <= LENGTH ws
Proof
  rw [sub_at_def] >> simp []
QED

Theorem cb_keep:
  cb sc k cx p s M /\ p.mem_size <= dimword (:32) /\
  (!z. in_rng k 56 z \/ in_rng cx.cx_r 128 z \/ in_rng cx.cx_m p.mem_size z ==> M' z = M z) ==> cb sc k cx p s M'
Proof
  rewrite_tac [cb_def, dword_at_def] >> strip_tac >>
  `!j k'. j < 16 /\ k' < 8 ==> M' (cx.cx_r + n2w (8 * j + k')) = M (cx.cx_r + n2w (8 * j + k'))`
    by (rpt strip_tac >> first_assum irule >> disj2_tac >> disj1_tac >> irule in_rng_at >> simp []) >>
  `!j. j < p.mem_size ==> M' (cx.cx_m + n2w j) = M (cx.cx_m + n2w j)`
    by (rpt strip_tac >> qpat_assum `!z. in_rng k 56 z \/ _ ==> _` irule >> disj2_tac >> disj2_tac >> irule in_rng_at >> simp []) >>
  norm_asm >>
  `!z. in_rng k 56 z ==> M' z = M z` by metis_tac [] >>
  `!off v. word_at M (k + n2w off) v /\ off + 4 <= 56 ==> word_at M' (k + n2w off) v`
    by (rpt strip_tac >> ex_tac word_keep [`M`, `56`] >> fs []) >>
  `!v. word_at M k v ==> word_at M' k v` by (rpt strip_tac >> ex_tac word_keep0 [`M`, `56`] >> fs []) >>
  simp_tac std_ss [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> rpt conj_tac >> rpt strip_tac >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC) >> TRY (res_tac >> NO_TAC) >>
  TRY (res_tac >> FIRST_ASSUM (fn th => irule th >> fs [] >> NO_TAC)) >>
  TRY (FIRST_ASSUM (fn th => irule th >> fs [] >> NO_TAC)) >>
  fs [regs_at_def]
QED

Theorem cb_stack:
  cb sc k cx p s M /\ lay_ok k cx p base ws /\ (!z. ~in_rng cx.cx_sp 48 z ==> M' z = M z) ==> cb sc k cx p s M'
Proof
  strip_tac >> ex_tac cb_keep [`M`] >> fs [lay_ok_def] >> rpt strip_tac >> first_x_assum irule >> fs [apart_def] >>
  metis_tac []
QED

Definition at_entry_def:
  at_entry sc k stp cx p base ws Inv s ms <=>
    cb sc k cx p s ms.MEM /\ words_at ms.MEM base ws /\ Inv ms.MEM /\ arm32_ok ms /\ ms.REG RName_PC = base /\
    ms.REG RName_0usr = k /\ ms.REG RName_1usr = stp /\ ms.REG RName_SPusr = cx.cx_sp + 48w /\
    ms.REG RName_9usr = cx.cx_r9 /\ aligned 2 (ms.REG RName_LRusr)
End

(* Memory outside a range written by stores inside it: the stack's, or the control block's. *)
val imp = REWRITE_RULE [GSYM AND_IMP_INTRO];
val apart_simp =
  qpat_assum `apart cx.cx_sp 48 base _` (fn ap =>
    asm_simp_tac run_ss [MATCH_MP (imp write_apart) ap, MATCH_MP (imp write_apart0) ap, wordsTheory.dimword_32]);
val out_simp =
  qpat_assum `~in_rng _ _ _` (fn h =>
    asm_simp_tac run_ss [MATCH_MP (imp write_out) h, MATCH_MP (imp write_out0) h, wordsTheory.dimword_32]);

(* A word read back through the stores after it: the one that wrote it, or one that kept it. *)
val peel =
  rpt (MATCH_ACCEPT_TAC write4_at ORELSE
       ((irule word_write0 ORELSE irule word_write0' ORELSE irule word_write) >> rpt conj_tac >>
        TRY (simp [wordsTheory.dimword_32] >> NO_TAC)));

(* The code word at h in the memory of the state nm, from the one in ms.MEM: the stores between are to the stack. *)
fun cw nm h ins =
  [QUOTE ("word_at " ^ nm ^ ".MEM (" ^ nm ^ ".REG RName_PC) (enc (" ^ ins ^ "))")] by
    (sg [QUOTE (nm ^ ".REG RName_PC = at base " ^ Int.toString h)] >- asm_simp_tac run_ss [] >>
     pop_assum SUBST1_TAC >> irule code_keep >> qexists_tac `ms.MEM` >> qexists_tac `ws` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     TRY (qpat_x_assum `53 <= LENGTH ws` mp_tac >> simp_tac arith_ss [] >> NO_TAC) >>
     rpt strip_tac >> apart_simp);

Theorem enter_correct:
  at_entry sc k stp cx p base ws Inv s ms /\ lay_ok k cx p base ws /\ inv_ok k cx p Inv /\ sub_at ws 0 (MAP enc shared) ==>
  ?ms'. RTC arm32_next ms ms' /\ at_status sc k stp cx p base ws Inv (MAP ms.REG saved) s ms'
Proof
  rewrite_tac [at_entry_def] >> strip_tac >>
  `parts ms.MEM base` by metis_tac [words_parts] >> imp_res_tac enter_at >>
  `53 <= LENGTH ws` by (imp_res_tac sub_len >> fs [shared_lens]) >>
  `4 * LENGTH ws <= dimword (:32) /\ aligned 2 cx.cx_sp /\ aligned 2 base /\ apart cx.cx_sp 48 base (4 * LENGTH ws)`
    by (fs [lay_ok_def] >> metis_tac [al32]) >>
  `ms.REG RName_PC = at base 0` by simp [at_def] >>
  goi sub_sp_run [`ms` |-> `ms`] `ms1` [] >>
  `ms1.REG RName_SPusr = cx.cx_sp` by asm_simp_tac run_ss [wordsTheory.WORD_ADD_SUB] >>
  go (ST 0 13) [`ms1`, `0`] `ms2` [] >>
  cw "ms2" 2 "stri 1w 13w 4" >> go (ST 1 13) [`ms2`, `4`] `ms3` [] >>
  cw "ms3" 3 "stri 4w 13w 8" >> go (ST 4 13) [`ms3`, `8`] `ms4` [] >>
  cw "ms4" 4 "stri 5w 13w 12" >> go (ST 5 13) [`ms4`, `12`] `ms5` [] >>
  cw "ms5" 5 "stri 6w 13w 16" >> go (ST 6 13) [`ms5`, `16`] `ms6` [] >>
  cw "ms6" 6 "stri 7w 13w 20" >> go (ST 7 13) [`ms6`, `20`] `ms7` [] >>
  cw "ms7" 7 "stri 8w 13w 24" >> go (ST 8 13) [`ms7`, `24`] `ms8` [] >>
  cw "ms8" 8 "stri 10w 13w 28" >> go (ST 10 13) [`ms8`, `28`] `ms9` [] >>
  cw "ms9" 9 "stri 11w 13w 32" >> go (ST 11 13) [`ms9`, `32`] `ms10` [] >>
  cw "ms10" 10 "stri 14w 13w 36" >> go (ST 14 13) [`ms10`, `36`] `ms11` [] >>
  cw "ms11" 11 "br_at 14w 11 35" >> goi b_run [`ms` |-> `ms11`, `h` |-> `11`, `t` |-> `35`, `base` |-> `base`] `ms12` [] >>
  `!z. ~in_rng cx.cx_sp 48 z ==> ms12.MEM z = ms.MEM z`
    by (rpt strip_tac >> out_simp) >>
  `!z. in_rng base (4 * LENGTH ws) z ==> ms12.MEM z = ms.MEM z` by (rpt strip_tac >> apart_simp) >>
  qexists_tac `ms12` >> rtc_facts >> conj_tac >- chain_tac rtc_trans [] >>
  rewrite_tac [at_status_def, keep_def] >> rpt conj_tac
  >- (irule cb_stack >> metis_tac [])
  >- (mp_tac (Q.INST [`M` |-> `ms.MEM`, `M'` |-> `ms12.MEM`] words_keep) >>
      impl_tac >- asm_rewrite_tac [] >> simp [])
  >- (qpat_x_assum `inv_ok _ _ _ _` (fn th => mp_tac (Q.SPECL [`ms.MEM`, `ms12.MEM`] (REWRITE_RULE [inv_ok_def] th))) >>
      impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> rewrite_tac [own_def, DE_MORGAN_THM] >> rpt strip_tac >>
                   qpat_x_assum `!z. ~in_rng cx.cx_sp 48 z ==> _` irule >> first_assum ACCEPT_TAC) >>
      rewrite_tac [])
  >- (asm_simp_tac run_ss [] >> peel)
  >- (asm_simp_tac run_ss [] >> peel)
  >- (rpt strip_tac >> `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7` by decide_tac >>
      fs [] >> asm_simp_tac (run_ss ++ listSimps.LIST_ss) [saved_def] >> peel)
  >> asm_simp_tac run_ss []
QED

(* ---- 12, 14 and 18: the hand-over, and the call of vm_step ---- *)

(* The control block but its fuel. *)
Definition cbx_def:
  cbx sc k cx p (s : state) M <=>
    dword_at M k (n2w s.pc) /\ dword_at M (k + 16w) (sc s.stat) /\ (!v. s.stat = Halted v ==> dword_at M (k + 24w) v) /\
    word_at M (k + 32w) cx.cx_r /\ word_at M (k + 40w) cx.cx_m /\ word_at M (k + 48w) (n2w p.mem_size) /\
    regs_at M cx.cx_r s.regs /\ (!j. j < p.mem_size ==> M (cx.cx_m + n2w j) = s.mem j) /\ s.pc < dimword (:64)
End

Theorem cb_cbx:
  cb sc k cx p s M ==> cbx sc k cx p s M
Proof
  rw [cb_def, cbx_def]
QED

Theorem pc_lo:
  n < dimword (:32) ==> ((31 >< 0) (n2w n : word64) : word32) = n2w n /\ ((63 >< 32) (n2w n : word64) : word32) = 0w
Proof
  strip_tac >> `(n2w n : word64) = w2w (n2w n : word32)` by fs [wordsTheory.w2w_def, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  pop_assum SUBST1_TAC >> Q.SPEC_TAC (`(n2w n : word32)`, `x`) >> BBLAST_TAC
QED

Theorem fuel_split:
  (((h : word32) @@ (l : word32)) : word64) = v ==> l = (31 >< 0) v /\ h = (63 >< 32) v
Proof
  strip_tac >> pop_assum (SUBST1_TAC o SYM) >> BBLAST_TAC
QED

Theorem regs_keep:
  regs_at M a r /\ (!z. in_rng a 128 z ==> M' z = M z) ==> regs_at M' a r
Proof
  rw [regs_at_def] >> `in_rng a 128 (a + n2w (8 * j + k))` by (irule in_rng_at >> simp []) >> metis_tac []
QED

Theorem mem_keep:
  (!j. j < n ==> M (a + n2w j) = f j) /\ n <= dimword (:32) /\ (!z. in_rng a n z ==> M' z = M z) /\ j < n ==>
  M' (a + n2w j) = f j
Proof
  strip_tac >> `in_rng a n (a + n2w j)` by (irule in_rng_at >> simp []) >> metis_tac []
QED

(* The goals of a control block after two stores to it. *)
val cb_fin =
  FIRST [first_assum ACCEPT_TAC,
         simp_tac (srw_ss()) [] >> NO_TAC,
         peel >> first_assum ACCEPT_TAC >> NO_TAC,
         rpt strip_tac >> qpat_x_assum `!v. _ = Halted v ==> _` drule >> strip_tac >> peel >> first_assum ACCEPT_TAC >> NO_TAC,
         ex_tac regs_keep [`M`] >> conj_tac >> first_assum ACCEPT_TAC >> NO_TAC,
         rpt strip_tac >> ex_tac mem_keep [`M`, `p.mem_size`] >> rpt conj_tac >> first_assum ACCEPT_TAC >> NO_TAC];

(* Memory of the registers and of the instance kept by stores to the control block. *)
fun rm_tac M' =
  `apart k 56 cx.cx_r 128 /\ apart k 56 cx.cx_m p.mem_size /\ p.mem_size <= dimword (:32)` by (fs [lay_ok_def] >> decide_tac) >>
  qpat_assum `apart k 56 cx.cx_r _` (fn a1 => qpat_assum `apart k 56 cx.cx_m _` (fn a2 =>
    let val rws = [MATCH_MP (imp write_apart) a1, MATCH_MP (imp write_apart0) a1, MATCH_MP (imp write_apart) a2,
                   MATCH_MP (imp write_apart0) a2, wordsTheory.dimword_32] in
      [QUOTE "!z. in_rng cx.cx_r 128 z ==> ", ANTIQUOTE M', QUOTE " z = M z"] by (rpt strip_tac >> asm_simp_tac run_ss rws) >>
      [QUOTE "!z. in_rng cx.cx_m p.mem_size z ==> ", ANTIQUOTE M', QUOTE " z = M z"] by (rpt strip_tac >> asm_simp_tac run_ss rws)
    end));

(* The fuel from r6 and r7, after the pc. *)
Theorem cbx_fuel:
  cbx sc k cx p s M /\ lay_ok k cx p base ws /\ s.fuel < dimword (:64) /\ (((hi : word32) @@ (lo : word32)) : word64) = n2w s.fuel ==>
  cb sc k cx p s (write4 (write4 M (k + 8w) lo) (k + 12w) hi)
Proof
  strip_tac >> drule fuel_split >>
  disch_then (fn th => rewrite_tac [cb_def, dword_at_def, GSYM (CONJUNCT1 th), GSYM (CONJUNCT2 th)]) >>
  qpat_x_assum `cbx _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [cbx_def, dword_at_def]) >>
  rm_tac ``write4 (write4 M (k + 8w) lo) (k + 12w) hi`` >> norm_asm >>
  simp_tac std_ss [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> rpt conj_tac >> cb_fin
QED

(* The pc from r0, below 2^32, with the status Running. *)
Theorem cbx_pc:
  ctl k cx p M /\ regs_at M cx.cx_r s.regs /\ (!j. j < p.mem_size ==> M (cx.cx_m + n2w j) = s.mem j) /\ s.stat = Running /\
  sc Running = 0w /\ s.pc < dimword (:32) /\ lay_ok k cx p base ws ==>
  cbx sc k cx p s (write4 (write4 M k (n2w s.pc)) (k + 4w) 0w)
Proof
  strip_tac >> `s.pc < dimword (:64)` by (`dimword (:32) < dimword (:64)` by EVAL_TAC >> decide_tac) >>
  drule pc_lo >> disch_then (fn th => rewrite_tac [cbx_def, dword_at_def, th]) >>
  qpat_x_assum `ctl _ _ _ _` (strip_assume_tac o REWRITE_RULE [ctl_def, dword_at_def]) >>
  qpat_assum `s.stat = Running` (fn th => rewrite_tac [th]) >> qpat_assum `sc Running = 0w` (fn th => rewrite_tac [th]) >>
  rm_tac ``write4 (write4 M k (n2w s.pc)) (k + 4w) 0w`` >> norm_asm >>
  simp_tac std_ss [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> rpt conj_tac >> cb_fin
QED

Theorem keep_mem:
  keep k stp cx base ws Inv sav M /\ 4 * LENGTH ws <= dimword (:32) /\ Inv M' /\
  (!z. in_rng cx.cx_sp 48 z ==> M' z = M z) /\ (!z. in_rng base (4 * LENGTH ws) z ==> M' z = M z) ==>
  keep k stp cx base ws Inv sav M'
Proof
  rewrite_tac [keep_def] >> strip_tac >>
  `!off v. word_at M (cx.cx_sp + n2w off) v /\ off + 4 <= 48 ==> word_at M' (cx.cx_sp + n2w off) v`
    by (rpt strip_tac >> ex_tac word_keep [`M`, `48`] >> fs []) >>
  rpt conj_tac
  >- (ex_tac words_keep [`M`] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >- first_assum ACCEPT_TAC
  >- (ex_tac word_keep0 [`M`, `48`] >> fs [])
  >- (first_x_assum (qspecl_then [`4`, `stp`] mp_tac) >> simp [])
  >> rpt strip_tac >> first_x_assum (qspecl_then [`8 + 4 * j`, `EL j sav`] mp_tac) >> simp []
QED

Theorem keep_k:
  keep k stp cx base ws Inv sav M /\ lay_ok k cx p base ws /\ inv_ok k cx p Inv /\ (!z. ~in_rng k 16 z ==> M' z = M z) ==>
  keep k stp cx base ws Inv sav M'
Proof
  strip_tac >> ex_tac keep_mem [`M`] >>
  `apart k 56 cx.cx_sp 48 /\ apart k 56 base (4 * LENGTH ws) /\ 4 * LENGTH ws <= dimword (:32)` by (fs [lay_ok_def] >> decide_tac) >>
  `!z. in_rng k 16 z ==> in_rng k 56 z` by rw [in_rng_def] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC
  >- (qpat_x_assum `inv_ok _ _ _ _` (fn th => irule (REWRITE_RULE [inv_ok_def] th)) >> qexists_tac `M` >> conj_tac
      >- fs [keep_def] >>
      rewrite_tac [own_def, DE_MORGAN_THM] >> rpt strip_tac >> first_x_assum irule >> first_assum ACCEPT_TAC)
  >> rpt strip_tac >> first_x_assum irule >> fs [apart_def] >> metis_tac []
QED

(* 18, with the pc in the control block and the fuel in r7 and r6. *)
Definition at_call_def:
  at_call sc k stp cx p base ws Inv sav s ms <=>
    cbx sc k cx p s ms.MEM /\ keep k stp cx base ws Inv sav ms.MEM /\ arm32_ok ms /\ s.stat = Running /\ s.fuel < dimword (:64) /\
    ((ms.REG RName_7usr @@ ms.REG RName_6usr) : word64) = n2w s.fuel /\ ms.REG RName_PC = at base 18 /\ ms.REG RName_12usr = k /\
    ms.REG RName_SPusr = cx.cx_sp /\ ms.REG RName_9usr = cx.cx_r9
End

val miss_at' = SIMP_RULE std_ss [LENGTH] miss_at;
val call_at' = SIMP_RULE std_ss [LENGTH] call_at;

val apart_k =
  qpat_assum `apart k 56 base _` (fn ap =>
    asm_simp_tac run_ss [MATCH_MP (imp write_apart) ap, MATCH_MP (imp write_apart0) ap, wordsTheory.dimword_32]);

(* The code word at h in the memory of the state nm, from the one in ms.MEM: the stores between are to the control block. *)
fun cwk nm h ins =
  [QUOTE ("word_at " ^ nm ^ ".MEM (" ^ nm ^ ".REG RName_PC) (enc (" ^ ins ^ "))")] by
    (sg [QUOTE (nm ^ ".REG RName_PC = at base " ^ Int.toString h)] >- asm_simp_tac run_ss [] >>
     pop_assum SUBST1_TAC >> irule code_keep >> qexists_tac `ms.MEM` >> qexists_tac `ws` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     TRY (qpat_x_assum `53 <= LENGTH ws` mp_tac >> simp_tac arith_ss [] >> NO_TAC) >>
     rpt strip_tac >> apart_k);

(* 14: a hand-over, its pc below 2^32. *)
Theorem hand_correct:
  hand cx p base s ms /\ s.pc < dimword (:32) /\ sc Running = 0w /\ ctl k cx p ms.MEM /\ keep k stp cx base ws Inv sav ms.MEM /\
  lay_ok k cx p base ws /\ inv_ok k cx p Inv /\ sub_at ws 0 (MAP enc shared) ==>
  ?ms'. RTC arm32_next ms ms' /\ at_call sc k stp cx p base ws Inv sav s ms'
Proof
  rewrite_tac [hand_def, p_step_def] >> strip_tac >>
  `arm32_ok ms /\ regs_at ms.MEM cx.cx_r s.regs /\ (!j. j < p.mem_size ==> ms.MEM (cx.cx_m + n2w j) = s.mem j) /\
   ms.REG RName_SPusr = cx.cx_sp /\ ms.REG RName_9usr = cx.cx_r9 /\ s.fuel < dimword (:64) /\
   ((ms.REG RName_7usr @@ ms.REG RName_6usr) : word64) = n2w s.fuel`
    by (fs [arm32_rel_def, arm32_st_def, arm32_mem_def, fuel_of_def] >> metis_tac []) >>
  qpat_x_assum `arm32_rel _ _ _ _` kall_tac >>
  `words_at ms.MEM base ws /\ word_at ms.MEM cx.cx_sp k` by fs [keep_def] >>
  `parts ms.MEM base` by metis_tac [words_parts] >> imp_res_tac step_at >>
  `53 <= LENGTH ws` by (imp_res_tac sub_len >> fs [shared_lens]) >>
  `4 * LENGTH ws <= dimword (:32) /\ aligned 2 k /\ aligned 2 cx.cx_sp /\ apart k 56 base (4 * LENGTH ws)`
    by (fs [lay_ok_def] >> metis_tac [al32]) >>
  go (LD 12 13) [`ms`, `0`, `k`] `ms1` [] >>
  go (ST 0 12) [`ms1`, `0`] `ms2` [] >>
  cwk "ms2" 16 "14w, Data (Move (F, F, 1w, 0w))" >> goi mov1_run [`ms` |-> `ms2`] `ms3` [] >>
  cwk "ms3" 17 "stri 1w 12w 4" >> go (ST 1 12) [`ms3`, `4`] `ms4` [] >>
  `ms4.MEM = write4 (write4 ms.MEM k (n2w s.pc)) (k + 4w) 0w` by asm_simp_tac run_ss [] >>
  `!z. ~in_rng k 16 z ==> ms4.MEM z = ms.MEM z` by (rpt strip_tac >> out_simp) >>
  qexists_tac `ms4` >> rtc_facts >> conj_tac >- chain_tac rtc_trans [] >>
  rewrite_tac [at_call_def] >> rpt conj_tac
  >- (qpat_assum `ms4.MEM = write4 (write4 _ _ _) _ _` SUBST1_TAC >> ex_tac cbx_pc [`base`, `ws`] >>
      rpt conj_tac >> first_assum ACCEPT_TAC)
  >- (ex_tac keep_k [`ms.MEM`, `p`] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >> TRY (first_assum ACCEPT_TAC) >> asm_simp_tac run_ss []
QED

(* 12: a hand-over whose pc is in the control block, from the dispatch. *)
Theorem miss_correct:
  arm32_rel cx p s ms /\ s.stat = Running /\ ms.REG RName_PC = at base 12 /\ cb sc k cx p s ms.MEM /\
  keep k stp cx base ws Inv sav ms.MEM /\ lay_ok k cx p base ws /\ parts ms.MEM base ==>
  ?ms'. RTC arm32_next ms ms' /\ ms'.MEM = ms.MEM /\ at_call sc k stp cx p base ws Inv sav s ms'
Proof
  strip_tac >>
  `arm32_ok ms /\ ms.REG RName_SPusr = cx.cx_sp /\ ms.REG RName_9usr = cx.cx_r9 /\ s.fuel < dimword (:64) /\
   ((ms.REG RName_7usr @@ ms.REG RName_6usr) : word64) = n2w s.fuel`
    by fs [arm32_rel_def, arm32_st_def, fuel_of_def] >>
  qpat_x_assum `arm32_rel _ _ _ _` kall_tac >>
  `word_at ms.MEM cx.cx_sp k` by fs [keep_def] >> imp_res_tac miss_at' >>
  `aligned 2 cx.cx_sp` by (fs [lay_ok_def] >> metis_tac [al32]) >>
  go (LD 12 13) [`ms`, `0`, `k`] `ms1` [] >>
  goi b_run [`ms` |-> `ms1`, `h` |-> `13`, `t` |-> `18`, `base` |-> `base`] `ms2` [] >>
  `ms2.MEM = ms.MEM` by asm_simp_tac run_ss [] >>
  qexists_tac `ms2` >> rtc_facts >> conj_tac >- chain_tac rtc_trans [] >> conj_tac >- first_assum ACCEPT_TAC >>
  rewrite_tac [at_call_def] >> qpat_assum `ms2.MEM = ms.MEM` SUBST1_TAC >> rpt conj_tac
  >- (irule cb_cbx >> first_assum ACCEPT_TAC)
  >> TRY (first_assum ACCEPT_TAC) >> asm_simp_tac run_ss []
QED

(* 18: the fuel into the control block, and the call; then to 35. *)
Theorem call_correct:
  at_call sc k stp cx p base ws Inv sav s ms /\ lay_ok k cx p base ws /\ inv_ok k cx p Inv /\ sub_at ws 0 (MAP enc shared) /\
  vm_call_ok ext sc fo host k stp cx p base ws Inv ==>
  ?ms'. RTC (sys ext) (ms, w : 'w) (ms', SND (step fo host p s w)) /\
        at_status sc k stp cx p base ws Inv sav (FST (step fo host p s w)) ms'
Proof
  rewrite_tac [at_call_def] >> strip_tac >>
  `words_at ms.MEM base ws` by fs [keep_def] >>
  `parts ms.MEM base` by metis_tac [words_parts] >> imp_res_tac call_at' >>
  `53 <= LENGTH ws` by (imp_res_tac sub_len >> fs [shared_lens]) >>
  `4 * LENGTH ws <= dimword (:32) /\ aligned 2 k /\ aligned 2 cx.cx_sp /\ apart k 56 base (4 * LENGTH ws)`
    by (fs [lay_ok_def] >> metis_tac [al32]) >>
  go (ST 6 12) [`ms`, `8`] `ms1` [] >>
  cwk "ms1" 19 "stri 7w 12w 12" >> go (ST 7 12) [`ms1`, `12`] `ms2` [] >>
  `ms2.MEM = write4 (write4 ms.MEM (k + 8w) (ms.REG RName_6usr)) (k + 12w) (ms.REG RName_7usr)` by asm_simp_tac run_ss [] >>
  `cb sc k cx p s ms2.MEM`
    by (qpat_assum `ms2.MEM = write4 (write4 _ _ _) _ _` SUBST1_TAC >> ex_tac cbx_fuel [`base`, `ws`] >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `!z. ~in_rng k 16 z ==> ms2.MEM z = ms.MEM z` by (rpt strip_tac >> out_simp) >>
  `keep k stp cx base ws Inv sav ms2.MEM` by (ex_tac keep_k [`ms.MEM`, `p`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `keep _ _ _ _ _ _ _ ms2.MEM` (strip_assume_tac o REWRITE_RULE [keep_def]) >>
  `parts ms2.MEM base` by (irule words_parts >> qexists_tac `ws` >> conj_tac >> first_assum ACCEPT_TAC) >>
  rpt (qpat_x_assum `ms1.MEM = _` kall_tac) >> rpt (qpat_x_assum `ms2.MEM = _` kall_tac) >>
  qpat_x_assum `!z. ~in_rng k 16 z ==> _` kall_tac >>
  imp_res_tac call_at' >>
  goi mov0_run [`ms` |-> `ms2`] `ms3` [] >>
  goi mov1_run [`ms` |-> `ms3`] `ms4` [] >>
  go (LD 12 13) [`ms4`, `4`, `stp`] `ms5` [] >>
  `ms5.MEM = ms2.MEM` by asm_simp_tac run_ss [] >>
  qpat_assum `vm_call_ok _ _ _ _ _ _ _ _ _ _ _`
    (fn th => qspecl_then [`ms5`, `s`, `w`] mp_tac (REWRITE_RULE [vm_call_ok_def] th)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_simp_tac run_ss []) >>
  disch_then (qx_choose_then `ms6` strip_assume_tac) >>
  `(!z. in_rng cx.cx_sp 48 z ==> ms6.MEM z = ms2.MEM z) /\ (!z. in_rng base (4 * LENGTH ws) z ==> ms6.MEM z = ms2.MEM z)`
    by (qpat_x_assum `ms5.MEM = ms2.MEM` (SUBST1_TAC o SYM) >> rpt strip_tac >> first_x_assum irule >> asm_rewrite_tac []) >>
  `keep k stp cx base ws Inv sav ms6.MEM` by (ex_tac keep_mem [`ms2.MEM`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `words_at ms6.MEM base ws` by fs [keep_def] >>
  `parts ms6.MEM base` by (irule words_parts >> qexists_tac `ws` >> conj_tac >> first_assum ACCEPT_TAC) >>
  imp_res_tac call_at' >>
  `ms6.REG RName_PC = at base 24` by asm_simp_tac run_ss [] >>
  goi b_run [`ms` |-> `ms6`, `h` |-> `24`, `t` |-> `35`, `base` |-> `base`] `ms7` [] >>
  qexists_tac `ms7` >> rtc_facts >> conj_tac
  >- (irule sys_trans >> qexists_tac `(ms5, w)` >> conj_tac
      >- (irule sys_lift >> chain_tac rtc_trans []) >>
      irule sys_trans >> qexists_tac `(ms6, SND (step fo host p s w))` >> conj_tac >- first_assum ACCEPT_TAC >>
      irule sys_lift >> chain_tac rtc_trans []) >>
  rewrite_tac [at_status_def] >> qpat_assum `ms7.MEM = ms6.MEM` SUBST1_TAC >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >> asm_simp_tac run_ss []
QED

(* ---- The layout of the function ---- *)

Theorem flat_split[local]:
  !n i. i < n ==> ?rest. FLAT (GENLIST f n) = FLAT (GENLIST f i) ++ f i ++ rest
Proof
  Induct >> rw [GENLIST, SNOC_APPEND, FLAT_APPEND] >> Cases_on `i = n` >> fs [] >>
  `i < n` by decide_tac >> res_tac >> qexists_tac `rest ++ f n` >> simp []
QED

Theorem flat_len[local]:
  !n. LENGTH (FLAT (GENLIST f n)) = SUM (GENLIST (\i. LENGTH (f i)) n)
Proof
  Induct >> simp [GENLIST, SNOC_APPEND, FLAT_APPEND, SUM_APPEND]
QED

Theorem blk_len[local]:
  (\i. LENGTH (blk_words cov p i)) = blen cov p
Proof
  rw [FUN_EQ_THM, blk_words_def, blen_def] >> metis_tac [block_len]
QED

Theorem disp_len[local]:
  LENGTH (dispatch_code n) = 9
Proof
  simp [dispatch_code_def]
QED

Theorem tbl_len[local]:
  !n i. LENGTH (tbl h lc i n) = n
Proof
  Induct >> simp [tbl_def]
QED

Theorem words_len:
  LENGTH (arm32_words cov p) = if fits cov p then loc cov p p.code_len else 54
Proof
  rw [arm32_words_def, shared_lens, disp_len, tbl_len, loc_def, flat_len, blk_len] >> simp [goto_code_def, shared_lens]
QED

Theorem words_small:
  LENGTH (arm32_words cov p) < 4194304
Proof
  rw [words_len] >> fs [fits_def]
QED

Theorem sub_shared:
  sub_at (arm32_words cov p) 0 (MAP enc shared)
Proof
  rw [arm32_words_def, sub_at_def] >> metis_tac [APPEND_ASSOC]
QED

Theorem sub_dispatch[local]:
  fits cov p ==>
  sub_at (arm32_words cov p) 53 (MAP enc (dispatch_code p.code_len)) /\
  sub_at (arm32_words cov p) 60
    (MAP enc ([(14w, Data (Register (4w, F, 12w, 15w, 0w, SRType_LSL, 2))); (14w, Branch (BranchExchange 12w))] ++
              tbl 62 (loc cov p) 0 p.code_len))
Proof
  rw [arm32_words_def, sub_at_def]
  >- (qexistsl_tac [`MAP enc shared`, `MAP enc (tbl 62 (loc cov p) 0 p.code_len) ++ FLAT (GENLIST (blk_words cov p) p.code_len)`] >>
      simp [shared_lens])
  >> qexistsl_tac [`MAP enc (shared ++ TAKE 7 (dispatch_code p.code_len))`, `FLAT (GENLIST (blk_words cov p) p.code_len)`] >>
  simp [shared_lens, dispatch_code_def]
QED

Theorem sub_block[local]:
  fits cov p /\ i < p.code_len ==>
  sub_at (arm32_words cov p) (loc cov p i) (MAP enc (block (loc cov p) cov p (loc cov p i) i))
Proof
  rw [arm32_words_def, sub_at_def] >>
  `?rest. FLAT (GENLIST (blk_words cov p) p.code_len) =
          FLAT (GENLIST (blk_words cov p) i) ++ blk_words cov p i ++ rest` by metis_tac [flat_split] >>
  qexistsl_tac [`MAP enc (shared ++ dispatch_code p.code_len ++ tbl 62 (loc cov p) 0 p.code_len) ++
                 FLAT (GENLIST (blk_words cov p) i)`, `rest`] >>
  asm_rewrite_tac [GSYM blk_words_def] >> simp [shared_lens, disp_len, tbl_len, flat_len, blk_len, loc_def]
QED

Theorem sum_mono[local]:
  !n i. i < n ==> SUM (GENLIST f i) + f i <= SUM (GENLIST f n)
Proof
  Induct >> rw [GENLIST, SUM_SNOC] >> Cases_on `i = n` >> fs [] >> `i < n` by decide_tac >> res_tac >> decide_tac
QED

Theorem loc_bounds[local]:
  fits cov p /\ i < p.code_len ==> 62 + p.code_len <= loc cov p i /\ loc cov p i + blen cov p i < 4194304 /\ p.code_len < 4194304
Proof
  strip_tac >> fs [fits_def] >>
  `SUM (GENLIST (blen cov p) i) + blen cov p i <= SUM (GENLIST (blen cov p) p.code_len)` by metis_tac [sum_mono] >>
  fs [loc_def]
QED

(* ---- 53: the dispatch ---- *)

(* The pc as two words against the code's length. *)
Theorem pc_test[local]:
  n < dimword (:32) ==> (((63 >< 32) (v : word64) : word32) = 0w /\ ((31 >< 0) v : word32) <+ n2w n <=> w2n v < n)
Proof
  strip_tac >> Cases_on `((63 >< 32) (v : word64) : word32) = 0w` >> asm_rewrite_tac []
  >- (`w2n v = w2n ((31 >< 0) v : word32)`
        by (`v = w2w ((31 >< 0) v : word32)` by (pop_assum mp_tac >> BBLAST_TAC) >>
            pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >> simp [wordsTheory.w2n_w2w]) >>
      asm_rewrite_tac [wordsTheory.WORD_LO] >> fs [wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD])
  >> `0x100000000w <=+ v` by (pop_assum mp_tac >> BBLAST_TAC) >> fs [wordsTheory.WORD_LS] >> decide_tac
QED

(* Steps that change only the pc and r12 keep the relation. *)
Theorem rel_same:
  arm32_rel cx p s ms /\ arm32_ok ms' /\ ms'.MEM = ms.MEM /\
  (!r. r <> RName_PC /\ r <> RName_12usr ==> ms'.REG r = ms.REG r) ==> arm32_rel cx p s ms'
Proof
  rewrite_tac [arm32_rel_def, fuel_of_def] >> strip_tac >>
  `ms'.REG RName_7usr = ms.REG RName_7usr /\ ms'.REG RName_6usr = ms.REG RName_6usr`
    by (conj_tac >> first_x_assum irule >> simp []) >>
  asm_rewrite_tac [] >> qpat_x_assum `arm32_st _ _ _ _` (fn th => match_mp_tac (MATCH_MP st_frame' th)) >>
  asm_rewrite_tac [] >> rpt strip_tac >> first_x_assum irule >> fs [scratch_def]
QED

(* At p_jump with a pc inside the code in r0: on to its block. *)
Theorem table_jump:
  fits cov p /\ words_at ms.MEM base (arm32_words cov p) /\ arm32_rel cx p s ms /\ s.pc < p.code_len /\
  ms.REG RName_PC = at base p_jump /\ ms.REG RName_0usr = n2w s.pc ==>
  ?ms'. RTC arm32_next ms ms' /\ arm32_rel cx p s ms' /\ ms'.MEM = ms.MEM /\ ms'.REG RName_PC = at base (loc cov p s.pc)
Proof
  strip_tac >> `arm32_ok ms` by fs [arm32_rel_def, arm32_st_def] >>
  `code_at ms.MEM (at base 60)
     ([(14w, Data (Register (4w, F, 12w, 15w, 0w, SRType_LSL, 2))); (14w, Branch (BranchExchange 12w))] ++
      tbl 62 (loc cov p) 0 p.code_len)` by metis_tac [sub_dispatch, code_of_sub] >>
  `62 + p.code_len < 4194304 /\ loc cov p s.pc < 4194304` by (imp_res_tac loc_bounds >> decide_tac) >>
  inst_mp tbl_jump [`ms` |-> `ms`, `j` |-> `s.pc`, `n` |-> `p.code_len`, `lc` |-> `loc cov p`, `base` |-> `base`] >>
  impl_tac >- fs [p_jump_def] >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >> imp_res_tac arithmeticTheory.NRC_RTC >>
  qexists_tac `ms1` >> asm_rewrite_tac [] >> ex_tac rel_same [`ms`] >> asm_rewrite_tac []
QED

(* At 53 with the state's pc in r0 and r1: at the jump through the table, or at the miss. *)
Theorem dispatch_correct:
  words_at ms.MEM base (arm32_words cov p) /\ arm32_rel cx p s ms /\ s.pc < dimword (:64) /\ ms.REG RName_PC = at base 53 /\
  ms.REG RName_0usr = (31 >< 0) (n2w s.pc : word64) /\ ms.REG RName_1usr = (63 >< 32) (n2w s.pc : word64) ==>
  ?ms'. RTC arm32_next ms ms' /\ ms'.MEM = ms.MEM /\ arm32_rel cx p s ms' /\
        (fits cov p /\ s.pc < p.code_len /\ ms'.REG RName_PC = at base p_jump /\ ms'.REG RName_0usr = n2w s.pc \/
         ms'.REG RName_PC = at base 12)
Proof
  strip_tac >> `arm32_ok ms` by fs [arm32_rel_def, arm32_st_def] >> reverse (Cases_on `fits cov p`)
  >- (`sub_at (arm32_words cov p) 53 (MAP enc (goto_code 53 12))`
        by (rw [arm32_words_def, sub_at_def] >> qexistsl_tac [`MAP enc shared`, `[]`] >> simp [shared_lens]) >>
      `code_at ms.MEM (at base 53) (goto_code 53 12)` by metis_tac [code_of_sub] >>
      inst_mp b_run [`ms` |-> `ms`, `h` |-> `53`, `t` |-> `12`, `base` |-> `base`] >>
      impl_tac >- fs [goto_code_def, code_at_def] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
      qexists_tac `ms1` >> imp_res_tac rtc1 >> asm_rewrite_tac [] >> conj_tac
      >- (ex_tac rel_same [`ms`] >> asm_simp_tac run_ss [])
      >> asm_simp_tac run_ss []) >>
  `code_at ms.MEM (at base 53) (dispatch_code p.code_len)` by metis_tac [sub_dispatch, code_of_sub] >>
  `p.code_len < dimword (:32)` by fs [fits_def, loc_def] >>
  inst_mp dispatch_test [`ms` |-> `ms`, `n` |-> `p.code_len`, `base` |-> `base`] >> impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `arm32_rel cx p s ms1` by (ex_tac rel_same [`ms`] >> asm_rewrite_tac []) >>
  `ms1.REG RName_0usr = ms.REG RName_0usr` by (first_x_assum irule >> simp []) >>
  qexists_tac `ms1` >> imp_res_tac rtcn >> asm_rewrite_tac [] >>
  qpat_x_assum `ms1.REG RName_PC = _` mp_tac >>
  `w2n (n2w s.pc : word64) = s.pc` by asm_simp_tac std_ss [wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  asm_rewrite_tac [MATCH_MP pc_test (ASSUME ``p.code_len < dimword (:32)``)] >>
  Cases_on `s.pc < p.code_len` >> asm_rewrite_tac [p_jump_def] >>
  `s.pc < dimword (:32)` by decide_tac >> imp_res_tac pc_lo >> asm_rewrite_tac []
QED

(* ---- What the blocks leave alone ---- *)

Theorem im_apart:
  apart a n cx.cx_r 128 /\ apart a n cx.cx_m p.mem_size /\ in_rng a n z ==> ~in_im cx p z
Proof
  rewrite_tac [in_im_def, GSYM in_rng_def] >> strip_tac >> strip_tac
  >- metis_tac [apart_def]
  >> imp_res_tac block_rng >> metis_tac [apart_def]
QED

Theorem safe:
  lay_ok k cx p base ws ==> code_safe cx p base ws
Proof
  rw [code_safe_def] >> ex_tac im_apart [`base`, `4 * LENGTH ws`] >>
  fs [lay_ok_def] >> rpt conj_tac >> TRY (irule apart_sym >> first_assum ACCEPT_TAC) >> irule in_rng_at >> simp []
QED

Theorem ctl_keep:
  ctl k cx p M /\ (!z. in_rng k 56 z ==> M' z = M z) ==> ctl k cx p M'
Proof
  rewrite_tac [ctl_def, dword_at_def] >> strip_tac >> norm_asm >>
  `!off v. word_at M (k + n2w off) v /\ off + 4 <= 56 ==> word_at M' (k + n2w off) v`
    by (rpt strip_tac >> ex_tac word_keep [`M`, `56`] >> fs []) >>
  simp_tac std_ss [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> rpt conj_tac >> first_x_assum irule >> simp []
QED

Theorem ctl_out:
  ctl k cx p ms.MEM /\ lay_ok k cx p base ws /\ out cx p ms ms' ==> ctl k cx p ms'.MEM
Proof
  strip_tac >> ex_tac ctl_keep [`ms.MEM`] >> conj_tac >- first_assum ACCEPT_TAC >> rpt strip_tac >>
  fs [out_def] >> first_x_assum irule >> ex_tac im_apart [`k`, `56`] >> fs [lay_ok_def]
QED

Theorem keep_out:
  keep k stp cx base ws Inv sav ms.MEM /\ lay_ok k cx p base ws /\ inv_ok k cx p Inv /\ out cx p ms ms' ==>
  keep k stp cx base ws Inv sav ms'.MEM
Proof
  strip_tac >> fs [out_def] >> ex_tac keep_mem [`ms.MEM`] >> rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- fs [lay_ok_def]
  >- (qpat_x_assum `inv_ok _ _ _ _` (fn th => irule (REWRITE_RULE [inv_ok_def] th)) >> qexists_tac `ms.MEM` >> conj_tac
      >- fs [keep_def] >>
      rewrite_tac [own_def, DE_MORGAN_THM] >> rpt strip_tac >> first_x_assum irule >> rewrite_tac [in_im_def] >> strip_tac
      >- fs [in_rng_def]
      >> metis_tac [block_rng])
  >> rpt strip_tac >> first_x_assum irule >> fs [lay_ok_def]
  >- (ex_tac im_apart [`cx.cx_sp`, `48`] >> rpt conj_tac >> TRY (irule apart_sym) >> first_assum ACCEPT_TAC)
  >> ex_tac im_apart [`base`, `4 * LENGTH ws`] >> rpt conj_tac >> TRY (irule apart_sym) >> first_assum ACCEPT_TAC
QED

(* ---- The run ---- *)

Theorem run_add:
  !m n s w. run fo host (m + n) p s w = let (s', w') = run fo host m p s w in run fo host n p s' w'
Proof
  Induct >> simp [run_def, arithmeticTheory.ADD_CLAUSES] >> rpt gen_tac >> pairarg_tac >> simp []
QED

Theorem run_1r[local]:
  run fo host 1 p s w = step fo host p s w
Proof
  rewrite_tac [arithmeticTheory.ONE, run_def] >> Cases_on `step fo host p s w` >> simp [run_def]
QED

(* More steps than the fuel allows change nothing. *)
Theorem run_long:
  s.fuel < n ==> run fo host n p s w = run fo host (SUC s.fuel) p s w
Proof
  strip_tac >> `?d. n = SUC s.fuel + d` by (qexists_tac `n - SUC s.fuel` >> decide_tac) >> asm_rewrite_tac [run_add] >>
  Cases_on `run fo host (SUC s.fuel) p s w` >> simp [] >>
  `q.stat <> Running` by metis_tac [termination, pairTheory.FST] >> simp [run_stopped]
QED

Theorem run_fuel[local]:
  !j s w s' w'. run fo host j p s w = (s', w') /\ s'.stat = Running ==> s'.fuel + j <= s.fuel
Proof
  Induct >> rw [run_def] >> pairarg_tac >> fs [] >>
  `s.stat = Running` by (CCONTR_TAC >> fs [step_stopped] >> gvs [run_stopped]) >>
  `s''.stat = Running` by (CCONTR_TAC >> fs [run_stopped] >> gvs []) >>
  res_tac >>
  `0 < step_cost p s.pc` by (rw [step_cost_def] >> CASE_TAC >> simp [cost_def, opcode_cost_def]) >>
  `step_cost p s.pc <= s.fuel` by (CCONTR_TAC >> fs [step_def, arithmeticTheory.NOT_LESS_EQUAL] >> gvs []) >>
  `s''.fuel = s.fuel - step_cost p s.pc` by metis_tac [fuel_decreases, pairTheory.FST] >> decide_tac
QED

Theorem run_pc[local]:
  !n s w. (FST (run fo host n p s w)).pc = s.pc \/ (FST (run fo host n p s w)).pc < p.code_len
Proof
  Induct >> rw [run_def] >> pairarg_tac >> fs [] >>
  `s'.pc = s.pc \/ s'.pc < p.code_len` by metis_tac [step_pc_fuel, pairTheory.FST] >>
  first_x_assum (qspecl_then [`s'`, `w'`] mp_tac) >> strip_tac >> fs []
QED

(* From any pc's code to a hand-over, after some steps of the machine: every block on the way takes at least one, so it ends. *)
Theorem blocks_correct[local]:
  !f s ms (w : 'w).
    s.fuel = f /\ arrive cx p base (loc cov p) s ms /\ fits cov p /\ words_at ms.MEM base (arm32_words cov p) /\
    lay_ok k cx p base (arm32_words cov p) ==>
    ?j s' ms'. RTC arm32_next ms ms' /\ out cx p ms ms' /\ run fo host j p s w = (s', w) /\ hand cx p base s' ms'
Proof
  completeInduct_on `f` >> rpt strip_tac >> `s.stat = Running /\ s.pc < p.code_len` by fs [arrive_def] >>
  `?ms1. RTC arm32_next ms ms1 /\ arm32_rel cx p s ms1 /\ ms1.MEM = ms.MEM /\ ms1.REG RName_PC = at base (loc cov p s.pc)`
    by (qpat_assum `arrive _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [arrive_def])
        >- (qexists_tac `ms` >> asm_rewrite_tac [relationTheory.RTC_REFL])
        >> irule table_jump >> metis_tac []) >>
  `code_safe cx p base (arm32_words cov p) /\ aligned 3 cx.cx_m` by (conj_tac >- metis_tac [safe] >> fs [lay_ok_def]) >>
  inst_mp (INST_TYPE [alpha |-> ``:'w``] block_correct) [`ms` |-> `ms1`, `loc` |-> `loc cov p`, `ws` |-> `arm32_words cov p`] >>
  impl_tac
  >- (rewrite_tac [GSYM blen_def] >> rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC,
             asm_rewrite_tac [] >> NO_TAC,
             irule sub_block >> asm_rewrite_tac [] >> NO_TAC,
             metis_tac [loc_bounds] >> NO_TAC,
             rpt strip_tac >> `loc cov p i + blen cov p i < 4194304` by metis_tac [loc_bounds] >> decide_tac]) >>
  rewrite_tac [path_post_def] >> disch_then (qx_choosel_then [`j`, `s1`, `ms2`] strip_assume_tac)
  >- (`s1.stat = Running` by fs [arrive_def] >> imp_res_tac run_fuel >> `s1.fuel < f` by fs [] >>
      `out cx p ms ms2` by metis_tac [out_same, out_trans] >>
      `words_at ms2.MEM base (arm32_words cov p)` by metis_tac [words_out] >>
      first_x_assum (qspec_then `s1.fuel` mp_tac) >> asm_rewrite_tac [] >>
      disch_then (qspecl_then [`s1`, `ms2`, `w`] mp_tac) >> asm_rewrite_tac [] >>
      disch_then (qx_choosel_then [`j2`, `s2`, `ms3`] strip_assume_tac) >>
      qexistsl_tac [`j + j2`, `s2`, `ms3`] >> asm_simp_tac std_ss [run_add, LET_THM] >>
      chain_tac rtc_trans [out_trans])
  >> qexistsl_tac [`j`, `s1`, `ms2`] >> asm_rewrite_tac [] >> chain_tac rtc_trans [out_same, out_trans]
QED

Theorem stopped_correct[local]:
  at_status sc k stp cx p base ws Inv sav s ms /\ sc s.stat <> 0w /\ lay_ok k cx p base ws /\ parts ms.MEM base /\
  aligned 2 (EL 7 sav) ==>
  ?ms'. RTC arm32_next ms ms' /\ at_end sc k cx p Inv sav s ms'
Proof
  strip_tac >> drule_all status_correct >> asm_rewrite_tac [] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  qpat_x_assum `at_status _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_status_def]) >>
  inst_mp leave_correct [`ms` |-> `ms1`] >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_simp_tac (srw_ss()) []) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >> conj_tac >- chain_tac rtc_trans [] >>
  rewrite_tac [at_end_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_simp_tac (srw_ss()) [] >> fs [keep_def]
QED

Theorem loop_correct[local]:
  !f s ms (w : 'w).
    s.fuel = f /\ at_status sc k stp cx p base ws Inv sav s ms /\ ws = arm32_words cov p /\
    lay_ok k cx p base ws /\ inv_ok k cx p Inv /\ sc Running = 0w /\ (!st. st <> Running ==> sc st <> 0w) /\
    aligned 2 (EL 7 sav) /\ vm_call_ok ext sc fo host k stp cx p base ws Inv ==>
    ?ms'. RTC (sys ext) (ms, w) (ms', SND (run fo host (SUC s.fuel) p s w)) /\
          at_end sc k cx p Inv sav (FST (run fo host (SUC s.fuel) p s w)) ms'
Proof
  completeInduct_on `f` >> rpt strip_tac >> qpat_x_assum `s.fuel = f` (SUBST_ALL_TAC o SYM) >>
  `sub_at ws 0 (MAP enc shared)` by metis_tac [sub_shared] >>
  qpat_x_assum `ws = _` (assume_tac o SYM) >>
  `keep k stp cx base ws Inv sav ms.MEM /\ cb sc k cx p s ms.MEM` by fs [at_status_def] >>
  `words_at ms.MEM base ws` by fs [keep_def] >> `parts ms.MEM base` by metis_tac [words_parts] >>
  reverse (Cases_on `s.stat = Running`)
  >- (`sc s.stat <> 0w` by metis_tac [] >> drule_all stopped_correct >> strip_tac >> qexists_tac `ms'` >>
      asm_simp_tac std_ss [run_stopped] >> irule sys_lift >> asm_rewrite_tac []) >>
  drule_all status_correct >> asm_rewrite_tac [] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  inst_mp reload_correct [`ms` |-> `ms1`] >>
  impl_tac >- (qpat_x_assum `at_status _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_status_def]) >>
               rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_simp_tac (srw_ss()) []) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `s.pc < dimword (:64) /\ ms2.MEM = ms.MEM` by (conj_tac >- fs [cb_def] >> asm_rewrite_tac []) >>
  inst_mp dispatch_correct [`ms` |-> `ms2`] >> impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `ms3` (map_every assume_tac o CONJUNCTS)) >>
  `ms3.MEM = ms.MEM /\ RTC arm32_next ms ms3` by (conj_tac >- asm_rewrite_tac [] >> chain_tac rtc_trans []) >>
  `ctl k cx p ms.MEM`
    by (qpat_assum `cb _ _ _ _ _ ms.MEM` (strip_assume_tac o REWRITE_RULE [cb_def]) >>
        `sc s.stat = 0w` by asm_rewrite_tac [] >> rewrite_tac [ctl_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
        qpat_x_assum `sc s.stat = 0w` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `ctl k cx p ms3.MEM` by asm_rewrite_tac [] >>
  `keep k stp cx base ws Inv sav ms3.MEM /\ cb sc k cx p s ms3.MEM /\ parts ms3.MEM base` by asm_rewrite_tac [] >>
  `?j s1 ms4. RTC arm32_next ms ms4 /\ run fo host j p s w = (s1, w) /\ at_call sc k stp cx p base ws Inv sav s1 ms4`
    by (qpat_x_assum `_ \/ ms3.REG RName_PC = at base 12` strip_assume_tac
        >- (mp_tac (Q.SPECL [`s.fuel`, `s`, `ms3`, `w`] blocks_correct) >>
            impl_tac >- (rewrite_tac [arrive_def] >> asm_rewrite_tac []) >>
            disch_then (qx_choosel_then [`j`, `s1`, `ms4`] strip_assume_tac) >>
            `s1.pc < dimword (:32)`
              by (`s1.pc = s.pc \/ s1.pc < p.code_len` by metis_tac [run_pc, pairTheory.FST] >> fs [fits_def, loc_def]) >>
            `ctl k cx p ms4.MEM` by metis_tac [ctl_out] >>
            `keep k stp cx base ws Inv sav ms4.MEM` by metis_tac [keep_out] >>
            inst_mp hand_correct [`s` |-> `s1`, `ms` |-> `ms4`] >> impl_tac >- asm_rewrite_tac [] >>
            disch_then (qx_choose_then `ms5` strip_assume_tac) >> qexistsl_tac [`j`, `s1`, `ms5`] >>
            asm_rewrite_tac [] >> chain_tac rtc_trans [])
        >> inst_mp miss_correct [`ms` |-> `ms3`] >> impl_tac >- asm_rewrite_tac [] >>
        disch_then (qx_choose_then `ms4` strip_assume_tac) >> qexistsl_tac [`0`, `s`, `ms4`] >>
        rewrite_tac [run_def] >> asm_rewrite_tac [] >> chain_tac rtc_trans []) >>
  `s1.stat = Running` by fs [at_call_def] >> imp_res_tac run_fuel >>
  inst_mp call_correct [`s` |-> `s1`, `ms` |-> `ms4`] >> impl_tac >- asm_rewrite_tac [] >>
  `?s2 w2. step fo host p s1 w = (s2, w2)` by metis_tac [pairTheory.pair_CASES] >> asm_simp_tac std_ss [] >>
  disch_then (qx_choose_then `ms5` strip_assume_tac) >>
  `run fo host (SUC s.fuel) p s w = run fo host (SUC s.fuel) p s2 w2`
    by (`s.fuel < j + (1 + SUC s.fuel)` by decide_tac >>
        `run fo host (SUC s.fuel) p s w = run fo host (j + (1 + SUC s.fuel)) p s w` by metis_tac [run_long] >>
        pop_assum SUBST1_TAC >> once_rewrite_tac [run_add] >> asm_simp_tac std_ss [LET_THM] >>
        once_rewrite_tac [run_add] >> asm_simp_tac std_ss [run_1r, LET_THM]) >>
  `RTC (sys ext) (ms, w) (ms5, w2)`
    by (irule sys_trans >> qexists_tac `(ms4, w)` >> asm_rewrite_tac [] >> irule sys_lift >> asm_rewrite_tac []) >>
  reverse (Cases_on `s2.stat = Running`)
  >- (`run fo host (SUC s.fuel) p s2 w2 = (s2, w2)` by metis_tac [run_stopped] >>
      `sc s2.stat <> 0w` by metis_tac [] >>
      `parts ms5.MEM base` by (fs [at_status_def, keep_def] >> metis_tac [words_parts]) >>
      inst_mp stopped_correct [`s` |-> `s2`, `ms` |-> `ms5`] >> impl_tac >- asm_rewrite_tac [] >>
      disch_then (qx_choose_then `ms6` strip_assume_tac) >> qexists_tac `ms6` >> asm_simp_tac std_ss [] >>
      irule sys_trans >> qexists_tac `(ms5, w2)` >> asm_rewrite_tac [] >> irule sys_lift >> asm_rewrite_tac []) >>
  `s2.fuel + 1 <= s1.fuel` by metis_tac [run_fuel, run_1r] >>
  `s2.fuel < s.fuel /\ s2.fuel < SUC s.fuel` by decide_tac >>
  `run fo host (SUC s.fuel) p s2 w2 = run fo host (SUC s2.fuel) p s2 w2` by metis_tac [run_long] >>
  first_x_assum (qspec_then `s2.fuel` mp_tac) >> asm_rewrite_tac [] >>
  disch_then (qspecl_then [`s2`, `ms5`, `w2`] mp_tac) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `ms6` strip_assume_tac) >> qexists_tac `ms6` >> asm_rewrite_tac [] >>
  irule sys_trans >> qexists_tac `(ms5, w2)` >> asm_rewrite_tac []
QED

(* A call of the function, on a control block that holds any machine state, for any program and fuel, returns: the control block holds the
   state the machine stops in, the world is the one it leaves, and the caller has its registers and stack pointer back. A program whose
   last instruction runs off the end of its code is one of them: that instruction is handed over, and the machine traps BadPc on it. *)
Theorem arm32_run_correct:
  at_entry sc k stp cx p base (arm32_words cov p) Inv s ms /\
  lay_ok k cx p base (arm32_words cov p) /\ inv_ok k cx p Inv /\
  sc Running = 0w /\ (!st. st <> Running ==> sc st <> 0w) /\
  vm_call_ok ext sc fo host k stp cx p base (arm32_words cov p) Inv ==>
  ?ms'. RTC (sys ext) (ms, w : 'w) (ms', SND (run fo host (SUC s.fuel) p s w)) /\
        cb sc k cx p (FST (run fo host (SUC s.fuel) p s w)) ms'.MEM /\ Inv ms'.MEM /\ arm32_ok ms' /\
        ms'.REG RName_PC = ms.REG RName_LRusr /\ ms'.REG RName_SPusr = ms.REG RName_SPusr /\
        ms'.REG RName_9usr = ms.REG RName_9usr /\ !r. MEM r saved ==> ms'.REG r = ms.REG r
Proof
  strip_tac >>
  inst_mp enter_correct [`ws` |-> `arm32_words cov p`] >>
  impl_tac >- asm_rewrite_tac [sub_shared] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  qpat_x_assum `at_entry _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_entry_def]) >>
  `EL 7 (MAP ms.REG saved) = ms.REG RName_LRusr` by simp [saved_def] >>
  mp_tac (Q.SPECL [`s.fuel`, `s`, `ms1`, `w`]
            (Q.INST [`ws` |-> `arm32_words cov p`, `sav` |-> `MAP ms.REG saved`] loop_correct)) >>
  impl_tac >- asm_rewrite_tac [] >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qpat_x_assum `at_end _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_end_def]) >>
  qexists_tac `ms2` >> asm_rewrite_tac [] >> conj_tac
  >- (irule sys_trans >> qexists_tac `(ms1, w)` >> asm_rewrite_tac [] >> irule sys_lift >> asm_rewrite_tac []) >>
  rewrite_tac [MEM_EL, shared_lens] >> rpt strip_tac >> asm_rewrite_tac [] >>
  `LENGTH saved = 8` by simp [saved_def] >> fs [] >> res_tac >> asm_simp_tac std_ss [EL_MAP]
QED

(* ---- Off the end ---- *)

(* An instruction that would fall off the end of the code is never in a block, so its own block only hands it over. *)
Theorem last_falls_off:
  fetch p i = SOME ins /\ SND (tr_instr i ins) = XGoto t pc /\ p.code_len <= t ==>
  block lc cov p h i = li0_code (n2w i) ++ goto_code (h + 4) p_step
Proof
  strip_tac >> `~ok_ins p.code_len i ins` by (Cases_on `ins` >> fs [tr_instr_def, ok_ins_def]) >>
  `!k. path p k i = []` by (Cases >> rw [path_def]) >> simp [block_def]
QED

(* And the machine runs it once: its effects, its charge, then BadPc on itself. *)
Theorem falls_off_step:
  s.stat = Running /\ s.pc + 1 = p.code_len /\ tr_block p s.pc = (ops, XGoto (s.pc + 1) s.pc) /\
  nops_eval fo host p ops s w = (INL s1, w1) ==>
  step fo host p s w = (s1 with <| pc := s.pc; stat := Trapped BadPc |>, w1)
Proof
  rpt strip_tac >>
  `SND (tr_block p s.pc) = XGoto (s.pc + 1) s.pc` by (qpat_x_assum `tr_block _ _ = _` (fn th => rewrite_tac [th]) >> simp []) >>
  drule tr_block_goto_fetch >> strip_tac >>
  `step fo host p s w = nstep fo host p (translate p) s w` by (irule (GSYM nstep_step_fetch) >> simp []) >>
  pop_assum SUBST1_TAC >>
  simp [nstep_def, translate_def, nexit_eval_def, jump_def, stop_def]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("arm32_run_correct", arm32_run_correct), ("last_falls_off", last_falls_off), ("falls_off_step", falls_off_step)];
