(* The NTL backend for 32-bit ARM (docs/design/translator-armv6k.md): where the VM's registers live, the code of each integer
   operation, and one lemma per operation, that its code, run from a state holding the VM state, ends holding the state the
   operation leaves (nop_eval in ntlScript.sml).

   The 16 VM registers are 64 bits each and ARM mode has 13 general registers of 32, so the VM's registers stay in the instance's
   register block, at r4: register j is the eight bytes at r4 + 8j, little-endian. An operation loads its operands with ldrd into
   r0:r1 and r2:r3, computes into r0:r1, and stores r0:r1 with strd. *)
Theory arm32Ops
Ancestors
  machine ntl arm32Step
Libs
  wordsLib blastLib

(* ---- Where the VM's registers live ---- *)

(* Byte k of VM register j is at base + 8j + k. *)
Definition regs_at_def:
  regs_at (m : word32 -> word8) (base : word32) (r : num -> word64) <=>
    !j k. j < 16 /\ k < 8 ==> m (base + n2w (8 * j + k)) = byte_of (r j) k
End

Definition in_block_def:
  in_block (base : word32) x <=> ?n. n < 128 /\ x = base + n2w n
End

Definition arm32_next_def:
  arm32_next ms ms' <=> NextStateARM ms = SOME ms'
End

Definition code_at_def:
  code_at m a [] = T /\
  code_at m a (ci :: cs) = (word_at m a (enc ci) /\ code_at m (a + 4w) cs)
End

(* What an operation's code leaves alone: every register but the pc and the scratch registers r0 to r3 and r12, and the memory
   outside the register block. *)
Definition arm32_keeps_def:
  arm32_keeps base ms ms' <=>
    arm32_ok ms' /\
    (!n. n <> RName_PC /\ n <> RName_0usr /\ n <> RName_1usr /\ n <> RName_2usr /\ n <> RName_3usr /\ n <> RName_12usr ==>
         ms'.REG n = ms.REG n) /\
    (!x. ~in_block base x ==> ms'.MEM x = ms.MEM x)
End

(* ---- The code ---- *)

Definition ldrd0_def:
  ldrd0 (j : num) = (14w : word4, Load (LoadDual (T, T, F, 0w, 1w, 4w, immediate_form2 (w2w (n2w (8 * j) : word8)))))
End

Definition ldrd2_def:
  ldrd2 (j : num) = (14w : word4, Load (LoadDual (T, T, F, 2w, 3w, 4w, immediate_form2 (w2w (n2w (8 * j) : word8)))))
End

Definition strd0_def:
  strd0 (j : num) = (14w : word4, Store (StoreDual (T, T, F, 0w, 1w, 4w, immediate_form2 (w2w (n2w (8 * j) : word8)))))
End

(* Data processing with registers: opcode, set flags, d, n, m. *)
Overload dp = ``\opc s d n m. (14w : word4, Data (Register (opc, s, d, n, m, SRType_LSL, 0)))``

(* The shift count masked to 6 bits in r2, and its distance from 32 both ways in r3 and r12; orr d, d, m, <shift> s. *)
Overload and63 = ``(14w : word4, Data (ArithLogicImmediate (0w, F, 2w, 2w, 63w)))``
Overload sub32 = ``(14w : word4, Data (ArithLogicImmediate (2w, F, 3w, 2w, 32w)))``
Overload rsb32 = ``(14w : word4, Data (ArithLogicImmediate (3w, F, 12w, 2w, 32w)))``
Overload orrs = ``\d m t r. (14w : word4, Data (RegisterShiftedRegister (12w, F, d, d, m, t, r)))``

(* NAlu f a b c: the operands loaded, the computation, the result stored. Mulhu and the checked operations are handed over for
   now, so they have no code here. Mul is mul r3, r0, r3; mla r3, r1, r2, r3; umull r0, r1, r0, r2; add r1, r1, r3:
   the low 64 bits of the product, from the three partial products that reach them. A shift by n works on the halves: ARM
   shifts by the low byte of a register, and a count of 32 or more, or a negative one, which wraps to 224 or more, gives 0, so
   each half is the or of the pieces that reach it (asr by such a count gives the sign, so Sra picks the low half with movpl). *)
Definition alu_mid_def:
  alu_mid f =
    case f of
    | Add => SOME [dp 4w T 0w 0w 2w; dp 5w F 1w 1w 3w]
    | Sub => SOME [dp 2w T 0w 0w 2w; dp 6w F 1w 1w 3w]
    | Mul => SOME [(14w, Multiply (Multiply32 (F, 3w, 0w, 3w))); (14w, Multiply (MultiplyAccumulate (F, 3w, 1w, 2w, 3w)));
                   (14w, Multiply (MultiplyLong (F, F, F, 1w, 0w, 0w, 2w))); dp 4w F 1w 1w 3w]
    | Shl => SOME [and63; sub32; rsb32; (14w, Data (ShiftRegister (F, F, 1w, 1w, SRType_LSL, 2w)));
                   orrs 1w 0w SRType_LSL 3w; orrs 1w 0w SRType_LSR 12w; (14w, Data (ShiftRegister (F, F, 0w, 0w, SRType_LSL, 2w)))]
    | Shr => SOME [and63; sub32; rsb32; (14w, Data (ShiftRegister (F, F, 0w, 0w, SRType_LSR, 2w)));
                   orrs 0w 1w SRType_LSL 12w; orrs 0w 1w SRType_LSR 3w; (14w, Data (ShiftRegister (F, F, 1w, 1w, SRType_LSR, 2w)))]
    | Sra => SOME [and63; rsb32; (14w, Data (ArithLogicImmediate (2w, T, 3w, 2w, 32w)));
                   (14w, Data (ShiftRegister (F, F, 0w, 0w, SRType_LSR, 2w))); orrs 0w 1w SRType_LSL 12w;
                   (5w, Data (ShiftRegister (F, F, 0w, 1w, SRType_ASR, 3w))); (14w, Data (ShiftRegister (F, F, 1w, 1w, SRType_ASR, 2w)))]
    | And => SOME [dp 0w F 0w 0w 2w; dp 0w F 1w 1w 3w]
    | Or => SOME [dp 12w F 0w 0w 2w; dp 12w F 1w 1w 3w]
    | Xor => SOME [dp 1w F 0w 0w 2w; dp 1w F 1w 1w 3w]
    | Ltu => SOME [(14w, Data (TestCompareRegister (2w, 0w, 2w, SRType_LSL, 0))); dp 6w T 12w 1w 3w;
                   (14w, Data (Move (F, F, 0w, 0w))); (3w, Data (Move (F, F, 0w, 1w))); (14w, Data (Move (F, F, 1w, 0w)))]
    | Slt => SOME [(14w, Data (TestCompareRegister (2w, 0w, 2w, SRType_LSL, 0))); dp 6w T 12w 1w 3w;
                   (14w, Data (Move (F, F, 0w, 0w))); (11w, Data (Move (F, F, 0w, 1w))); (14w, Data (Move (F, F, 1w, 0w)))]
    | Eq => SOME [(14w, Data (TestCompareRegister (2w, 0w, 2w, SRType_LSL, 0)));
                  (0w, Data (TestCompareRegister (2w, 1w, 3w, SRType_LSL, 0)));
                  (14w, Data (Move (F, F, 0w, 0w))); (0w, Data (Move (F, F, 0w, 1w))); (14w, Data (Move (F, F, 1w, 0w)))]
    | _ => NONE
End

Definition alu_code_def:
  alu_code f a b c = OPTION_MAP (\mid. [ldrd0 b; ldrd2 c] ++ mid ++ [strd0 a]) (alu_mid f)
End

(* ---- Addresses in the register block ---- *)

Theorem w2w_off[local]:
  j < 16 ==> (w2w (n2w (8 * j) : word8) : word32) = n2w (8 * j)
Proof
  strip_tac >> `8 * j < 256` by decide_tac >> simp [wordsTheory.w2w_def, wordsTheory.w2n_n2w]
QED

Theorem addr_off[local]:
  j < 16 ==> (!(base : word32) i. w2w (n2w (8 * j) : word8) + base + n2w i = base + n2w (8 * j + i)) /\
             (!(base : word32). w2w (n2w (8 * j) : word8) + base = base + n2w (8 * j))
Proof
  strip_tac >> `(w2w (n2w (8 * j) : word8) : word32) = n2w (8 * j)` by (`8 * j < 256` by decide_tac >> simp [wordsTheory.w2w_def, wordsTheory.w2n_n2w]) >>
  asm_rewrite_tac [GSYM wordsTheory.word_add_n2w] >>
  simp_tac bool_ss [AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]
QED

Theorem aligned_off:
  aligned 2 (base : word32) /\ j < 16 ==> aligned 2 (w2w (n2w (8 * j) : word8) + base)
Proof
  rpt strip_tac >> `(w2w (n2w (8 * j) : word8) : word32) = n2w (8 * j)` by (`8 * j < 256` by decide_tac >> simp [wordsTheory.w2w_def, wordsTheory.w2n_n2w]) >>
  asm_rewrite_tac [] >>
  `(n2w (8 * j) : word32) = 8w * n2w j` by simp [wordsTheory.word_mul_n2w] >> pop_assum SUBST1_TAC >>
  fs [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC
QED

Theorem aligned4:
  aligned 2 (x : word32) ==> aligned 2 (x + 4w)
Proof
  rw [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC
QED

Theorem aligned_add:
  aligned 2 (x : word32) ==> (aligned 2 (x + y) <=> aligned 2 y)
Proof
  rw [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC
QED

Theorem aligned_lits:
  aligned 2 (4w : word32) /\ aligned 2 (8w : word32) /\ aligned 2 (12w : word32) /\ aligned 2 (16w : word32) /\
  aligned 2 (20w : word32) /\ aligned 2 (24w : word32) /\ aligned 2 (28w : word32) /\ aligned 2 (32w : word32) /\
  aligned 2 (36w : word32) /\ aligned 2 (40w : word32) /\ aligned 2 (44w : word32) /\ aligned 2 (48w : word32)
Proof
  EVAL_TAC
QED

(* Two bytes of the register block are at the same address only when they are the same byte. *)
Theorem off_eq[local]:
  a < 16 /\ j < 16 /\ k < 8 ==>
  (!i. i < 8 ==> ((base : word32) + n2w (8 * a + i) = base + n2w (8 * j + k) <=> a = j /\ i = k)) /\
  ((base : word32) + n2w (8 * a) = base + n2w (8 * j + k) <=> a = j /\ k = 0)
Proof
  strip_tac >> `8 * a < 4294967296 /\ 8 * j + k < 4294967296` by decide_tac >>
  rpt conj_tac >> rpt strip_tac >>
  rewrite_tac [wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11, wordsTheory.dimword_32] >>
  TRY (`8 * a + i < 4294967296` by decide_tac) >> asm_simp_tac std_ss [arithmeticTheory.LESS_MOD] >> TRY intLib.COOPER_TAC
QED

Theorem off_eq0[local]:
  a < 16 /\ j < 16 ==>
  (!i. i < 8 ==> ((base : word32) + n2w (8 * a + i) = base + n2w (8 * j) <=> a = j /\ i = 0)) /\
  ((base : word32) + n2w (8 * a) = base + n2w (8 * j) <=> a = j)
Proof
  strip_tac >> `8 * a < 4294967296 /\ 8 * j < 4294967296` by decide_tac >> rpt conj_tac >> rpt strip_tac >>
  rewrite_tac [wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11, wordsTheory.dimword_32] >>
  TRY (`8 * a + i < 4294967296` by decide_tac) >> asm_simp_tac std_ss [arithmeticTheory.LESS_MOD] >> TRY intLib.COOPER_TAC
QED

Theorem in_block_off[local]:
  a < 16 ==> (!i. i < 8 ==> in_block base (base + n2w (8 * a + i))) /\ in_block base (base + n2w (8 * a))
Proof
  rw [in_block_def] >- (qexists_tac `8 * a + i` >> simp []) >> qexists_tac `8 * a` >> simp []
QED

Theorem in_block_off2[local]:
  a < 16 ==> (!i. i < 8 ==> in_block base (n2w (8 * a + i) + base)) /\ in_block base (n2w (8 * a) + base)
Proof
  rw [in_block_def]
  >- (qexists_tac `8 * a + i` >> simp [wordsTheory.WORD_ADD_COMM])
  >> qexists_tac `8 * a` >> simp [wordsTheory.WORD_ADD_COMM]
QED

(* ---- Loading and storing a VM register ---- *)

Theorem regs_at_bytes[local]:
  !m base r j. regs_at m base r /\ j < 16 ==>
    m (base + n2w (8 * j)) = byte_of (r j) 0 /\ m (base + n2w (8 * j + 1)) = byte_of (r j) 1 /\
    m (base + n2w (8 * j + 2)) = byte_of (r j) 2 /\ m (base + n2w (8 * j + 3)) = byte_of (r j) 3 /\
    m (base + n2w (8 * j + 4)) = byte_of (r j) 4 /\ m (base + n2w (8 * j + 5)) = byte_of (r j) 5 /\
    m (base + n2w (8 * j + 6)) = byte_of (r j) 6 /\ m (base + n2w (8 * j + 7)) = byte_of (r j) 7
Proof
  rpt gen_tac >> rewrite_tac [regs_at_def] >> strip_tac >> rpt conj_tac >>
  map_every (fn k => TRY (first_assum (qspecl_then [`j`, k] (mp_tac o REWRITE_RULE [arithmeticTheory.ADD_0])) >>
                          impl_tac >- simp [] >> disch_then ACCEPT_TAC))
    [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`]
QED

Theorem regs_at_gen[local]:
  regs_at m base r ==>
  (!j k. j < 16 /\ k < 8 ==> m (base + n2w (8 * j + k)) = byte_of (r j) k) /\
  (!j. j < 16 ==> m (base + n2w (8 * j)) = byte_of (r j) 0)
Proof
  rewrite_tac [regs_at_def] >> strip_tac >> conj_tac >> rpt strip_tac >-
  (first_assum irule >> asm_rewrite_tac []) >>
  first_assum (qspecl_then [`j`, `0`] (mp_tac o REWRITE_RULE [arithmeticTheory.ADD_0])) >>
  impl_tac >- simp [] >> disch_then ACCEPT_TAC
QED

Theorem ldrd0_pair:
  !ms. arm32_ok ms /\ b < 16 /\ regs_at ms.MEM (ms.REG RName_4usr) r /\ aligned 2 (ms.REG RName_4usr) /\
       word_at ms.MEM (ms.REG RName_PC) (enc (ldrd0 b)) ==>
       NextStateARM ms = SOME (ms with <| CurrentCondition := 14w; Encoding := Encoding_ARM;
         REG := ms.REG⦇RName_PC ↦ ms.REG RName_PC + 4w; RName_1usr ↦ (63 >< 32) (r b); RName_0usr ↦ (31 >< 0) (r b)⦈;
         undefined := F |>)
Proof
  rpt strip_tac >> drule_all aligned_off >> strip_tac >>
  mp_tac (Q.SPEC `ms` (Q.INST [`imm` |-> `n2w (8 * b)`] step_ldrd0)) >>
  impl_tac >- fs [ldrd0_def] >>
  drule addr_off >> strip_tac >> asm_rewrite_tac [] >>
  drule_all regs_at_bytes >> strip_tac >> asm_rewrite_tac [] >> strip_tac >> rw [armTheory.arm_state_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >>
  rw [machineTheory.byte_of_def] >> TRY BBLAST_TAC
QED

Theorem ldrd2_pair:
  !ms. arm32_ok ms /\ b < 16 /\ regs_at ms.MEM (ms.REG RName_4usr) r /\ aligned 2 (ms.REG RName_4usr) /\
       word_at ms.MEM (ms.REG RName_PC) (enc (ldrd2 b)) ==>
       NextStateARM ms = SOME (ms with <| CurrentCondition := 14w; Encoding := Encoding_ARM;
         REG := ms.REG⦇RName_PC ↦ ms.REG RName_PC + 4w; RName_3usr ↦ (63 >< 32) (r b); RName_2usr ↦ (31 >< 0) (r b)⦈;
         undefined := F |>)
Proof
  rpt strip_tac >> drule_all aligned_off >> strip_tac >>
  mp_tac (Q.SPEC `ms` (Q.INST [`imm` |-> `n2w (8 * b)`] step_ldrd2)) >>
  impl_tac >- fs [ldrd2_def] >>
  drule addr_off >> strip_tac >> asm_rewrite_tac [] >>
  drule_all regs_at_bytes >> strip_tac >> asm_rewrite_tac [] >> strip_tac >> rw [armTheory.arm_state_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >>
  rw [machineTheory.byte_of_def] >> TRY BBLAST_TAC
QED

Theorem strd0_pair:
  !ms. arm32_ok ms /\ a < 16 /\ regs_at ms.MEM (ms.REG RName_4usr) r /\ aligned 2 (ms.REG RName_4usr) /\
       word_at ms.MEM (ms.REG RName_PC) (enc (strd0 a)) ==>
       ?m'. NextStateARM ms = SOME (ms with <| CurrentCondition := 14w; Encoding := Encoding_ARM; MEM := m';
              REG := ms.REG⦇RName_PC ↦ ms.REG RName_PC + 4w⦈; undefined := F |>) /\
            regs_at m' (ms.REG RName_4usr) ((a =+ (ms.REG RName_1usr @@ ms.REG RName_0usr)) r) /\
            (!x. ~in_block (ms.REG RName_4usr) x ==> m' x = ms.MEM x)
Proof
  rpt strip_tac >> drule_all aligned_off >> strip_tac >>
  mp_tac (Q.SPEC `ms` (Q.INST [`imm` |-> `n2w (8 * a)`] step_strd0)) >>
  impl_tac >- fs [strd0_def] >>
  drule addr_off >> strip_tac >> asm_rewrite_tac [] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `arm_state_MEM_fupd (K mm)` >> qexists_tac `mm` >> rpt conj_tac >|
  [asm_simp_tac (srw_ss()) [armTheory.arm_state_component_equality],
   qunabbrev_tac `mm` >> drule regs_at_gen >> strip_tac >> rewrite_tac [regs_at_def] >> rpt strip_tac >>
   Cases_on `a = j` >| [
     `k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7` by decide_tac >>
     rpt BasicProvers.VAR_EQ_TAC >>
     asm_simp_tac std_ss [arithmeticTheory.ADD_0, off_eq, off_eq0, combinTheory.APPLY_UPDATE_THM] >>
     simp [machineTheory.byte_of_def] >> TRY BBLAST_TAC,
     asm_simp_tac std_ss [off_eq, combinTheory.APPLY_UPDATE_THM]],
   qunabbrev_tac `mm` >> rpt strip_tac >> simp_tac std_ss [combinTheory.APPLY_UPDATE_THM] >>
   rpt (IF_CASES_TAC >- gvs [in_block_off, in_block_off2]) >> simp []]
QED

(* ---- Running code ---- *)

val _ = augment_srw_ss [rewrites [combinTheory.APPLY_UPDATE_THM]];

(* One step of the code: lem gives, for the state X the goal has reached, the step to the next state. *)
fun step lem (asl, g) =
  let val count_conv = QUANT_CONV (LAND_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.num_CONV))))
      fun go (asl, g) =
        let val X = rand (find_term (fn t => is_comb t andalso is_const (rator t) andalso
                                             fst (dest_const (rator t)) = "NextStateARM") g) in
          (mp_tac (lem X) >> impl_tac
           >- (rpt conj_tac >> ((fs [arm32_ok_def, aligned4, aligned_add, aligned_lits] >> NO_TAC) ORELSE
                                (fs [arm32_ok_def, aligned4, aligned_add, aligned_lits, COND_RAND] >> NO_TAC))) >>
           strip_tac >> asm_simp_tac (srw_ss()) []) (asl, g)
        end
  in (TRY (CONV_TAC count_conv) >>
      rewrite_tac [arithmeticTheory.NRC, arm32_next_def] >> simp_tac bool_ss [PULL_EXISTS] >> go) (asl, g) end;

fun at th = fn X => SPEC X th;

(* ---- 64-bit arithmetic on pairs of words ---- *)

Theorem awc_fst:
  !a b c. FST (add_with_carry (a, b, c)) = a + b + (if c then 1w else 0w)
Proof
  rw [wordsTheory.add_with_carry_def] >> simp [GSYM wordsTheory.word_add_n2w]
QED

Theorem awc_ovf:
  !a b c. SND (SND (add_with_carry (a, b, c))) <=>
          (word_msb a <=> word_msb b) /\ (word_msb a <=/=> word_msb (a + b + (if c then 1w else 0w)))
Proof
  rw [wordsTheory.add_with_carry_def] >> simp [GSYM wordsTheory.word_add_n2w]
QED

Theorem awc_carry:
  !a b : word32 c. FST (SND (add_with_carry (a, b, c))) <=> 4294967296 <= w2n a + w2n b + (if c then 1 else 0)
Proof
  rw [wordsTheory.add_with_carry_def, wordsTheory.w2n_n2w, arithmeticTheory.X_MOD_Y_EQ_X, arithmeticTheory.NOT_LESS]
QED

Theorem mod_lt[local]:
  !A B N. A < N /\ B < N ==> ((A + B) MOD N < A <=> N <= A + B)
Proof
  rpt strip_tac >> Cases_on `A + B < N` >- simp [arithmeticTheory.LESS_MOD] >>
  `0 < N /\ N <= A + B /\ A + B - N < N` by decide_tac >>
  `(A + B) MOD N = A + B - N` by (qspecl_then [`A + B`, `N`] mp_tac arithmeticTheory.SUB_MOD >> simp [arithmeticTheory.LESS_MOD]) >>
  simp []
QED

Theorem carry_add:
  !a b : word32. FST (SND (add_with_carry (a, b, F))) <=> a + b <+ a
Proof
  Cases >> Cases >> fs [awc_carry, wordsTheory.WORD_LO, wordsTheory.word_add_n2w, wordsTheory.w2n_n2w, mod_lt]
QED

Theorem carry_sub:
  !a b : word32 c. FST (SND (add_with_carry (a, ~b, c))) <=> if c then b <=+ a else b <+ a
Proof
  Cases >> Cases >> Cases >>
  fs [awc_carry, wordsTheory.word_1comp_n2w, wordsTheory.WORD_LS, wordsTheory.WORD_LO, wordsTheory.w2n_n2w] >> decide_tac
QED

(* The flags sbcs leaves, read as a signed comparison of the high words, and 64-bit comparisons in halves. Bit-blasting the
   64-bit forms directly is too slow, so the code's results are reduced to these. *)
Theorem sbc_lt:
  !a b : word32 c. (word_bit 31 (a + ~b + (if c then 1w else 0w)) <=>
     ((word_msb a <=> word_msb (~b)) /\ (word_msb a <=/=> word_msb (a + ~b + (if c then 1w else 0w))))) <=>
     ~(a < b \/ (a = b /\ ~c))
Proof
  simp_tac (srw_ss()) [wordsTheory.word_bit_def] >> rpt gen_tac >> Cases_on `c` >> simp_tac std_ss [] >> BBLAST_TAC
QED

Theorem lt_pair:
  !x y : word64. x < y <=> ((63 >< 32) x : word32) < (63 >< 32) y \/
                           (((63 >< 32) x : word32) = (63 >< 32) y /\ ((31 >< 0) x : word32) <+ (31 >< 0) y)
Proof
  BBLAST_TAC
QED

Theorem eq_pair:
  !x y : word64. (x = y) <=> ((63 >< 32) x : word32) = (63 >< 32) y /\ ((31 >< 0) x : word32) = (31 >< 0) y
Proof
  BBLAST_TAC
QED

(* The low 64 bits of a product from 32-bit halves: lo x * lo y in full, plus the two cross products shifted up by 32. *)
Theorem shift32[local]:
  !(z : word32) (w : word64). ((31 >< 0) w = z) ==> 4294967296w * (w2w z : word64) = 4294967296w * w
Proof
  rpt strip_tac >> BasicProvers.VAR_EQ_TAC >> BBLAST_TAC
QED

Theorem join[local]:
  !p : word64. 4294967296w * w2w ((63 >< 32) p : word32) + w2w ((31 >< 0) p : word32) = p
Proof
  BBLAST_TAC
QED

Theorem split[local]:
  !(u : word32) (v : word32). ((u @@ v) : word64) = 4294967296w * w2w u + w2w v
Proof
  rpt gen_tac >>
  `((63 >< 32) ((u @@ v) : word64) : word32) = u /\ ((31 >< 0) ((u @@ v) : word64) : word32) = v` by BBLAST_TAC >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM join))) >> asm_rewrite_tac []
QED

Theorem lo_w2w[local]:
  !a : word32. (31 >< 0) (w2w a : word64) = a
Proof
  BBLAST_TAC
QED

Theorem ring[local]:
  !(ha : word32) (la : word32) (hb : word32) (lb : word32).
    ((4294967296w : word64) * w2w ha + w2w la) * (4294967296w * w2w hb + w2w lb) =
    (w2w la * w2w lb : word64) + 4294967296w * ((w2w ha : word64) * w2w lb + w2w la * w2w hb)
Proof
  rpt gen_tac >> simp_tac (srw_ss()) [wordsTheory.WORD_LEFT_ADD_DISTRIB, wordsTheory.WORD_RIGHT_ADD_DISTRIB] >>
  `(4294967296w : word64) * 4294967296w = 0w` by EVAL_TAC >>
  metis_tac [wordsTheory.WORD_MULT_ASSOC, wordsTheory.WORD_MULT_COMM, wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC,
             wordsTheory.WORD_MULT_CLAUSES, wordsTheory.WORD_ADD_0]
QED

Theorem lo_mid[local]:
  !(H : word32) (a : word32) (b : word32) (c : word32) (d : word32).
    (31 >< 0) ((w2w H : word64) + (w2w a * w2w b + w2w c * w2w d)) = (H + (a * b + c * d) : word32)
Proof
  rpt gen_tac >> simp_tac (srw_ss()) [wordsTheory.WORD_EXTRACT_OVER_ADD, wordsTheory.WORD_EXTRACT_OVER_MUL, lo_w2w]
QED

Theorem mid[local]:
  !(H : word32) (a : word32) (b : word32) (c : word32) (d : word32).
    4294967296w * (w2w (H + (a * b + c * d)) : word64) = 4294967296w * (w2w H + (w2w a * w2w b + w2w c * w2w d))
Proof
  rpt gen_tac >> irule shift32 >> rewrite_tac [lo_mid]
QED

Theorem mul_halves[local]:
  !(xh : word32) (xl : word32) (yh : word32) (yl : word32).
    (((((63 >< 32) ((w2w xl : word64) * w2w yl) : word32) + (xh * yl + xl * yh)) @@
      ((31 >< 0) ((w2w xl : word64) * w2w yl) : word32)) : word64) = ((xh @@ xl) : word64) * (yh @@ yl)
Proof
  rpt gen_tac >> rewrite_tac [split, mid, ring] >>
  CONV_TAC (RAND_CONV (LAND_CONV (REWR_CONV (GSYM join)))) >>
  rewrite_tac [wordsTheory.WORD_LEFT_ADD_DISTRIB] >>
  simp_tac bool_ss [AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]
QED

Theorem mul_pair:
  !(x : word64) (y : word64).
    (((((63 >< 32) ((w2w ((31 >< 0) x : word32) : word64) * w2w ((31 >< 0) y : word32)) : word32) +
       (((63 >< 32) x : word32) * (31 >< 0) y + (31 >< 0) x * (63 >< 32) y)) @@
      ((31 >< 0) ((w2w ((31 >< 0) x : word32) : word64) * w2w ((31 >< 0) y : word32)) : word32)) : word64) = x * y
Proof
  rpt gen_tac >> rewrite_tac [mul_halves] >>
  `((((63 >< 32) x : word32) @@ ((31 >< 0) x : word32)) : word64) = x /\
   ((((63 >< 32) y : word32) @@ ((31 >< 0) y : word32)) : word64) = y` by BBLAST_TAC >>
  asm_rewrite_tac []
QED

(* Shifts by a count in a register, as shifts by a word, which BBLAST reads. *)
Theorem lsl_bv[local]:
  !(w : word32) (b : word8). w << w2n b = w <<~ (w2w b : word32)
Proof
  simp [wordsTheory.word_lsl_bv_def, wordsTheory.w2n_w2w]
QED

Theorem lsr_bv[local]:
  !(w : word32) (b : word8). w >>> w2n b = w >>>~ (w2w b : word32)
Proof
  simp [wordsTheory.word_lsr_bv_def, wordsTheory.w2n_w2w]
QED

Theorem asr_bv[local]:
  !(w : word32) (b : word8). w >> w2n b = w >>~ (w2w b : word32)
Proof
  simp [wordsTheory.word_asr_bv_def, wordsTheory.w2n_w2w]
QED

Theorem mod64[local]:
  !y : word64. w2n y MOD 64 = w2n (y && 63w)
Proof
  Cases >> `(63w : word64) = n2w (2 ** 6 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  rewrite_tac [wordsTheory.WORD_AND_EXP_SUB1, wordsTheory.w2n_n2w, wordsTheory.dimword_64] >> rewrite_tac [EVAL ``2n ** 6``] >>
  `n MOD 64 < 18446744073709551616` by
    (irule arithmeticTheory.LESS_TRANS >> qexists_tac `64` >> simp_tac std_ss [arithmeticTheory.MOD_LESS] >> EVAL_TAC) >>
  pop_assum (fn th => rewrite_tac [MATCH_MP arithmeticTheory.LESS_MOD th]) >>
  `(18446744073709551616 : num) = 64 * 288230376151711744` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  irule arithmeticTheory.MOD_MULT_MOD >> EVAL_TAC
QED

Theorem sh64[local]:
  (!(x : word64) (y : word64). x << (w2n y MOD 64) = x <<~ (y && 63w)) /\
  (!(x : word64) (y : word64). x >>> (w2n y MOD 64) = x >>>~ (y && 63w)) /\
  (!(x : word64) (y : word64). x >> (w2n y MOD 64) = x >>~ (y && 63w))
Proof
  rewrite_tac [mod64, wordsTheory.word_lsl_bv_def, wordsTheory.word_lsr_bv_def, wordsTheory.word_asr_bv_def]
QED

val arith_rws = [alu_eval_def, awc_fst, awc_ovf, carry_add, carry_sub, wordsTheory.ADD_WITH_CARRY_SUB, wordsTheory.word_bit_def];
val arith_tac = rpt (pop_assum kall_tac) >> simp arith_rws >> rpt IF_CASES_TAC >> rpt (pop_assum mp_tac) >> BBLAST_TAC;

val slt_tac =
  rpt (pop_assum kall_tac) >>
  simp_tac std_ss [alu_eval_def, awc_fst, awc_ovf, carry_sub, sbc_lt, lt_pair, wordsTheory.WORD_NOT_LOWER_EQUAL] >>
  rpt IF_CASES_TAC >> rpt (pop_assum mp_tac) >> BBLAST_TAC;

val eq_tac =
  rpt (pop_assum kall_tac) >> simp_tac (srw_ss()) [alu_eval_def, COND_RAND] >>
  CONV_TAC (DEPTH_CONV (fn t => if is_eq t andalso type_of (lhs t) = ``:word64`` andalso not (wordsSyntax.is_word_concat (lhs t))
                                then ISPECL [lhs t, rhs t] eq_pair else NO_CONV t)) >>
  rpt IF_CASES_TAC >> rpt (pop_assum mp_tac) >> BBLAST_TAC;

val mul_tac =
  rpt (pop_assum kall_tac) >> simp_tac std_ss [alu_eval_def] >>
  (CONV_TAC (RAND_CONV (REWR_CONV (GSYM mul_pair))) >>
    simp_tac bool_ss [AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM,
                      AC wordsTheory.WORD_MULT_ASSOC wordsTheory.WORD_MULT_COMM]);

val shift_tac =
  rpt (pop_assum kall_tac) >> simp_tac std_ss [alu_eval_def, sh64, lsl_bv, lsr_bv, asr_bv] >>
  rpt IF_CASES_TAC >> rpt (pop_assum mp_tac) >> BBLAST_TAC;

(* ---- Each operation ---- *)

(* The goal for operation f, with its code k instructions long. *)
fun op_goal f = ``!ms s a b c.
  a < 16 /\ b < 16 /\ c < 16 /\ arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr) /\
  code_at ms.MEM (ms.REG RName_PC) (THE (alu_code ^f a b c)) ==>
  ?ms'. NRC arm32_next (LENGTH (THE (alu_code ^f a b c))) ms ms' /\
        ms'.REG RName_PC = ms.REG RName_PC + n2w (4 * LENGTH (THE (alu_code ^f a b c))) /\
        arm32_keeps (ms.REG RName_4usr) ms ms' /\
        regs_at ms'.MEM (ms.REG RName_4usr) (set_reg s.regs a (alu_eval ^f (s.regs b) (s.regs c)))``;

Theorem regs_at_imp[local]:
  x = y ==> regs_at m base ((a =+ x) r) ==> regs_at m base ((a =+ y) r)
Proof
  rpt strip_tac >> BasicProvers.VAR_EQ_TAC >> first_assum ACCEPT_TAC
QED

Theorem regs_at_cong[local]:
  regs_at m base ((a =+ x) r) /\ x = y ==> regs_at m base ((a =+ y) r)
Proof
  rpt strip_tac >> BasicProvers.VAR_EQ_TAC >> first_assum ACCEPT_TAC
QED

val ld = [at (Q.INST [`r` |-> `s.regs`] ldrd0_pair), at (Q.INST [`r` |-> `s.regs`, `b` |-> `c`] ldrd2_pair)];
val st = at (Q.INST [`r` |-> `s.regs`] strd0_pair);

fun head_is c (asl, g) =
  (let val h = fst (strip_comb g) in
     if is_const h andalso fst (dest_const h) = c then ALL_TAC else NO_TAC end) (asl, g);
fun op_tac_v vtac mids =
  rpt gen_tac >> strip_tac >> fs [alu_code_def, alu_mid_def, code_at_def] >>
  map_every step (ld @ map at mids @ [st]) >>
  simp [arithmeticTheory.NRC] >> rpt conj_tac >>
  TRY (head_is "regs_at" >> qpat_x_assum `regs_at m' _ _` mp_tac >> simp [machineTheory.set_reg_def] >>
       match_mp_tac regs_at_imp >> vtac >> NO_TAC) >>
  TRY (head_is "arm32_keeps" >>
       ((rw [arm32_keeps_def] >> fs [arm32_ok_def, aligned4, aligned_add, aligned_lits, combinTheory.APPLY_UPDATE_THM] >> NO_TAC) ORELSE
        (rw [arm32_keeps_def] >> fs [arm32_ok_def, aligned4, aligned_add, aligned_lits, COND_RAND, combinTheory.APPLY_UPDATE_THM] >> NO_TAC))) >>
  TRY (head_is "=" >> simp [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> NO_TAC) >>
  NO_TAC;
val op_tac = op_tac_v arith_tac;

Theorem add_correct = prove (op_goal ``Add``, op_tac [step_adds, step_adc]);
Theorem sub_correct = prove (op_goal ``Sub``, op_tac [step_subs, step_sbc]);
Theorem mul_correct = prove (op_goal ``Mul``, op_tac_v mul_tac [step_mul3, step_mla3, step_umull, step_add1]);
Theorem shl_correct = prove (op_goal ``Shl``, op_tac_v shift_tac
  [step_and2_63, step_sub3_32, step_rsb12_32, step_lsl1_2, step_orr1_0lsl3, step_orr1_0lsr12, step_lsl0_2]);
Theorem shr_correct = prove (op_goal ``Shr``, op_tac_v shift_tac
  [step_and2_63, step_sub3_32, step_rsb12_32, step_lsr0_2, step_orr0_1lsl12, step_orr0_1lsr3, step_lsr1_2]);
Theorem sra_correct = prove (op_goal ``Sra``, op_tac_v shift_tac
  [step_and2_63, step_rsb12_32, step_subs3_32, step_lsr0_2, step_orr0_1lsl12, step_movpl, step_asr1_2]);
Theorem and_correct = prove (op_goal ``And``, op_tac [step_and0, step_and1]);
Theorem or_correct = prove (op_goal ``Or``, op_tac [step_orr0, step_orr1]);
Theorem xor_correct = prove (op_goal ``Xor``, op_tac [step_eor0, step_eor1]);
Theorem ltu_correct = prove (op_goal ``Ltu``, op_tac [step_cmp02, step_sbcs12, step_mov0_0, step_movcc, step_mov1_0]);
Theorem slt_correct = prove (op_goal ``Slt``, op_tac_v slt_tac [step_cmp02, step_sbcs12, step_mov0_0, step_movlt, step_mov1_0]);
Theorem eq_correct = prove (op_goal ``Eq``, op_tac_v eq_tac [step_cmp02, step_cmpeq13, step_mov0_0, step_moveq, step_mov1_0]);

(* ---- Moves, extensions and constants ---- *)

Definition mov_code_def:
  mov_code a b = [ldrd0 b; strd0 a]
End

(* The extension of r0 into r0:r1. *)
Definition ext_mid_def:
  ext_mid Sext8 = [(14w, Media (ExtendByte (F, 0w, 15w, 0w, 0))); (14w, Data (ShiftImmediate (F, F, 1w, 0w, SRType_ASR, 31)))] /\
  ext_mid Sext16 = [(14w, Media (ExtendHalfword (F, 0w, 15w, 0w, 0))); (14w, Data (ShiftImmediate (F, F, 1w, 0w, SRType_ASR, 31)))] /\
  ext_mid Sext32 = [(14w, Data (ShiftImmediate (F, F, 1w, 0w, SRType_ASR, 31)))] /\
  ext_mid Zext32 = [(14w : word4, Data (Move (F, F, 1w, 0w)))]
End

Definition ext_code_def:
  ext_code f a b = [ldrd0 b] ++ ext_mid f ++ [strd0 a]
End

(* The constant's four bytes into r0, each by a rotated 8-bit immediate, and its sign into r1. *)
Definition li_code_def:
  li_code a (imm : word32) =
    [(14w, Data (Move (F, F, 0w, w2w ((7 >< 0) imm : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, 0w, 0w, 0xC00w || w2w ((15 >< 8) imm : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, 0w, 0w, 0x800w || w2w ((23 >< 16) imm : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, 0w, 0w, 0x400w || w2w ((31 >< 24) imm : word8))));
     (14w, Data (ShiftImmediate (F, F, 1w, 0w, SRType_ASR, 31))); strd0 a]
End

fun data_goal code v = ``!ms s a b.
  a < 16 /\ b < 16 /\ arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr) /\
  code_at ms.MEM (ms.REG RName_PC) ^code ==>
  ?ms'. NRC arm32_next (LENGTH ^code) ms ms' /\
        ms'.REG RName_PC = ms.REG RName_PC + n2w (4 * LENGTH ^code) /\
        arm32_keeps (ms.REG RName_4usr) ms ms' /\
        regs_at ms'.MEM (ms.REG RName_4usr) (set_reg s.regs a ^v)``;

val data_vtac = rpt (pop_assum kall_tac) >> simp_tac std_ss [ext_eval_def] >> BBLAST_TAC;

fun data_tac defs steps =
  rpt gen_tac >> strip_tac >> fs (code_at_def :: defs) >>
  map_every step steps >>
  simp [arithmeticTheory.NRC] >> rpt conj_tac >>
  TRY (head_is "regs_at" >> qpat_x_assum `regs_at m' _ _` mp_tac >> simp [machineTheory.set_reg_def] >>
       match_mp_tac regs_at_imp >> data_vtac >> NO_TAC) >>
  TRY (head_is "arm32_keeps" >>
       rw [arm32_keeps_def] >> fs [arm32_ok_def, aligned4, aligned_add, aligned_lits, combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
  TRY (head_is "=" >> simp [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> NO_TAC) >>
  NO_TAC;

val ld0 = at (Q.INST [`r` |-> `s.regs`] ldrd0_pair);

(* NMov a b. *)
Theorem mov_correct = prove (data_goal ``mov_code a b`` ``s.regs b``, data_tac [mov_code_def] [ld0, st]);

(* NExt f a b. *)
fun ext_goal f = data_goal ``ext_code ^f a b`` ``ext_eval ^f (s.regs b)``;
Theorem sext8_correct = prove (ext_goal ``Sext8``, data_tac [ext_code_def, ext_mid_def] [ld0, at step_sxtb0, at step_asr1_0_31, st]);
Theorem sext16_correct = prove (ext_goal ``Sext16``, data_tac [ext_code_def, ext_mid_def] [ld0, at step_sxth0, at step_asr1_0_31, st]);
Theorem sext32_correct = prove (ext_goal ``Sext32``, data_tac [ext_code_def, ext_mid_def] [ld0, at step_asr1_0_31, st]);
Theorem zext32_correct = prove (ext_goal ``Zext32``, data_tac [ext_code_def, ext_mid_def] [ld0, at step_mov1_0, st]);

Theorem ext_code_correct:
  !f ms s a b.
    a < 16 /\ b < 16 /\ arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr) /\
    code_at ms.MEM (ms.REG RName_PC) (ext_code f a b) ==>
    ?ms'. NRC arm32_next (LENGTH (ext_code f a b)) ms ms' /\
          ms'.REG RName_PC = ms.REG RName_PC + n2w (4 * LENGTH (ext_code f a b)) /\
          arm32_keeps (ms.REG RName_4usr) ms ms' /\
          regs_at ms'.MEM (ms.REG RName_4usr) (set_reg s.regs a (ext_eval f (s.regs b)))
Proof
  Cases >> rpt strip_tac >>
  FIRST (map (fn th => drule_all th >> disch_then ACCEPT_TAC) [sext8_correct, sext16_correct, sext32_correct, zext32_correct])
QED

(* NLi a imm: the sign-extended immediate. *)
Theorem li_correct = prove (data_goal ``li_code a imm`` ``sw2sw (imm : word32) : word64``,
  data_tac [li_code_def]
    [at (Q.INST [`b` |-> `(7 >< 0) (imm : word32)`] step_mov0_b), at (Q.INST [`b` |-> `(15 >< 8) (imm : word32)`] step_orr0_b8),
     at (Q.INST [`b` |-> `(23 >< 16) (imm : word32)`] step_orr0_b16), at (Q.INST [`b` |-> `(31 >< 24) (imm : word32)`] step_orr0_b24),
     at step_asr1_0_31, st]);

(* Every operation with code here: run from a state holding the VM state, its code ends holding the state the operation leaves.
   The others are handed over. *)
Theorem alu_code_correct:
  !f a b c ms s.
    IS_SOME (alu_code f a b c) /\ a < 16 /\ b < 16 /\ c < 16 /\ arm32_ok ms /\
    regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr) /\
    code_at ms.MEM (ms.REG RName_PC) (THE (alu_code f a b c)) ==>
    ?ms'. NRC arm32_next (LENGTH (THE (alu_code f a b c))) ms ms' /\
          ms'.REG RName_PC = ms.REG RName_PC + n2w (4 * LENGTH (THE (alu_code f a b c))) /\
          arm32_keeps (ms.REG RName_4usr) ms ms' /\
          regs_at ms'.MEM (ms.REG RName_4usr) (set_reg s.regs a (alu_eval f (s.regs b) (s.regs c)))
Proof
  rpt strip_tac >> Cases_on `f` >> TRY (fs [alu_code_def, alu_mid_def] >> NO_TAC) >>
  FIRST (map (fn th => drule_all th >> disch_then ACCEPT_TAC)
    [add_correct, sub_correct, mul_correct, shl_correct, shr_correct, sra_correct, and_correct, or_correct, xor_correct, ltu_correct, slt_correct, eq_correct])
QED

(* ---- Sel ---- *)

Definition ldrdeq0_def:
  ldrdeq0 (j : num) = (0w : word4, Load (LoadDual (T, T, F, 0w, 1w, 4w, immediate_form2 (w2w (n2w (8 * j) : word8)))))
End

(* ldrdeq r0, [r4, #8j]: VM register j into r0:r1 when Z is set, else nothing. *)
Theorem ldrdeq0_pair:
  !ms. arm32_ok ms /\ b < 16 /\ regs_at ms.MEM (ms.REG RName_4usr) r /\ aligned 2 (ms.REG RName_4usr) /\
       word_at ms.MEM (ms.REG RName_PC) (enc (ldrdeq0 b)) ==>
       NextStateARM ms = SOME (ms with <| CurrentCondition := 0w; Encoding := Encoding_ARM;
         REG := ms.REG⦇RName_PC ↦ ms.REG RName_PC + 4w;
                        RName_1usr ↦ (if ms.CPSR.Z then (63 >< 32) (r b) else ms.REG RName_1usr);
                        RName_0usr ↦ (if ms.CPSR.Z then (31 >< 0) (r b) else ms.REG RName_0usr)⦈;
         undefined := F |>)
Proof
  rpt strip_tac >> drule_all aligned_off >> strip_tac >> Cases_on `ms.CPSR.Z`
  >- (mp_tac (Q.SPEC `ms` (Q.INST [`imm` |-> `n2w (8 * b)`] step_ldrdeq0_t)) >>
      impl_tac >- fs [ldrdeq0_def] >>
      drule addr_off >> strip_tac >> asm_rewrite_tac [] >>
      drule_all regs_at_bytes >> strip_tac >> asm_rewrite_tac [] >> strip_tac >>
      rw [armTheory.arm_state_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >>
      rw [machineTheory.byte_of_def] >> TRY BBLAST_TAC)
  >> mp_tac (Q.SPEC `ms` (Q.INST [`imm` |-> `n2w (8 * b)`] step_ldrdeq0_f)) >>
  impl_tac >- fs [ldrdeq0_def] >> strip_tac >> asm_rewrite_tac [] >>
  rw [armTheory.arm_state_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw []
QED

(* NSel a b c d: orrs sets Z when VM register b is 0; c is loaded, then d over it when Z is set, and the pair stored to a. No
   branch, and every load comes before the one store, so a may be any of b, c and d. *)
Definition sel_code_def:
  sel_code a b c d = [ldrd0 b; dp 12w T 0w 0w 1w; ldrd0 c; ldrdeq0 d; strd0 a]
End

Theorem sel_correct:
  !ms s a b c d.
    a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\
    aligned 2 (ms.REG RName_4usr) /\ code_at ms.MEM (ms.REG RName_PC) (sel_code a b c d) ==>
    ?ms'. NRC arm32_next (LENGTH (sel_code a b c d)) ms ms' /\
          ms'.REG RName_PC = ms.REG RName_PC + n2w (4 * LENGTH (sel_code a b c d)) /\
          arm32_keeps (ms.REG RName_4usr) ms ms' /\
          regs_at ms'.MEM (ms.REG RName_4usr) (set_reg s.regs a (if s.regs b <> 0w then s.regs c else s.regs d))
Proof
  rpt gen_tac >> strip_tac >> fs [code_at_def, sel_code_def] >>
  map_every step [ld0, at step_orrs0_1, at (Q.INST [`r` |-> `s.regs`, `b` |-> `c`] ldrd0_pair),
                  at (Q.INST [`r` |-> `s.regs`, `b` |-> `d`] ldrdeq0_pair), st] >>
  simp [arithmeticTheory.NRC] >> rpt conj_tac >>
  TRY (head_is "regs_at" >> qpat_x_assum `regs_at m' _ _` mp_tac >> simp [machineTheory.set_reg_def] >>
       match_mp_tac regs_at_imp >> rpt (pop_assum kall_tac) >> rpt IF_CASES_TAC >> rpt (pop_assum mp_tac) >> BBLAST_TAC >> NO_TAC) >>
  TRY (head_is "arm32_keeps" >>
       rw [arm32_keeps_def] >> fs [arm32_ok_def, aligned4, aligned_add, aligned_lits, combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
  TRY (head_is "=" >> simp [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> NO_TAC) >>
  NO_TAC
QED
