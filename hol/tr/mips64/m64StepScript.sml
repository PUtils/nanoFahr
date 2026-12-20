(* Backend MIPS64, NTL to 64-bit MIPS (docs/design/translator-mips64.md): what each MIPS instruction the backend uses does, as HOL4's L3
   MIPS model (examples/l3-machine-code/mips) has it, big-endian.

   Each lemma is one instruction, given by its abstract syntax and placed by the model's own Encode at the pc: NextStateMIPS takes it
   to the state the lemma names. mips_stepLib does the work, from the instruction's bits with the fields left as variables. It takes
   register 0 apart, so every register field here is non-zero: the backend never names $0 as an operand. *)
Theory m64Step
Ancestors
  mips_step
Libs
  wordsLib blastLib mips_stepLib

(* ---- Where an instruction sits, and the state it can run in ---- *)

(* The four bytes of w at a, most significant first, as the model fetches them. *)
Definition word_at_def:
  word_at (m : word64 -> word8) a (w : word32) <=>
    m a = (31 >< 24) w /\ m (a + 1w) = (23 >< 16) w /\ m (a + 2w) = (15 >< 8) w /\ m (a + 3w) = (7 >< 0) w
End

(* What every step lemma asks of the state: big-endian, not reversed, no exception, no branch pending, the pc on an instruction. *)
Definition m64_ok_def:
  m64_ok (s : mips_state) <=>
    s.CP0.Config.BE /\ ~s.CP0.Status.RE /\ ~s.exceptionSignalled /\ s.exception = NoException /\
    s.BranchDelay = NONE /\ s.BranchTo = NONE /\ aligned 2 s.PC
End

(* The state after an instruction that moves on, and after one that also writes register d. *)
Definition tick_def:
  tick (s : mips_state) = s with <| PC := s.PC + 4w; CP0 := s.CP0 with Count := s.CP0.Count + 1w |>
End

Definition set_r_def:
  set_r s (d : word5) v = tick s with gpr := (d =+ v) s.gpr
End

(* After dmultu, ddivu or ddiv: hi and lo written. *)
Definition set_hl_def:
  set_hl s h l = tick s with <| hi := SOME h; lo := SOME l |>
End

(* After lbu: register d written, and the link bit cleared, as every load and store clears it. *)
Definition set_ld_def:
  set_ld s (d : word5) v = tick s with <| gpr := (d =+ v) s.gpr; LLbit := NONE |>
End

(* After sb, and after sd: memory written. *)
Definition set_mem_def:
  set_mem s m = tick s with <| MEM := m; LLbit := NONE |>
End

(* The eight bytes at a, most significant first, as ld reads them; and memory with v written there, as sd writes it. *)
Definition rd64_def:
  rd64 (m : word64 -> word8) a : word64 =
    m a @@ ((m (a + 1w) @@ ((m (a + 2w) @@ ((m (a + 3w) @@ ((m (a + 4w) @@ ((m (a + 5w) @@
      ((m (a + 6w) @@ m (a + 7w)) : 16 word)) : 24 word)) : 32 word)) : 40 word)) : 48 word)) : 56 word)
End

Definition wr64_def:
  wr64 (m : word64 -> word8) a (v : word64) =
    (a + 7w =+ (7 >< 0) v) ((a + 6w =+ (15 >< 8) v) ((a + 5w =+ (23 >< 16) v) ((a + 4w =+ (31 >< 24) v)
    ((a + 3w =+ (39 >< 32) v) ((a + 2w =+ (47 >< 40) v) ((a + 1w =+ (55 >< 48) v) ((a =+ (63 >< 56) v) m)))))))
End

(* The four bytes at a, as lwu reads them. *)
Definition rd32_def:
  rd32 (m : word64 -> word8) a : word32 = m a @@ ((m (a + 1w) @@ ((m (a + 2w) @@ m (a + 3w)) : 16 word)) : 24 word)
End

Definition enc_def:
  enc i = Encode i
End

(* ---- The machinery ---- *)

Theorem v2w5[local]:
  !w : word5. v2w [w ' 4; w ' 3; w ' 2; w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem v2w16[local]:
  !w : word16. v2w [w ' 15; w ' 14; w ' 13; w ' 12; w ' 11; w ' 10; w ' 9; w ' 8; w ' 7; w ' 6; w ' 5; w ' 4; w ' 3; w ' 2;
                    w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

val enc_rw = [enc_def, mipsTheory.Encode_def, mipsTheory.form1_def, mipsTheory.form2_def, mipsTheory.form3_def,
              mipsTheory.form4_def, mipsTheory.form5_def, mipsTheory.form6_def];
fun encc t = SIMP_CONV (srw_ss()) enc_rw t;

val bool1 = rhs o concl o BBLAST_CONV o fcpSyntax.mk_fcp_index;
fun bits w = List.tabulate (32, fn i => bool1 (w, numLib.term_of_int (31 - i)));

(* Each byte hypothesis s.MEM x = v2w l, as s.MEM x = (k >< j) e for the encoding e. *)
fun byte_hyps e th =
  let
    fun one (h, th) =
      case total dest_eq h of
        SOME (l, r) =>
          if bitstringSyntax.is_v2w r andalso can (match_term ``(s : mips_state).MEM x``) l then
            let
              val k = if aconv l ``(s : mips_state).MEM s.PC`` then 0
                      else numSyntax.int_of_term (fst (wordsSyntax.dest_n2w (rand (rand l))))
              val ex = wordsSyntax.mk_word_extract (numLib.term_of_int (31 - 8 * k), numLib.term_of_int (24 - 8 * k), e, ``:8``)
              val eqn = BBLAST_PROVE (mk_eq (r, ex))
            in PROVE_HYP (EQ_MP (SYM (AP_TERM (rator h) eqn)) (ASSUME (mk_eq (l, ex)))) th end
          else th
      | NONE => th
  in foldl one th (hyp th) end;

(* The theorem mips_stepLib gives for instruction ast (the dictionary's name for it), with no branch pending, its fields ast's. *)
fun raw_step name ast =
  let
    val e = rhs (concl (encc ``enc ^ast``))
    val v = Redblackmap.find (mips_dict, name)
    val th = hd (mips_eval true v)
    val th1 = INST (fst (match_term v (listSyntax.mk_list (bits e, bool)))) th
  in utilsLib.ALL_HYP_CONV_RULE (REWRITE_CONV [v2w5, v2w16]) (REWRITE_RULE [v2w5, v2w16] (byte_hyps e th1)) end;

(* Proves goal, m64_ok s /\ word_at s.MEM s.PC (enc ast) /\ fields non-zero ==> NextStateMIPS s = SOME ..., from raw_step. *)
fun step_tac name ast =
  let val th = DISCH_ALL (raw_step name ast) in
    rpt strip_tac >> qpat_x_assum `word_at _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) (word_at_def :: enc_rw)) >>
    fs [m64_ok_def] >> mp_tac th >> asm_simp_tac (srw_ss()) [] >> disch_then (fn th => rewrite_tac [th]) >>
    simp [set_r_def, set_hl_def, set_ld_def, set_mem_def, tick_def, mipsTheory.mips_state_component_equality]
  end;

(* ---- Straight-line instructions ---- *)

Theorem daddu_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithR (DADDU (rs, rt, rd)))) /\ rs <> 0w /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rs + s.gpr rt))
Proof
  step_tac "DADDU" ``ArithR (DADDU (rs, rt, rd))``
QED

Theorem dsubu_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithR (DSUBU (rs, rt, rd)))) /\ rs <> 0w /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rs - s.gpr rt))
Proof
  step_tac "DSUBU" ``ArithR (DSUBU (rs, rt, rd))``
QED

Theorem and_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithR (AND (rs, rt, rd)))) /\ rs <> 0w /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rs && s.gpr rt))
Proof
  step_tac "AND" ``ArithR (AND (rs, rt, rd))``
QED

Theorem or_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithR (OR (rs, rt, rd)))) /\ rs <> 0w /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rs || s.gpr rt))
Proof
  step_tac "OR" ``ArithR (OR (rs, rt, rd))``
QED

Theorem xor_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithR (XOR (rs, rt, rd)))) /\ rs <> 0w /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rs ?? s.gpr rt))
Proof
  step_tac "XOR" ``ArithR (XOR (rs, rt, rd))``
QED

Theorem nor_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithR (NOR (rs, rt, rd)))) /\ rs <> 0w /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (~(s.gpr rs || s.gpr rt)))
Proof
  step_tac "NOR" ``ArithR (NOR (rs, rt, rd))``
QED

Theorem slt_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithR (SLT (rs, rt, rd)))) /\ rs <> 0w /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (v2w [s.gpr rs < s.gpr rt]))
Proof
  step_tac "SLT" ``ArithR (SLT (rs, rt, rd))``
QED

Theorem sltu_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithR (SLTU (rs, rt, rd)))) /\ rs <> 0w /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (v2w [s.gpr rs <+ s.gpr rt]))
Proof
  step_tac "SLTU" ``ArithR (SLTU (rs, rt, rd))``
QED

Theorem movn_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithR (MOVN (rs, rt, rd)))) /\ rs <> 0w /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (if s.gpr rt <> 0w then s.gpr rs else s.gpr rd))
Proof
  step_tac "MOVN" ``ArithR (MOVN (rs, rt, rd))``
QED

Theorem dsllv_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Shift (DSLLV (rs, rt, rd)))) /\ rs <> 0w /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rt << w2n ((5 >< 0) (s.gpr rs) : 6 word)))
Proof
  step_tac "DSLLV" ``Shift (DSLLV (rs, rt, rd))``
QED

Theorem dsrlv_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Shift (DSRLV (rs, rt, rd)))) /\ rs <> 0w /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rt >>> w2n ((5 >< 0) (s.gpr rs) : 6 word)))
Proof
  step_tac "DSRLV" ``Shift (DSRLV (rs, rt, rd))``
QED

Theorem dsrav_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Shift (DSRAV (rs, rt, rd)))) /\ rs <> 0w /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rt >> w2n ((5 >< 0) (s.gpr rs) : 6 word)))
Proof
  step_tac "DSRAV" ``Shift (DSRAV (rs, rt, rd))``
QED

Theorem sll_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Shift (SLL (rt, rd, sa)))) /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (sw2sw (((31 >< 0) (s.gpr rt) : word32) << w2n sa)))
Proof
  step_tac "SLL" ``Shift (SLL (rt, rd, sa))``
QED

Theorem dsll_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Shift (DSLL (rt, rd, sa)))) /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rt << w2n sa))
Proof
  step_tac "DSLL" ``Shift (DSLL (rt, rd, sa))``
QED

Theorem dsrl_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Shift (DSRL (rt, rd, sa)))) /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rt >>> w2n sa))
Proof
  step_tac "DSRL" ``Shift (DSRL (rt, rd, sa))``
QED

Theorem dsra_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Shift (DSRA (rt, rd, sa)))) /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rt >> w2n sa))
Proof
  step_tac "DSRA" ``Shift (DSRA (rt, rd, sa))``
QED

Theorem dsll32_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Shift (DSLL32 (rt, rd, sa)))) /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rt << (w2n sa + 32)))
Proof
  step_tac "DSLL32" ``Shift (DSLL32 (rt, rd, sa))``
QED

Theorem dsrl32_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Shift (DSRL32 (rt, rd, sa)))) /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rt >>> (w2n sa + 32)))
Proof
  step_tac "DSRL32" ``Shift (DSRL32 (rt, rd, sa))``
QED

Theorem dsra32_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Shift (DSRA32 (rt, rd, sa)))) /\ rt <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (set_r s rd (s.gpr rt >> (w2n sa + 32)))
Proof
  step_tac "DSRA32" ``Shift (DSRA32 (rt, rd, sa))``
QED

Theorem daddiu_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithI (DADDIU (rs, rt, imm)))) /\ rs <> 0w /\ rt <> 0w ==>
  NextStateMIPS s = SOME (set_r s rt (s.gpr rs + sw2sw imm))
Proof
  step_tac "DADDIU" ``ArithI (DADDIU (rs, rt, imm))``
QED

Theorem ori_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithI (ORI (rs, rt, imm)))) /\ rs <> 0w /\ rt <> 0w ==>
  NextStateMIPS s = SOME (set_r s rt (s.gpr rs || w2w imm))
Proof
  step_tac "ORI" ``ArithI (ORI (rs, rt, imm))``
QED

Theorem andi_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithI (ANDI (rs, rt, imm)))) /\ rs <> 0w /\ rt <> 0w ==>
  NextStateMIPS s = SOME (set_r s rt (s.gpr rs && w2w imm))
Proof
  step_tac "ANDI" ``ArithI (ANDI (rs, rt, imm))``
QED

Theorem xori_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithI (XORI (rs, rt, imm)))) /\ rs <> 0w /\ rt <> 0w ==>
  NextStateMIPS s = SOME (set_r s rt (s.gpr rs ?? w2w imm))
Proof
  step_tac "XORI" ``ArithI (XORI (rs, rt, imm))``
QED

Theorem sltiu_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithI (SLTIU (rs, rt, imm)))) /\ rs <> 0w /\ rt <> 0w ==>
  NextStateMIPS s = SOME (set_r s rt (v2w [s.gpr rs <+ sw2sw imm]))
Proof
  step_tac "SLTIU" ``ArithI (SLTIU (rs, rt, imm))``
QED

Theorem lui_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (ArithI (LUI (rt, imm)))) /\ rt <> 0w ==>
  NextStateMIPS s = SOME (set_r s rt (sw2sw ((imm @@ (0w : word16)) : word32)))
Proof
  step_tac "LUI" ``ArithI (LUI (rt, imm))``
QED

Theorem dmultu_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (MultDiv (DMULTU (rs, rt)))) /\ rs <> 0w /\ rt <> 0w ==>
  NextStateMIPS s = SOME (set_hl s ((127 >< 64) ((w2w (s.gpr rs) : 128 word) * w2w (s.gpr rt))) ((63 >< 0) ((w2w (s.gpr rs) : 128 word) * w2w (s.gpr rt))))
Proof
  step_tac "DMULTU" ``MultDiv (DMULTU (rs, rt))``
QED

Theorem ddivu_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (MultDiv (DDIVU (rs, rt)))) /\ rs <> 0w /\ rt <> 0w /\ s.gpr rt <> 0w ==>
  NextStateMIPS s = SOME (set_hl s (word_mod (s.gpr rs) (s.gpr rt)) (s.gpr rs // s.gpr rt))
Proof
  step_tac "DDIVU" ``MultDiv (DDIVU (rs, rt))``
QED

Theorem ddiv_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (MultDiv (DDIV (rs, rt)))) /\ rs <> 0w /\ rt <> 0w /\ s.gpr rt <> 0w ==>
  NextStateMIPS s = SOME (set_hl s (word_rem (s.gpr rs) (s.gpr rt)) (word_quot (s.gpr rs) (s.gpr rt)))
Proof
  step_tac "DDIV" ``MultDiv (DDIV (rs, rt))``
QED

Theorem mfhi_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (MultDiv (MFHI rd))) /\ rd <> 0w /\ s.hi = SOME vHI ==>
  NextStateMIPS s = SOME (set_r s rd vHI)
Proof
  step_tac "MFHI" ``MultDiv (MFHI rd)``
QED

Theorem mflo_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (MultDiv (MFLO rd))) /\ rd <> 0w /\ s.lo = SOME vLO ==>
  NextStateMIPS s = SOME (set_r s rd vLO)
Proof
  step_tac "MFLO" ``MultDiv (MFLO rd)``
QED

Theorem lbu_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Load (LBU (rs, rt, imm)))) /\ rs <> 0w /\ rt <> 0w ==>
  NextStateMIPS s = SOME (set_ld s rt (w2w (s.MEM (sw2sw imm + s.gpr rs))))
Proof
  step_tac "LBU" ``Load (LBU (rs, rt, imm))``
QED

Theorem sb_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Store (SB (rs, rt, imm)))) /\ rs <> 0w /\ rt <> 0w ==>
  NextStateMIPS s = SOME (set_mem s ((sw2sw imm + s.gpr rs =+ (7 >< 0) (s.gpr rt)) s.MEM))
Proof
  step_tac "SB" ``Store (SB (rs, rt, imm))``
QED

Theorem ld_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Load (LD (rs, rt, imm)))) /\ rs <> 0w /\ rt <> 0w /\
  aligned 3 (sw2sw imm + s.gpr rs) ==>
  NextStateMIPS s = SOME (set_ld s rt (rd64 s.MEM (sw2sw imm + s.gpr rs)))
Proof
  step_tac "LD" ``Load (LD (rs, rt, imm))`` >> simp [rd64_def]
QED

Theorem lwu_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Load (LWU (rs, rt, imm)))) /\ rs <> 0w /\ rt <> 0w /\
  aligned 2 (sw2sw imm + s.gpr rs) ==>
  NextStateMIPS s = SOME (set_ld s rt (w2w (rd32 s.MEM (sw2sw imm + s.gpr rs))))
Proof
  step_tac "LWU" ``Load (LWU (rs, rt, imm))`` >> simp [rd32_def]
QED

Theorem sd_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Store (SD (rs, rt, imm)))) /\ rs <> 0w /\ rt <> 0w /\
  aligned 3 (sw2sw imm + s.gpr rs) ==>
  NextStateMIPS s = SOME (set_mem s (wr64 s.MEM (sw2sw imm + s.gpr rs) (s.gpr rt)))
Proof
  step_tac "SD" ``Store (SD (rs, rt, imm))`` >> simp [wr64_def]
QED

(* ---- Branches: the branch, then the nop in its delay slot ---- *)

Definition nexts_def:
  nexts 0 s = SOME s /\
  nexts (SUC n) s = case NextStateMIPS s of NONE => NONE | SOME s' => nexts n s'
End

Theorem nexts_2:
  nexts 2 s = case NextStateMIPS s of NONE => NONE | SOME s1 => NextStateMIPS s1
Proof
  rewrite_tac [DECIDE ``2 = SUC (SUC 0)``, nexts_def] >> Cases_on `NextStateMIPS s` >> simp [] >>
  Cases_on `NextStateMIPS x` >> simp [nexts_def]
QED

Definition nop_def:
  nop = Shift (SLL (0w, 0w, 0w))
End

Theorem enc_nop:
  enc nop = 0w
Proof
  simp ([nop_def] @ enc_rw)
QED

(* Two instructions' time: the pc where the branch went, or past the delay slot. *)
Definition tock_def:
  tock (s : mips_state) pc = s with <| PC := pc; CP0 := s.CP0 with Count := s.CP0.Count + 2w |>
End

(* The nop in a delay slot: the pc the branch left pending. *)
Theorem delay_nop[local]:
  s.CP0.Config.BE /\ ~s.CP0.Status.RE /\ ~s.exceptionSignalled /\ s.exception = NoException /\ s.BranchDelay = SOME d /\
  s.BranchTo = NONE /\ aligned 2 s.PC /\ word_at s.MEM s.PC 0w ==>
  NextStateMIPS s = SOME (s with <| BranchDelay := NONE; CP0 := s.CP0 with Count := s.CP0.Count + 1w;
                                    PC := (if IS_SOME d then THE d else s.PC + 4w); exceptionSignalled := F |>)
Proof
  strip_tac >> mp_tac (DISCH_ALL (List.nth (mips_eval true (bitstringSyntax.bitstring_of_hexstring "00000000"), 1))) >>
  fs [word_at_def] >> EVAL_TAC
QED

Theorem aligned_4[local]:
  aligned 2 (a : word64) ==> aligned 2 (a + 4w)
Proof
  simp [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

(* Proves goal, a branch's first step, as step_tac does. *)
fun br_tac name ast = step_tac name ast;

Theorem bne_raw[local]:
  m64_ok s /\ word_at s.MEM s.PC (enc (Branch (BNE (rs, rt, imm)))) /\ rs <> 0w /\ rt <> 0w ==>
  NextStateMIPS s = SOME (s with <| BranchDelay := (if s.gpr rs <> s.gpr rt then SOME (SOME (s.PC + 4w + sw2sw imm << 2))
                                                    else SOME NONE);
                                    CP0 := s.CP0 with Count := s.CP0.Count + 1w; PC := s.PC + 4w |>)
Proof
  br_tac "BNE" ``Branch (BNE (rs, rt, imm))``
QED

Theorem beq_raw[local]:
  m64_ok s /\ word_at s.MEM s.PC (enc (Branch (BEQ (rs, rt, imm)))) /\ rs <> 0w /\ rt <> 0w ==>
  NextStateMIPS s = SOME (s with <| BranchDelay := (if s.gpr rs = s.gpr rt then SOME (SOME (s.PC + 4w + sw2sw imm << 2))
                                                    else SOME NONE);
                                    CP0 := s.CP0 with Count := s.CP0.Count + 1w; PC := s.PC + 4w |>)
Proof
  br_tac "BEQ" ``Branch (BEQ (rs, rt, imm))``
QED

Theorem jr_raw[local]:
  m64_ok s /\ word_at s.MEM s.PC (enc (Branch (JR rs))) /\ rs <> 0w ==>
  NextStateMIPS s = SOME (s with <| BranchDelay := SOME (SOME (s.gpr rs));
                                    CP0 := s.CP0 with Count := s.CP0.Count + 1w; PC := s.PC + 4w |>)
Proof
  br_tac "JR" ``Branch (JR rs)``
QED

Theorem jalr_raw[local]:
  m64_ok s /\ word_at s.MEM s.PC (enc (Branch (JALR (rs, rd)))) /\ rs <> 0w /\ rd <> 0w ==>
  NextStateMIPS s = SOME (s with <| BranchDelay := SOME (SOME (s.gpr rs)); gpr := (rd =+ s.PC + 8w) s.gpr;
                                    CP0 := s.CP0 with Count := s.CP0.Count + 1w; PC := s.PC + 4w |>)
Proof
  br_tac "JALR" ``Branch (JALR (rs, rd))``
QED

fun two_tac raw =
  rpt strip_tac >> imp_res_tac raw >> asm_rewrite_tac [nexts_2] >> simp_tac (srw_ss()) [] >>
  `aligned 2 (s.PC + 4w)` by fs [m64_ok_def, aligned_4] >>
  qmatch_goalsub_abbrev_tac `NextStateMIPS s1` >>
  `NextStateMIPS s1 = SOME (s1 with <| BranchDelay := NONE; CP0 := s1.CP0 with Count := s1.CP0.Count + 1w;
                                       PC := (if IS_SOME (THE s1.BranchDelay) then THE (THE s1.BranchDelay) else s1.PC + 4w);
                                       exceptionSignalled := F |>)` by
    (irule delay_nop >> qunabbrev_tac `s1` >> fs [m64_ok_def] >> rw []) >>
  qunabbrev_tac `s1` >> fs [m64_ok_def] >> simp [tock_def, mipsTheory.mips_state_component_equality] >>
  rw [] >> fs [] >> BBLAST_TAC;

Theorem bne_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Branch (BNE (rs, rt, imm)))) /\ word_at s.MEM (s.PC + 4w) (enc nop) /\
  rs <> 0w /\ rt <> 0w ==>
  nexts 2 s = SOME (tock s (if s.gpr rs <> s.gpr rt then s.PC + 4w + sw2sw imm << 2 else s.PC + 8w))
Proof
  rewrite_tac [enc_nop] >> two_tac bne_raw
QED

Theorem beq_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Branch (BEQ (rs, rt, imm)))) /\ word_at s.MEM (s.PC + 4w) (enc nop) /\
  rs <> 0w /\ rt <> 0w ==>
  nexts 2 s = SOME (tock s (if s.gpr rs = s.gpr rt then s.PC + 4w + sw2sw imm << 2 else s.PC + 8w))
Proof
  rewrite_tac [enc_nop] >> two_tac beq_raw
QED

Theorem jr_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Branch (JR rs))) /\ word_at s.MEM (s.PC + 4w) (enc nop) /\ rs <> 0w ==>
  nexts 2 s = SOME (tock s (s.gpr rs))
Proof
  rewrite_tac [enc_nop] >> two_tac jr_raw
QED

Theorem jalr_step:
  m64_ok s /\ word_at s.MEM s.PC (enc (Branch (JALR (rs, rd)))) /\ word_at s.MEM (s.PC + 4w) (enc nop) /\ rs <> 0w /\ rd <> 0w ==>
  nexts 2 s = SOME (tock s (s.gpr rs) with gpr := (rd =+ s.PC + 8w) s.gpr)
Proof
  rewrite_tac [enc_nop] >> two_tac jalr_raw
QED
