(* Backend T, NTL to Thumb (docs/design/translator-thumb.md): the Thumb instructions the backend uses, what each does, and one lemma
   that says HOL4's L3 model of ARMv6-M (examples/l3-machine-code/m0) agrees.

   tins is the instructions, with their low-register fields; tenc is their 16-bit encoding, as the ARMv6-M manual gives it. tsem is
   what one does to a small abstract state, tstate: the eight low registers, r12 (scratch), the memory, the carry flag and the pc. The carry is
   tracked only after an instruction that sets it by an addition (c_ok); the code reads it only then. tstep_correct: from a state
   tabs relates to ts, NextStateM0 runs the instruction at the pc to a state that tabs relates to tsem i ts, with the other high
   registers, the stack pointers and the link register as they were. m0_stepLib gives the step theorems, from each instruction's
   bits with its register fields left as variables. *)
Theory thumbStep
Ancestors
  m0_step
Libs
  wordsLib blastLib m0_stepLib

(* ---- Where the state lives ---- *)

(* Low register r, as the model names it. *)
Definition lr_def:
  lr (r : word3) = R_name F (w2w r)
End

Theorem lr_eqs:
  lr 0w = RName_0 /\ lr 1w = RName_1 /\ lr 2w = RName_2 /\ lr 3w = RName_3 /\ lr 4w = RName_4 /\ lr 5w = RName_5 /\
  lr 6w = RName_6 /\ lr 7w = RName_7
Proof
  EVAL_TAC
QED

Theorem lr_11:
  !a b. lr a = lr b <=> a = b
Proof
  Cases_word_value >> Cases_word_value >> EVAL_TAC
QED

Theorem lr_not:
  !r. lr r <> RName_PC /\ lr r <> RName_LR /\ lr r <> RName_SP_main /\ lr r <> RName_SP_process /\ lr r <> RName_8 /\
      lr r <> RName_9 /\ lr r <> RName_10 /\ lr r <> RName_11 /\ lr r <> RName_12
Proof
  Cases_word_value >> EVAL_TAC
QED

(* High register r8 + k. *)
Definition hr_def:
  hr (k : word2) = R_name F (w2w k + 8w)
End

Theorem hr_eqs:
  hr 0w = RName_8 /\ hr 1w = RName_9 /\ hr 2w = RName_10 /\ hr 3w = RName_11
Proof
  EVAL_TAC
QED

Theorem hr_11:
  !a b. hr a = hr b <=> a = b
Proof
  Cases_word_value >> Cases_word_value >> EVAL_TAC
QED

Theorem hr_not:
  !k i. hr k <> lr i /\ hr k <> RName_PC /\ hr k <> RName_12 /\ hr k <> RName_LR /\ hr k <> RName_SP_main /\
        hr k <> RName_SP_process
Proof
  Cases_word_value >> Cases_word_value >> EVAL_TAC
QED

(* The two bytes of h at a, little-endian. *)
Definition half_at_def:
  half_at (m : word32 -> word8) a (h : word16) <=> m a = (7 >< 0) h /\ m (a + 1w) = (15 >< 8) h
End

(* The word at a, little-endian, and a write of one. *)
Definition mword_def:
  mword (m : word32 -> word8) a : word32 =
    ((m (a + 3w) @@ m (a + 2w)) : word16) @@ ((m (a + 1w) @@ m a) : word16)
End

Definition write_word_def:
  write_word (m : word32 -> word8) a (v : word32) =
    (a + 3w =+ (31 >< 24) v) ((a + 2w =+ (23 >< 16) v) ((a + 1w =+ (15 >< 8) v) ((a =+ (7 >< 0) v) m)))
End

(* What every step asks of the state: thread mode as FreeRTOS runs a task, little-endian, the main stack, no exception pending, and
   the pc on a halfword. *)
Definition thumb_ok_def:
  thumb_ok (ms : m0_state) <=>
    ms.exception = NoException /\ ~ms.AIRCR.ENDIANNESS /\ ~ms.CONTROL.SPSEL /\ ms.CurrentMode <> Mode_Handler /\
    aligned 1 (ms.REG RName_PC)
End

(* Every register but the low ones, r12 and the pc is as it was. *)
Definition tkeep_def:
  tkeep (ms : m0_state) ms' <=>
    !r. (!i. r <> lr i) /\ (!k. r <> hr k) /\ r <> RName_12 /\ r <> RName_PC ==> ms'.REG r = ms.REG r
End

Datatype:
  tstate = <| r : word3 -> word32 ; h : word2 -> word32 ; r12 : word32 ; mem : word32 -> word8 ; c : bool ; c_ok : bool ; pc : word32 |>
End

Definition tabs_def:
  tabs (ms : m0_state) ts <=>
    (!i. ms.REG (lr i) = ts.r i) /\ (!k. ms.REG (hr k) = ts.h k) /\ ms.REG RName_12 = ts.r12 /\ ms.MEM = ts.mem /\ ms.REG RName_PC = ts.pc /\ (ts.c_ok ==> ms.PSR.C = ts.c)
End

(* ---- The instructions ---- *)

Datatype:
  tins = TLslI word3 word3 word5        (* lsls rd, rm, #imm *)
       | TAsrI word3 word3 word5        (* asrs rd, rm, #imm; imm 0 means 32 *)
       | TLsrI word3 word3 word5        (* lsrs rd, rm, #imm; imm 0 means 32 *)
       | TAdds word3 word3 word3        (* adds rd, rn, rm *)
       | TSubs word3 word3 word3        (* subs rd, rn, rm *)
       | TMovI word3 word8              (* movs rd, #imm *)
       | TCmpI word3 word8              (* cmp rn, #imm *)
       | TAnds word3 word3              (* ands rdn, rm *)
       | TEors word3 word3
       | TLsls word3 word3              (* lsls rdn, rm: by rm's low byte *)
       | TLsrs word3 word3
       | TAsrs word3 word3
       | TAdcs word3 word3
       | TSbcs word3 word3
       | TRsbs word3 word3              (* rsbs rd, rn, #0 *)
       | TCmp word3 word3               (* cmp rn, rm *)
       | TOrrs word3 word3
       | TMuls word3 word3              (* muls rdm, rn *)
       | TMvns word3 word3              (* mvns rd, rm *)
       | TStr word3 word3 word5         (* str rt, [rn, #imm * 4] *)
       | TLdr word3 word3 word5
       | TStrb word3 word3 word5        (* strb rt, [rn, #imm] *)
       | TLdrb word3 word3 word5
       | TSxth word3 word3              (* sxth rd, rm *)
       | TSxtb word3 word3
       | TMovToR12 word3                (* mov r12, rm *)
       | TMovFromR12 word3              (* mov rd, r12 *)
       | TAddsI word3 word8             (* adds rdn, #imm *)
       | TSubsI word3 word8             (* subs rdn, #imm *)
       | TMovFromHi word3 word2         (* mov rd, r8 + k *)
       | TMovToHi word2 word3           (* mov r8 + k, rm *)
       | TBcc bool word8                (* bcs (T) or bcc (F), by imm * 2 from the pc + 4 *)
       | TB word11                      (* b, by imm * 2 from the pc + 4 *)
       | TAddPc word3                   (* add pc, rm: to the pc + 4 + rm *)
       | TLdrLit word3 word8            (* ldr rt, [pc, #imm * 4]: from the pc + 4 rounded down to a word *)
End

Definition tenc_def:
  tenc (TLslI d m i) = (0x0000w || w2w i << 6 || w2w m << 3 || w2w d) : word16 /\
  tenc (TAsrI d m i) = (0x1000w || w2w i << 6 || w2w m << 3 || w2w d) /\
  tenc (TLsrI d m i) = (0x0800w || w2w i << 6 || w2w m << 3 || w2w d) /\
  tenc (TAdds d n m) = (0x1800w || w2w m << 6 || w2w n << 3 || w2w d) /\
  tenc (TSubs d n m) = (0x1A00w || w2w m << 6 || w2w n << 3 || w2w d) /\
  tenc (TMovI d i) = (0x2000w || w2w d << 8 || w2w i) /\
  tenc (TCmpI n i) = (0x2800w || w2w n << 8 || w2w i) /\
  tenc (TAnds d m) = (0x4000w || w2w m << 3 || w2w d) /\
  tenc (TEors d m) = (0x4040w || w2w m << 3 || w2w d) /\
  tenc (TLsls d m) = (0x4080w || w2w m << 3 || w2w d) /\
  tenc (TLsrs d m) = (0x40C0w || w2w m << 3 || w2w d) /\
  tenc (TAsrs d m) = (0x4100w || w2w m << 3 || w2w d) /\
  tenc (TAdcs d m) = (0x4140w || w2w m << 3 || w2w d) /\
  tenc (TSbcs d m) = (0x4180w || w2w m << 3 || w2w d) /\
  tenc (TRsbs d n) = (0x4240w || w2w n << 3 || w2w d) /\
  tenc (TCmp n m) = (0x4280w || w2w m << 3 || w2w n) /\
  tenc (TOrrs d m) = (0x4300w || w2w m << 3 || w2w d) /\
  tenc (TMuls d n) = (0x4340w || w2w n << 3 || w2w d) /\
  tenc (TMvns d m) = (0x43C0w || w2w m << 3 || w2w d) /\
  tenc (TStr t n i) = (0x6000w || w2w i << 6 || w2w n << 3 || w2w t) /\
  tenc (TLdr t n i) = (0x6800w || w2w i << 6 || w2w n << 3 || w2w t) /\
  tenc (TStrb t n i) = (0x7000w || w2w i << 6 || w2w n << 3 || w2w t) /\
  tenc (TLdrb t n i) = (0x7800w || w2w i << 6 || w2w n << 3 || w2w t) /\
  tenc (TSxth d m) = (0xB200w || w2w m << 3 || w2w d) /\
  tenc (TSxtb d m) = (0xB240w || w2w m << 3 || w2w d) /\
  tenc (TMovToR12 m) = (0x4684w || w2w m << 3) /\
  tenc (TMovFromR12 d) = (0x4660w || w2w d) /\
  tenc (TAddsI d i) = (0x3000w || w2w d << 8 || w2w i) /\
  tenc (TSubsI d i) = (0x3800w || w2w d << 8 || w2w i) /\
  tenc (TMovFromHi d k) = (0x4640w || w2w k << 3 || w2w d) /\
  tenc (TMovToHi k m) = (0x4680w || w2w m << 3 || w2w k) /\
  tenc (TBcc c i) = ((if c then 0xD200w else 0xD300w) || w2w i) /\
  tenc (TB i) = (0xE000w || w2w i) /\
  tenc (TAddPc m) = (0x4487w || w2w m << 3) /\
  tenc (TLdrLit t i) = (0x4800w || w2w t << 8 || w2w i)
End

(* ---- What each does ---- *)

Definition tset_def:
  tset ts d v = ts with <| r := (d =+ v) ts.r ; pc := ts.pc + 2w |>
End

(* An addition that sets the carry, and keeps its result in d, or nowhere. *)
Definition tadd_def:
  tadd ts d x y c = tset ts d (FST (add_with_carry (x, y, c))) with <| c := FST (SND (add_with_carry (x, y, c))) ; c_ok := T |>
End

Definition tcmp_def:
  tcmp ts x y = ts with <| c := FST (SND (add_with_carry (x, ~y, T))) ; c_ok := T ; pc := ts.pc + 2w |>
End

(* A shift's carry is not tracked. *)
Definition tshift_def:
  tshift ts d v = tset ts d v with c_ok := F
End

Definition tsem_def:
  tsem i ts =
    let r = ts.r in
    case i of
    | TLslI d m n => tshift ts d (r m << w2n n)
    | TAsrI d m n => tshift ts d (if n = 0w then r m >> 32 else r m >> w2n n)
    | TLsrI d m n => tshift ts d (if n = 0w then r m >>> 32 else r m >>> w2n n)
    | TAdds d n m => tadd ts d (r n) (r m) F
    | TSubs d n m => tadd ts d (r n) (~r m) T
    | TMovI d n => tset ts d (w2w n)
    | TCmpI n v => tcmp ts (r n) (w2w v)
    | TAnds d m => tset ts d (r d && r m)
    | TEors d m => tset ts d (r d ?? r m)
    | TLsls d m => tshift ts d (r d << w2n ((7 >< 0) (r m) : word8))
    | TLsrs d m => tshift ts d (r d >>> w2n ((7 >< 0) (r m) : word8))
    | TAsrs d m => tshift ts d (r d >> w2n ((7 >< 0) (r m) : word8))
    | TAdcs d m => tadd ts d (r d) (r m) ts.c
    | TSbcs d m => tadd ts d (r d) (~r m) ts.c
    | TRsbs d n => tadd ts d (~r n) 0w T
    | TCmp n m => tcmp ts (r n) (r m)
    | TOrrs d m => tset ts d (r d || r m)
    | TMuls d n => tset ts d (r n * r d)
    | TMvns d m => tset ts d (~r m)
    | TStr t n v => ts with <| mem := write_word ts.mem (r n + w2w v << 2) (r t) ; pc := ts.pc + 2w |>
    | TLdr t n v => tset ts t (mword ts.mem (r n + w2w v << 2))
    | TStrb t n v => ts with <| mem := (r n + w2w v =+ (7 >< 0) (r t)) ts.mem ; pc := ts.pc + 2w |>
    | TLdrb t n v => tset ts t (w2w (ts.mem (r n + w2w v)))
    | TSxth d m => tset ts d (sw2sw ((15 >< 0) (r m) : word16))
    | TSxtb d m => tset ts d (sw2sw ((7 >< 0) (r m) : word8))
    | TMovToR12 m => ts with <| r12 := r m ; pc := ts.pc + 2w |>
    | TMovFromR12 d => tset ts d ts.r12
    | TAddsI d v => tadd ts d (r d) (w2w v) F
    | TSubsI d v => tadd ts d (r d) (~w2w v) T
    | TMovFromHi d k => tset ts d (ts.h k)
    | TMovToHi k m => ts with <| h := (k =+ r m) ts.h ; pc := ts.pc + 2w |>
    | TBcc c v => ts with pc := if ts.c = c then ts.pc + 4w + (sw2sw v << 1) else ts.pc + 2w
    | TB v => ts with pc := ts.pc + 4w + (sw2sw v << 1)
    | TAddPc m => ts with pc := (ts.pc + 4w + r m) && ~1w
    | TLdrLit t v => tset ts t (mword ts.mem (((ts.pc + 4w) && ~3w) + w2w v << 2))
End

(* What an instruction asks: a word access on a word, and the carry known when it is read. *)
Definition tok_def:
  tok i ts <=>
    case i of
    | TStr t n v => aligned 2 (ts.r n + w2w v << 2)
    | TLdr t n v => aligned 2 (ts.r n + w2w v << 2)
    | TAdcs d m => ts.c_ok
    | TSbcs d m => ts.c_ok
    | TBcc c v => ts.c_ok
    | _ => T
End

(* ---- The step theorems, from the model ---- *)

val bool1 = rhs o concl o blastLib.BBLAST_CONV o fcpSyntax.mk_fcp_index;
fun byte_bits w lo = listSyntax.mk_list (List.tabulate (8, fn i => bool1 (w, numLib.term_of_int (lo + 7 - i))), bool);

val st = ``s : m0_state``;
fun fetch_rhs th off =
  let val a = if off = 0 then ``^st.REG RName_PC`` else ``^st.REG RName_PC + 1w``
      val l = ``^st.MEM ^a``
  in Lib.first_opt (fn _ => fn h => (let val (x, r) = dest_eq h in if aconv x l then SOME r else NONE end
                                     handle HOL_ERR _ => NONE)) (hyp th)
  end;

(* The model's step theorems for mnemonic mn, their bit fields put to the fields of the instruction itm. *)
fun step_thms mn itm =
  let val w = rhs (concl (SIMP_CONV std_ss [tenc_def] ``tenc ^itm``))
      val b0 = byte_bits w 0 and b1 = byte_bits w 8
      fun fix th =
        case (fetch_rhs th 0, fetch_rhs th 1) of
          (SOME r0, SOME r1) =>
            let val (s0, _) = match_term (rand r0) b0
                val (s1, _) = match_term (rand r1) b1
            in INST (s0 @ s1) th end
        | _ => raise mk_HOL_ERR "thumbStep" "step_thms" ("no fetch hypotheses for " ^ mn)
      val ths = thumb_step (false, false) mn
  in map fix ths end;

val _ = Globals.show_assums := true;

Theorem v2w_3[local]:
  !w : word3. v2w [F; w ' 2; w ' 1; w ' 0] : word4 = w2w w
Proof
  BBLAST_TAC
QED

Theorem v2w_3b[local]:
  !w : word3. v2w [w ' 2; w ' 1; w ' 0] : word3 = w
Proof
  BBLAST_TAC
QED

Theorem v2w_5[local]:
  !w : word5. v2w [w ' 4; w ' 3; w ' 2; w ' 1; w ' 0] : word5 = w
Proof
  BBLAST_TAC
QED

Theorem v2w_8[local]:
  !w : word8. v2w [w ' 7; w ' 6; w ' 5; w ' 4; w ' 3; w ' 2; w ' 1; w ' 0] : word8 = w
Proof
  BBLAST_TAC
QED

Theorem aligned_add2[local]:
  aligned 1 (x : word32) ==> aligned 1 (x + 2w)
Proof
  rw [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC
QED

Theorem v2w_7[local]:
  !w : word5. (w2w (v2w [w ' 4; w ' 3; w ' 2; w ' 1; w ' 0; F; F] : 7 word) : word32) = w2w w << 2
Proof
  BBLAST_TAC
QED

Theorem hr_v2w[local]:
  !k : word2. R_name F (v2w [T; F; k ' 1; k ' 0]) = hr k
Proof
  rw [hr_def] >> AP_TERM_TAC >> BBLAST_TAC
QED

Theorem hr_not13[local]:
  !k : word2. (v2w [T; F; k ' 1; k ' 0] : word4 = 13w <=> F) /\ (v2w [T; F; k ' 1; k ' 0] : word4 = 15w <=> F)
Proof
  BBLAST_TAC
QED

Theorem r12_name[local]:
  !b (d : word3). R_name b 12w = RName_12 /\ v2w [T; T; F; F] : word4 = 12w /\ (w2w d : word4 = 13w <=> F)
Proof
  rw [R_name_def] >> TRY EVAL_TAC >> BBLAST_TAC
QED

Theorem align_and[local]:
  !x : word32. align 2 x = x && ~3w
Proof
  rewrite_tac [alignmentTheory.align_bitwise_and] >> BBLAST_TAC
QED

Theorem v2w_10[local]:
  !w : word8. (w2w (v2w [w ' 7; w ' 6; w ' 5; w ' 4; w ' 3; w ' 2; w ' 1; w ' 0; F; F] : 10 word) : word32) = w2w w << 2
Proof
  BBLAST_TAC
QED

val v2w_rws = [align_and, v2w_10, hr_not13, hr_v2w, r12_name, v2w_7, v2w_3, v2w_3b, v2w_5, v2w_8, GSYM lr_def];
val fin_rws = v2w_rws @ [wordsTheory.FST_ADD_WITH_CARRY, wordsTheory.ADD_WITH_CARRY_SUB, LET_THM, tsem_def, tset_def, tadd_def, tcmp_def, tshift_def, combinTheory.APPLY_UPDATE_THM, lr_not, lr_11, hr_not, hr_11, GSYM hr_not,
                         mword_def, write_word_def];

fun ptac msg (g as (asl, w)) =
  (print ("\n==== " ^ msg ^ "\n"); List.app (fn a => (print_term a; print "\n")) asl; print "------\n"; print_term w;
   print "\n"; ALL_TAC g);

(* Proves the step lemma for instruction itm (mnemonic mn): the bytes from half_at, the state from thumb_ok; then each of
   thumb_ok, tkeep and tabs of the state the model gives. *)
fun step_tac mn itm =
  let val ths = map (REWRITE_RULE [AND_IMP_INTRO] o Q.INST [`s` |-> `ms`] o DISCH_ALL) (step_thms mn itm)
      val ss = srw_ss() ++ bitstringLib.v2w_n2w_ss
      val side = rpt conj_tac >> full_simp_tac ss v2w_rws >> rpt (qpat_x_assum `!i. _` kall_tac) >> FULL_BBLAST_TAC
      val fin =
        full_simp_tac ss v2w_rws >>
        rpt conj_tac >>
        TRY (fs [thumb_ok_def, aligned_add2] >> NO_TAC) >>
        TRY (fs [thumb_ok_def, alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC >> NO_TAC) >>
        TRY (rw [tkeep_def, combinTheory.APPLY_UPDATE_THM] >> fs v2w_rws >> metis_tac [] >> NO_TAC) >>
                rw [tabs_def] >> full_simp_tac ss fin_rws >>
        rw [] >> fs [lr_11, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >>
        rw [] >> fs [] >> TRY BBLAST_TAC
  in rpt strip_tac >> fs [thumb_ok_def, tabs_def, half_at_def, tenc_def, tok_def] >>
     (case ths of
        [th] => mp_tac th >> impl_tac >- side >> disch_then (fn th => simp_tac (srw_ss()) [th]) >> fin
      | _ => FIRST (map (fn th =>
               mp_tac th >> impl_tac >- side >>
               disch_then (fn th => simp_tac (srw_ss()) [th]) >> fin >> NO_TAC) ths))
  end;

(* A conditional branch: the model gives one theorem for each value of the carry. *)
fun step_tac_c mn itm = Cases_on `ms.PSR.C` >> step_tac mn itm;

Definition tpost_def:
  tpost ms ts' <=> ?ms'. NextStateM0 ms = SOME ms' /\ thumb_ok ms' /\ tabs ms' ts' /\ tkeep ms ms'
End

fun step_lemma mn itm =
  let val goal = ``thumb_ok ms /\ tabs ms ts /\ half_at ts.mem ts.pc (tenc ^itm) /\ tok ^itm ts ==> tpost ms (tsem ^itm ts)``
  in prove (goal, rewrite_tac [tpost_def] >> step_tac mn itm) end;

val s_lsli = step_lemma "LSLS (imm)" ``TLslI d m n``;
val s_asri = step_lemma "ASRS (imm)" ``TAsrI d m n``;
val s_lsri = step_lemma "LSRS (imm)" ``TLsrI d m n``;
val s_adds = step_lemma "ADDS" ``TAdds d n m``;
val s_subs = step_lemma "SUBS" ``TSubs d n m``;
val s_movi = step_lemma "MOVS" ``TMovI d n``;
val s_cmpi = step_lemma "CMP (imm)" ``TCmpI n v``;
val s_ands = step_lemma "ANDS" ``TAnds d m``;
val s_eors = step_lemma "EORS" ``TEors d m``;
val s_lsls = step_lemma "LSLS" ``TLsls d m``;
val s_lsrs = step_lemma "LSRS" ``TLsrs d m``;
val s_asrs = step_lemma "ASRS" ``TAsrs d m``;
val s_adcs = step_lemma "ADCS" ``TAdcs d m``;
val s_sbcs = step_lemma "SBCS" ``TSbcs d m``;
val s_rsbs = step_lemma "RSBS" ``TRsbs d n``;
val s_cmp = step_lemma "CMP" ``TCmp n m``;
val s_orrs = step_lemma "ORRS" ``TOrrs d m``;
val s_muls = step_lemma "MULS" ``TMuls d n``;
val s_mvns = step_lemma "MVNS" ``TMvns d m``;
val s_str = step_lemma "STR (imm)" ``TStr t n v``;
val s_ldr = step_lemma "LDR (imm)" ``TLdr t n v``;
val s_strb = step_lemma "STRB (imm)" ``TStrb t n v``;
val s_ldrb = step_lemma "LDRB (imm)" ``TLdrb t n v``;
val s_sxth = step_lemma "SXTH" ``TSxth d m``;
val s_sxtb = step_lemma "SXTB" ``TSxtb d m``;
val s_movtor12 = step_lemma "MOV" ``TMovToR12 m``;
val s_movfromr12 = step_lemma "MOV" ``TMovFromR12 d``;
val s_addsi = step_lemma "ADDS (imm)" ``TAddsI d v``;
val s_subsi = step_lemma "SUBS (imm)" ``TSubsI d v``;
val s_movfromhi = step_lemma "MOV" ``TMovFromHi d k``;
val s_movtohi = step_lemma "MOV" ``TMovToHi k m``;
fun step_lemma_c mn itm =
  let val goal = ``thumb_ok ms /\ tabs ms ts /\ half_at ts.mem ts.pc (tenc ^itm) /\ tok ^itm ts ==> tpost ms (tsem ^itm ts)``
  in prove (goal, rewrite_tac [tpost_def] >> step_tac_c mn itm) end;
val s_bcs = step_lemma_c "BCS" ``TBcc T v``;
val s_bcc = step_lemma_c "BCC" ``TBcc F v``;
val s_b = step_lemma "B" ``TB v``;
val s_addpc = step_lemma "ADD (pc)" ``TAddPc m``;
val s_ldrlit = step_lemma "LDR (lit)" ``TLdrLit t v``;

Theorem tstep_correct:
  thumb_ok ms /\ tabs ms ts /\ half_at ts.mem ts.pc (tenc i) /\ tok i ts ==> tpost ms (tsem i ts)
Proof
  Cases_on `i` >> TRY (rename1 `TBcc cc _` >> Cases_on `cc`) >>
  MAP_FIRST MATCH_ACCEPT_TAC
    [s_addsi, s_subsi, s_movfromhi, s_movtohi, s_bcs, s_bcc, s_b, s_addpc, s_ldrlit, s_lsli, s_asri, s_lsri, s_adds, s_subs, s_movi, s_cmpi, s_ands, s_eors, s_lsls, s_lsrs, s_asrs, s_adcs, s_sbcs, s_rsbs, s_cmp,
     s_orrs, s_muls, s_mvns, s_str, s_ldr, s_strb, s_ldrb, s_sxth, s_sxtb, s_movtor12, s_movfromr12]
QED

(* ---- Straight-line code ---- *)

Definition m0_next_def:
  m0_next ms ms' <=> NextStateM0 ms = SOME ms'
End

Definition trun_def:
  trun [] ts = ts /\
  trun (i :: is) ts = trun is (tsem i ts)
End

(* Each instruction in place at the pc when it runs, and what it asks. *)
Definition truns_def:
  truns [] ts = T /\
  truns (i :: is) ts = (half_at ts.mem ts.pc (tenc i) /\ tok i ts /\ truns is (tsem i ts))
End

Theorem tkeep_trans[local]:
  tkeep ms ms1 /\ tkeep ms1 ms2 ==> tkeep ms ms2
Proof
  rw [tkeep_def]
QED

Theorem tkeep_refl[local]:
  tkeep ms ms
Proof
  rw [tkeep_def]
QED

Theorem truns_correct:
  !is ts ms. thumb_ok ms /\ tabs ms ts /\ truns is ts ==>
             ?ms'. NRC m0_next (LENGTH is) ms ms' /\ thumb_ok ms' /\ tabs ms' (trun is ts) /\ tkeep ms ms'
Proof
  Induct >- (rw [truns_def, trun_def, arithmeticTheory.NRC] >> rw [tkeep_refl]) >>
  rpt strip_tac >> fs [truns_def, trun_def] >>
  `tpost ms (tsem h ts)` by (irule tstep_correct >> simp []) >>
  fs [tpost_def] >>
  first_x_assum (qspecl_then [`tsem h ts`, `ms'`] mp_tac) >> impl_tac >- simp [] >> strip_tac >>
  qexists_tac `ms''` >> simp [arithmeticTheory.NRC] >>
  conj_tac >- (qexists_tac `ms'` >> simp [m0_next_def]) >>
  metis_tac [tkeep_trans]
QED
