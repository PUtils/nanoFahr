(* The encoding is a bijection: every well-formed instruction has an encoding, and any bytes that decode have exactly one meaning and are
   the only bytes with that meaning. Restates theories/Encoding.v.

   Proofs go opcode by opcode. Opcodes are bytes, so there are finitely many below the last one that means anything, and for a fixed
   opcode the decoder collapses to one branch at once. Splitting its 45 conditions symbolically instead takes minutes. *)
Theory encoding
Ancestors
  machine
Libs
  wordsLib

Definition encode_def:
  encode (Halt a) = (1n, a, 0n, 0n, 0w:word32) /\ encode (Li a imm) = (2, a, 0, 0, imm) /\ encode (Mov a b) = (3, a, b, 0, 0w) /\
  encode (Ext Sext8 a b) = (4, a, b, 0, 0w) /\ encode (Ext Sext16 a b) = (5, a, b, 0, 0w) /\
  encode (Ext Sext32 a b) = (6, a, b, 0, 0w) /\ encode (Ext Zext32 a b) = (7, a, b, 0, 0w) /\
  encode (Alu f a b c) = (alu_opcode f, a, b, c, 0w) /\ encode (Sel a b c d) = (40, a, b, c, n2w d) /\
  encode (Divu a b c) = (26, a, b, c, 0w) /\
  encode (Remu a b c) = (27, a, b, c, 0w) /\ encode (Divs a b c) = (30, a, b, c, 0w) /\ encode (Rems a b c) = (31, a, b, c, 0w) /\
  encode (FBin FAdd a b c) = (96, a, b, c, 0w) /\ encode (FBin FSub a b c) = (97, a, b, c, 0w) /\
  encode (FBin FMul a b c) = (98, a, b, c, 0w) /\ encode (FBin FDiv a b c) = (99, a, b, c, 0w) /\
  encode (FCmp FLt a b c) = (100, a, b, c, 0w) /\ encode (FCmp FLe a b c) = (101, a, b, c, 0w) /\
  encode (FCmp FEq a b c) = (102, a, b, c, 0w) /\ encode (FUn FSqrt a b) = (104, a, b, 0, 0w) /\
  encode (FUn IToF a b) = (105, a, b, 0, 0w) /\ encode (FUn FToI a b) = (106, a, b, 0, 0w) /\
  encode (FUn FToS a b) = (107, a, b, 0, 0w) /\ encode (FUn SToF a b) = (108, a, b, 0, 0w) /\
  encode (QBin QAdd a b c) = (112, a, b, c, 0w) /\ encode (QBin QSub a b c) = (113, a, b, c, 0w) /\
  encode (QBin QMul a b c) = (114, a, b, c, 0w) /\ encode (QBin QDiv a b c) = (115, a, b, c, 0w) /\
  encode (QCmp QLt a b c) = (116, a, b, c, 0w) /\ encode (QCmp QLe a b c) = (117, a, b, c, 0w) /\
  encode (QCmp QEq a b c) = (118, a, b, c, 0w) /\ encode (QNorm a b) = (119, a, b, 0, 0w) /\
  encode (QRound a b c) = (120, a, b, c, 0w) /\
  encode (Load W8 a b imm) = (32, a, b, 0, imm) /\ encode (Load W64 a b imm) = (33, a, b, 0, imm) /\
  encode (Store W8 a b imm) = (34, a, b, 0, imm) /\ encode (Store W64 a b imm) = (35, a, b, 0, imm) /\
  encode (Load W16 a b imm) = (36, a, b, 0, imm) /\ encode (Load W32 a b imm) = (37, a, b, 0, imm) /\
  encode (Store W16 a b imm) = (38, a, b, 0, imm) /\ encode (Store W32 a b imm) = (39, a, b, 0, imm) /\
  encode (Jmp t) = (48, 0, 0, 0, n2w t) /\ encode (Bnz a t) = (49, a, 0, 0, n2w t) /\ encode (Jal a t) = (50, a, 0, 0, n2w t) /\
  encode (Jr a) = (51, a, 0, 0, 0w) /\ encode (Host cap) = (64, 0, 0, 0, n2w cap) /\ encode (HostIo cap) = (65, 0, 0, 0, n2w cap)
End

(* Registers below 16, and a target or capability that fits the 32-bit immediate. Rocq's immediate is an unbounded integer, so its version
   needs no bound on those; here the field is a word, as in the file. *)
Definition instr_wf_def:
  instr_wf (Halt a) = is_reg a /\ instr_wf (Li a _) = is_reg a /\ instr_wf (Bnz a t) = (is_reg a /\ t < 2 ** 32) /\
  instr_wf (Jal a t) = (is_reg a /\ t < 2 ** 32) /\ instr_wf (Jr a) = is_reg a /\
  instr_wf (Mov a b) = (is_reg a /\ is_reg b) /\ instr_wf (Ext _ a b) = (is_reg a /\ is_reg b) /\
  instr_wf (FUn _ a b) = (is_reg a /\ is_reg b) /\ instr_wf (Load _ a b _) = (is_reg a /\ is_reg b) /\
  instr_wf (Store _ a b _) = (is_reg a /\ is_reg b) /\
  instr_wf (Alu _ a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\
  instr_wf (Sel a b c d) = (is_reg a /\ is_reg b /\ is_reg c /\ is_reg d) /\
  instr_wf (Divu a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\
  instr_wf (Remu a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\ instr_wf (Divs a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\
  instr_wf (Rems a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\ instr_wf (FBin _ a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\
  instr_wf (FCmp _ a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\
  instr_wf (QBin _ a b c) = (is_pair a /\ is_pair b /\ is_pair c) /\
  instr_wf (QCmp _ a b c) = (is_reg a /\ is_pair b /\ is_pair c) /\
  instr_wf (QNorm a b) = (is_pair a /\ is_pair b) /\ instr_wf (QRound a b c) = (is_pair a /\ is_pair b /\ is_reg c) /\
  instr_wf (Jmp t) = (t < 2 ** 32) /\ instr_wf (Host cap) = (cap < 2 ** 32) /\ instr_wf (HostIo cap) = (cap < 2 ** 32)
End

Theorem alu_of_opcode_inv:
  alu_of_opcode op = SOME f ==> alu_opcode f = op
Proof
  rw[alu_of_opcode_def] >> simp[alu_opcode_def]
QED

Theorem w2n_32[local]:
  w2n (imm : word32) < 2 ** 32
Proof
  assume_tac (INST_TYPE [alpha |-> ``:32``] wordsTheory.w2n_lt) >> fs[wordsTheory.dimword_def]
QED

Definition dec_ok_def:
  dec_ok op a b c imm <=> case decode op a b c imm of NONE => T | SOME x => encode x = (op, a, b, c, imm) /\ instr_wf x
End

(* Each opcode below 121 by itself, as separate theorems: one simplification of all of them at once takes minutes. 121 covers the q64
   opcodes 112-120; 109-111 decode to nothing, so dec_ok holds there vacuously. *)
val each = List.tabulate (121, fn k =>
  prove (``dec_ok ^(numSyntax.term_of_int k) a b c imm``,
         simp[dec_ok_def, decode_def, alu_of_opcode_def] >> rw[encode_def, instr_wf_def, alu_opcode_def, w2n_32, is_reg_def, is_pair_def]));

Theorem decode_small[local]:
  !op. op < 121 ==> dec_ok op a b c imm
Proof
  rpt (CONV_TAC (numLib.BOUNDED_FORALL_CONV (SIMP_CONV bool_ss [])) >> rewrite_tac each) >> simp[]
QED

Theorem decode_large[local]:
  121 <= op ==> dec_ok op a b c imm
Proof
  rw[dec_ok_def, decode_def, alu_of_opcode_def]
QED

(* Whatever decodes is the canonical encoding of the instruction it decodes to, so there is no second encoding. *)
Theorem encode_decode:
  decode op a b c imm = SOME i ==> encode i = (op, a, b, c, imm) /\ instr_wf i
Proof
  strip_tac >> `dec_ok op a b c imm` by (Cases_on `op < 121` >> simp[decode_small, decode_large]) >> gvs[dec_ok_def]
QED

(* The else register of a sel rides in the immediate; being a register it is below 16, so it survives the round trip. *)
Theorem w2n_n2w_reg[local]:
  d < 16 ==> w2n (n2w d : word32) = d
Proof
  rpt strip_tac >> `d < 4294967296` by decide_tac >> simp[]
QED

(* Every well-formed instruction decodes from its encoding. *)
(* The q64 constructors carry a qbin / qcmp field (QBin, QCmp); those are cased alongside the ext / fbin / fcmp / width fields. The
   exact fresh field-variable names are build-dependent, so the extra Cases_on below are confirmed on the Kaggle build. *)
Theorem decode_encode:
  instr_wf i /\ encode i = (op, a, b, c, imm) ==> decode op a b c imm = SOME i
Proof
  Cases_on `i` >> TRY (Cases_on `e`) >> TRY (Cases_on `f`) >> TRY (Cases_on `q`) >> TRY (Cases_on `q'`) >>
  TRY (Cases_on `a'`) >> TRY (Cases_on `w`) >>
  rw[encode_def, instr_wf_def, is_reg_def, is_pair_def] >>
  simp[decode_def, alu_of_opcode_def, alu_opcode_def, is_reg_def, is_pair_def, w2n_n2w_reg] >>
  TRY (Cases_on `a'` >> simp[alu_opcode_def, alu_of_opcode_def] >> NO_TAC)
QED

Theorem decode_op:
  decode op a b c imm = SOME i ==> encode_op i = op
Proof
  strip_tac >> drule encode_decode >> Cases_on `i` >> TRY (Cases_on `e`) >> TRY (Cases_on `f`) >>
  TRY (Cases_on `q`) >> TRY (Cases_on `q'`) >> TRY (Cases_on `w`) >>
  rw[encode_def, encode_op_def]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("encode_decode", encode_decode), ("decode_encode", decode_encode), ("decode_op", decode_op)];
