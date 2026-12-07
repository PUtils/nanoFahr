(* Backend T: the shifts, Shl and Shr, on tsem's abstract state (thumbLower). *)
Theory thumbShift
Ancestors
  machine ntl thumbStep thumbLower
Libs
  wordsLib blastLib thumbLowerLib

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
