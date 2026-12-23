(* Backend T: the comparisons, Ltu, Slt and Eq, on tsem's abstract state (thumbLower). *)
Theory thumbCmp
Ancestors
  machine ntl thumbStep thumbLower
Libs
  wordsLib blastLib thumbLowerLib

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
