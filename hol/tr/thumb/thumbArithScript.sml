(* Backend T: NMov, the additive and bitwise NAlu operations, and NExt, on tsem's abstract state (thumbLower). *)
Theory thumbArith
Ancestors
  machine ntl thumbStep thumbLower
Libs
  wordsLib blastLib thumbLowerLib

Theorem mov_correct:
  a < 16 /\ b < 16 /\ op_pre s ts (mov_tcode a b) ==> op_post s a (s.regs b) ts (mov_tcode a b)
Proof
  op_tac [``a : num``, ``b : num``]
QED

Theorem sel_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\
  op_pre s ts (ld2 b 0w 1w ++ [TOrrs 0w 1w; TRsbs 2w 0w; TSbcs 2w 2w] ++ ld2 c 0w 1w ++ ld2 d 3w 4w ++
               [TEors 0w 3w; TAnds 0w 2w; TEors 0w 3w; TEors 1w 4w; TAnds 1w 2w; TEors 1w 4w] ++ st2 a) ==>
  op_post s a (if s.regs b <> 0w then s.regs c else s.regs d) ts
    (ld2 b 0w 1w ++ [TOrrs 0w 1w; TRsbs 2w 0w; TSbcs 2w 2w] ++ ld2 c 0w 1w ++ ld2 d 3w 4w ++
     [TEors 0w 3w; TAnds 0w 2w; TEors 0w 3w; TEors 1w 4w; TAnds 1w 2w; TEors 1w 4w] ++ st2 a)
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``, ``d : num``]
QED

Theorem add_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c [TAdds 0w 0w 2w; TAdcs 1w 3w]) ==>
  op_post s a (alu_eval Add (s.regs b) (s.regs c)) ts (bin a b c [TAdds 0w 0w 2w; TAdcs 1w 3w])
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem sub_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c [TSubs 0w 0w 2w; TSbcs 1w 3w]) ==>
  op_post s a (alu_eval Sub (s.regs b) (s.regs c)) ts (bin a b c [TSubs 0w 0w 2w; TSbcs 1w 3w])
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem and_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c [TAnds 0w 2w; TAnds 1w 3w]) ==>
  op_post s a (alu_eval And (s.regs b) (s.regs c)) ts (bin a b c [TAnds 0w 2w; TAnds 1w 3w])
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem or_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c [TOrrs 0w 2w; TOrrs 1w 3w]) ==>
  op_post s a (alu_eval Or (s.regs b) (s.regs c)) ts (bin a b c [TOrrs 0w 2w; TOrrs 1w 3w])
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED

Theorem xor_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ op_pre s ts (bin a b c [TEors 0w 2w; TEors 1w 3w]) ==>
  op_post s a (alu_eval Xor (s.regs b) (s.regs c)) ts (bin a b c [TEors 0w 2w; TEors 1w 3w])
Proof
  op_tac [``a : num``, ``b : num``, ``c : num``]
QED


(* NExt f a b: the low word, extended, and its sign or 0 above. *)
Definition ext_tcode_def:
  ext_tcode f a b =
    TLdr 0w 7w (n2w (2 * b)) ::
    (case f of
     | Sext8 => [TSxtb 0w 0w; TAsrI 1w 0w 31w]
     | Sext16 => [TSxth 0w 0w; TAsrI 1w 0w 31w]
     | Sext32 => [TAsrI 1w 0w 31w]
     | Zext32 => [TMovI 1w 0w]) ++ st2 a
End

Theorem ext_correct:
  a < 16 /\ b < 16 /\ op_pre s ts (ext_tcode f a b) ==> op_post s a (ext_eval f (s.regs b)) ts (ext_tcode f a b)
Proof
  Cases_on `f` >> simp_tac (srw_ss ()) [ext_tcode_def] >> op_tac [``a : num``, ``b : num``]
QED
