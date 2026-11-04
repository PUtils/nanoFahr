(* The encoding is a bijection: every well-formed instruction has an encoding,
   and any bytes that decode have exactly one meaning and are the only bytes with
   that meaning. Nothing here assumes the code is well formed beyond being bytes. *)

From Stdlib Require Import ZArith Bool Lia.
From NanoFahr Require Import Machine.
Open Scope Z_scope.

Lemma is_zero_eq : forall x, is_zero x = true -> x = 0.
Proof. intros x H. unfold is_zero in H. apply Z.eqb_eq. exact H. Qed.

Lemma alu_of_opcode_inv : forall n f, alu_of_opcode n = Some f -> alu_opcode f = n.
Proof.
  intros n f H. unfold alu_of_opcode in H.
  repeat match goal with
  | H : context [if ?c then _ else _] |- _ => destruct c eqn:?
  end;
  try discriminate;
  inversion H; subst; cbn;
  repeat match goal with
  | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E
  end; lia.
Qed.

Theorem decode_encode : forall i op a b c imm,
  instr_wf i = true ->
  encode i = (op, a, b, c, imm) ->
  decode op a b c imm = Some i.
Proof.
  intros i op a b c imm WF E.
  destruct i; try destruct w; try destruct f; try destruct op0; cbn in E; inversion E; subst;
    cbn in WF; unfold decode, regs3 in *; cbn;
    repeat rewrite andb_true_iff in WF;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    | H : is_reg ?x = true |- _ => rewrite H; clear H
    end; reflexivity.
Qed.

(* The converse, which is what rules out a second encoding: whatever decodes is
   the canonical encoding of the instruction it decodes to. *)
Theorem encode_decode : forall op a b c imm i,
  decode op a b c imm = Some i ->
  encode i = (op, a, b, c, imm) /\ instr_wf i = true.
Proof.
  intros op a b c imm i H. unfold decode, regs3 in H.
  repeat match goal with
  | H : context [if ?x then _ else _] |- _ => destruct x eqn:?
  | H : context [match alu_of_opcode ?n with _ => _ end] |- _ =>
      destruct (alu_of_opcode n) eqn:?
  end;
  try discriminate H;
  inversion H; subst;
  repeat match goal with
  | E : (_ && _) = true |- _ => apply andb_true_iff in E; destruct E
  | E : is_zero _ = true |- _ => apply is_zero_eq in E; subst
  | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E; subst
  | E : alu_of_opcode _ = Some _ |- _ => apply alu_of_opcode_inv in E; subst
  end;
  cbn; unfold regs3;
  repeat match goal with
  | E : is_reg ?x = true |- _ => rewrite E; clear E
  end;
  auto.
Qed.

Theorem encoding_unique : forall op a b c imm op' a' b' c' imm' i,
  decode op a b c imm = Some i ->
  decode op' a' b' c' imm' = Some i ->
  op = op' /\ a = a' /\ b = b' /\ c = c' /\ imm = imm'.
Proof.
  intros op a b c imm op' a' b' c' imm' i H1 H2.
  destruct (encode_decode _ _ _ _ _ _ H1) as [E1 _].
  destruct (encode_decode _ _ _ _ _ _ H2) as [E2 _].
  rewrite E1 in E2. inversion E2. auto.
Qed.

Definition is_byte (x : Z) : Prop := 0 <= x < 256.

Theorem imm_range : forall b4 b5 b6 b7,
  is_byte b4 -> is_byte b5 -> is_byte b6 -> is_byte b7 ->
  0 <= imm_of_bytes b4 b5 b6 b7 < 4294967296.
Proof. unfold is_byte, imm_of_bytes. intros. lia. Qed.

(* The same at the level the VM reads: two 8-byte sequences meaning the same
   instruction are the same 8 bytes. *)
Theorem bytes_unique :
  forall b0 b1 b2 b3 b4 b5 b6 b7 b0' b1' b2' b3' b4' b5' b6' b7' i,
  is_byte b4 -> is_byte b5 -> is_byte b6 -> is_byte b7 ->
  is_byte b4' -> is_byte b5' -> is_byte b6' -> is_byte b7' ->
  decode b0 b1 b2 b3 (imm_of_bytes b4 b5 b6 b7) = Some i ->
  decode b0' b1' b2' b3' (imm_of_bytes b4' b5' b6' b7') = Some i ->
  b0 = b0' /\ b1 = b1' /\ b2 = b2' /\ b3 = b3' /\
  b4 = b4' /\ b5 = b5' /\ b6 = b6' /\ b7 = b7'.
Proof.
  intros until i. intros R4 R5 R6 R7 R4' R5' R6' R7' H1 H2.
  destruct (encoding_unique _ _ _ _ _ _ _ _ _ _ _ H1 H2) as [A [B [C [D E]]]].
  unfold is_byte, imm_of_bytes in *. repeat split; auto; lia.
Qed.
