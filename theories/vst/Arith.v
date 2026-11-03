(* The ALU, and division. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Simple.
Import NanoFahr.Machine (Prog, State).

Definition alu_spec :=
  DECLARE _nf_alu
  WITH f : M.alu, x : Z, y : Z
  PRE [ tuchar, tulong, tulong ]
    PROP (0 <= x < two64; 0 <= y < two64)
    PARAMS (Vint (Int.repr (M.alu_opcode f)); Vlong (Int64.repr x); Vlong (Int64.repr y))
    SEP ()
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (S.alu_eval f x y)))
    SEP ().

Definition exec_alu_spec :=
  DECLARE _nf_exec_alu
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State,
       f : M.alu, a : Z, b : Z, c : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuchar, tuchar ]
    PROP (readable_share sh; prog_ok p l; running_ok p st;
          0 <= a < 16; 0 <= b < 16; 0 <= c < 16)
    PARAMS (pp; s; Vint (Int.repr (M.alu_opcode f)); Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st (M.Alu f a b c))).

(* op is 26 for divu and 27 for remu. *)
Definition exec_div_spec :=
  DECLARE _nf_exec_div
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State,
       op : Z, i : M.instr, a : Z, b : Z, c : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuchar, tuchar ]
    PROP (readable_share sh; prog_ok p l; running_ok p st;
          0 <= a < 16; 0 <= b < 16; 0 <= c < 16;
          (op = 26 /\ i = M.Divu a b c) \/ (op = 27 /\ i = M.Remu a b c))
    PARAMS (pp; s; Vint (Int.repr op); Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st i)).

Definition Gprog2 : funspecs :=
  ltac:(with_library prog [alu_spec; goto_spec; exec_alu_spec; exec_div_spec]).

Lemma mask63 : forall y, Z.land y 63 = y mod 64.
Proof. intro y. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma mask63_range : forall y, 0 <= Z.land y 63 < 64.
Proof. intro y. rewrite mask63. apply Z.mod_pos_bound. lia. Qed.

Lemma shift_amount : forall y, 0 <= Z.land y 63 < two64.
Proof. intro y. pose proof (mask63_range y). unfold two64. lia. Qed.

Lemma alu_case_mask : forall y, 0 <= y < two64 ->
  Int64.Z_mod_modulus (Z.land (Int64.Z_mod_modulus y) 63) < 64.
Proof.
  intros y H. rewrite !Int64.Z_mod_modulus_eq.
  assert (Y : y mod Int64.modulus = y).
  { apply Z.mod_small. unfold two64 in H. change Int64.modulus with 18446744073709551616. lia. }
  rewrite Y. pose proof (mask63_range y) as M.
  rewrite Z.mod_small by (change Int64.modulus with 18446744073709551616; lia).
  apply M.
Qed.

Lemma xor64 : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.xor (Int64.repr x) (Int64.repr y) = Int64.repr (Z.lxor x y).
Proof. intros. unfold Int64.xor. rewrite !unsigned64 by assumption. reflexivity. Qed.

Lemma shl64 : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.shl (Int64.repr x) (Int64.repr (Z.land y 63)) = Int64.repr (Z.shiftl x (y mod 64)).
Proof.
  intros. unfold Int64.shl. rewrite !unsigned64 by (apply shift_amount || assumption).
  rewrite mask63. reflexivity.
Qed.

Lemma shru64 : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.shru (Int64.repr x) (Int64.repr (Z.land y 63)) = Int64.repr (Z.shiftr x (y mod 64)).
Proof.
  intros. unfold Int64.shru. rewrite !unsigned64 by (apply shift_amount || assumption).
  rewrite mask63. reflexivity.
Qed.

Lemma eq64 : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.eq (Int64.repr x) (Int64.repr y) = (x =? y).
Proof.
  intros. unfold Int64.eq. rewrite !unsigned64 by assumption.
  destruct (zeq x y); symmetry; [apply Z.eqb_eq | apply Z.eqb_neq]; assumption.
Qed.

Ltac alu_case :=
  forward_if; try (exfalso; lia).

Lemma body_nf_alu : semax_body Vprog Gprog2 f_nf_alu alu_spec.
Proof.
  start_function.
  destruct f; cbn [M.alu_opcode]; alu_case.
  all: try solve [forward].
  all: try solve [forward; entailer!].
  - forward. entailer!. cbn [S.alu_eval]. rewrite xor64 by assumption. reflexivity.
  - forward.
    + entailer!. apply alu_case_mask; assumption.
    + entailer!. cbn [S.alu_eval]. rewrite shl64 by assumption. reflexivity.
  - forward.
    + entailer!. apply alu_case_mask; assumption.
    + entailer!. cbn [S.alu_eval]. rewrite shru64 by assumption. reflexivity.
  - forward_if.
    + forward. rewrite ltu64 in H1 by assumption. apply Z.ltb_lt in H1.
      entailer!. cbn [S.alu_eval]. replace (x <? y) with true by (symmetry; apply Z.ltb_lt; exact H1). reflexivity.
    + forward. rewrite ltu64 in H1 by assumption. apply Z.ltb_ge in H1.
      entailer!. cbn [S.alu_eval]. replace (x <? y) with false by (symmetry; apply Z.ltb_ge; exact H1). reflexivity.
  - forward_if.
    + forward. rewrite eq64 in H1 by assumption. apply Z.eqb_eq in H1. subst y.
      entailer!. cbn [S.alu_eval]. rewrite Z.eqb_refl. reflexivity.
    + forward.
      assert (N : x <> y) by (intro Z0; apply H1; rewrite Z0; reflexivity).
      entailer!. cbn [S.alu_eval]. replace (x =? y) with false by (symmetry; apply Z.eqb_neq; exact N). reflexivity.
Qed.

Lemma body_nf_exec_alu : semax_body Vprog Gprog2 f_nf_exec_alu exec_alu_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P F]]].
  pose proof (running_next p l st H Hr) as Hn.
  pose proof (reg_range st b W) as Hb.
  pose proof (reg_range st c W) as Hc.
  unfold state_rep, state_vals.
  forward.
  forward.
  read_reg st b.
  read_reg st c.
  forward_call (f, M.regs st b, M.regs st c).
  forward.
  finish_write pp sh p l s st a (S.alu_eval f (M.regs st b) (M.regs st c)) (M.pc st + 1).
Qed.

Lemma divu64 : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.divu (Int64.repr x) (Int64.repr y) = Int64.repr (x / y).
Proof. intros. unfold Int64.divu. rewrite !unsigned64 by assumption. reflexivity. Qed.

Lemma modu64 : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.modu (Int64.repr x) (Int64.repr y) = Int64.repr (x mod y).
Proof. intros. unfold Int64.modu. rewrite !unsigned64 by assumption. reflexivity. Qed.

Lemma after_div_zero : forall p st i a b c,
  (i = M.Divu a b c \/ i = M.Remu a b c) -> M.regs st c = 0 ->
  after p st i = S.with_stat st (M.Trapped M.DivZero).
Proof.
  intros p st i a b c [-> | ->] Z0; unfold after; cbn; rewrite Z0; reflexivity.
Qed.

Lemma after_div_nonzero : forall p st a b c, M.regs st c <> 0 ->
  after p st (M.Divu a b c) =
    S.goto p (S.set_reg (M.regs st) a (M.regs st b / M.regs st c)) (M.mem st) st (M.pc st + 1).
Proof.
  intros p st a b c N. unfold after; cbn.
  replace (M.regs st c =? 0) with false by (symmetry; apply Z.eqb_neq; exact N). reflexivity.
Qed.

Lemma after_rem_nonzero : forall p st a b c, M.regs st c <> 0 ->
  after p st (M.Remu a b c) =
    S.goto p (S.set_reg (M.regs st) a (M.regs st b mod M.regs st c)) (M.mem st) st (M.pc st + 1).
Proof.
  intros p st a b c N. unfold after; cbn.
  replace (M.regs st c =? 0) with false by (symmetry; apply Z.eqb_neq; exact N). reflexivity.
Qed.

Lemma body_nf_exec_div : semax_body Vprog Gprog2 f_nf_exec_div exec_div_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P F]]].
  pose proof (running_next p l st H Hr) as Hn.
  pose proof (reg_range st b W) as Hb.
  pose proof (reg_range st c W) as Hc.
  unfold state_rep, state_vals.
  forward.
  forward.
  read_reg st b.
  read_reg st c.
  forward_if.
  - assert (Zc : M.regs st c = 0) by (apply repr64_zero; assumption).
    forward.
    forward.
    entailer!.
    rewrite (after_div_zero p st i a b c) by (try assumption; intuition congruence).
    unfold state_rep, state_vals, S.with_stat. cbn [M.regs M.pc M.fuel M.stat fst snd].
    rewrite R. cbn [halt_code status_code]. apply derives_refl.
  - assert (Nc : M.regs st c <> 0)
      by (intro Z0; match goal with Hx : Int64.repr (M.regs st c) <> _ |- _ =>
            apply Hx; rewrite Z0; reflexivity end).
    assert (Hy : Int64.repr (M.regs st c) <> Int64.zero)
      by (intro Ez; apply Nc; apply repr64_zero; assumption).
    match goal with Hd : (_ /\ _) \/ (_ /\ _) |- _ => destruct Hd as [[-> ->] | [-> ->]] end.
    + forward_if (PROP ()
        LOCAL (temp _next (Vlong (Int64.add (Int64.repr (M.pc st)) (Int64.repr (Int.signed (Int.repr 1)))));
               temp _p pp; temp _s s)
        SEP (data_at sh t_prog (prog_vals p l) pp;
             data_at Tsh t_state
               (upd_Znth a (regs_vals (M.regs st)) (Vlong (Int64.repr (M.regs st b / M.regs st c))),
                (Vlong (Int64.repr (M.pc st)),
                 (Vlong (Int64.repr (M.fuel st)),
                  (Vlong (Int64.repr (halt_code (M.stat st))),
                   Vint (Int.repr (status_code (M.stat st))))))) s)).
      * forward. rewrite divu64 by assumption. entailer!.
      * exfalso. lia.
      * finish_write pp sh p l s st a (M.regs st b / M.regs st c) (M.pc st + 1).
        rewrite goto_with_regs, after_div_nonzero by assumption. cancel.
    + forward_if (PROP ()
        LOCAL (temp _next (Vlong (Int64.add (Int64.repr (M.pc st)) (Int64.repr (Int.signed (Int.repr 1)))));
               temp _p pp; temp _s s)
        SEP (data_at sh t_prog (prog_vals p l) pp;
             data_at Tsh t_state
               (upd_Znth a (regs_vals (M.regs st)) (Vlong (Int64.repr (M.regs st b mod M.regs st c))),
                (Vlong (Int64.repr (M.pc st)),
                 (Vlong (Int64.repr (M.fuel st)),
                  (Vlong (Int64.repr (halt_code (M.stat st))),
                   Vint (Int.repr (status_code (M.stat st))))))) s)).
      * exfalso. lia.
      * forward. rewrite modu64 by assumption. entailer!.
      * finish_write pp sh p l s st a (M.regs st b mod M.regs st c) (M.pc st + 1).
        rewrite goto_with_regs, after_rem_nonzero by assumption. cancel.
Qed.
