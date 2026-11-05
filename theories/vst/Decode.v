(* The decoder: nf_canonical accepts exactly what decode in Machine.v accepts. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Simple.

Definition is_reg_spec :=
  DECLARE _nf_is_reg
  WITH r : Z
  PRE [ tuchar ]
    PROP (0 <= r <= Byte.max_unsigned)
    PARAMS (Vint (Int.repr r))
    SEP ()
  POST [ tint ]
    PROP ()
    RETURN (Vint (if M.is_reg r then Int.one else Int.zero))
    SEP ().

Definition is_zero_spec :=
  DECLARE _nf_is_zero
  WITH x : Z
  PRE [ tuint ]
    PROP (0 <= x <= Int.max_unsigned)
    PARAMS (Vint (Int.repr x))
    SEP ()
  POST [ tint ]
    PROP ()
    RETURN (Vint (if M.is_zero x then Int.one else Int.zero))
    SEP ().

Definition shape_a_spec :=
  DECLARE _nf_shape_a
  WITH a : Z, b : Z, c : Z, imm : Z
  PRE [ tuchar, tuchar, tuchar, tuint ]
    PROP (0 <= a <= Byte.max_unsigned; 0 <= b <= Byte.max_unsigned; 0 <= c <= Byte.max_unsigned; 0 <= imm <= Int.max_unsigned)
    PARAMS (Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c); Vint (Int.repr imm))
    SEP ()
  POST [ tint ]
    PROP ()
    RETURN (Vint (if (andb (andb (andb (M.is_reg a) (M.is_zero b)) (M.is_zero c)) (M.is_zero imm)) then Int.one else Int.zero))
    SEP ().

Definition shape_a_imm_spec :=
  DECLARE _nf_shape_a_imm
  WITH a : Z, b : Z, c : Z
  PRE [ tuchar, tuchar, tuchar ]
    PROP (0 <= a <= Byte.max_unsigned; 0 <= b <= Byte.max_unsigned; 0 <= c <= Byte.max_unsigned)
    PARAMS (Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c))
    SEP ()
  POST [ tint ]
    PROP ()
    RETURN (Vint (if (andb (andb (M.is_reg a) (M.is_zero b)) (M.is_zero c)) then Int.one else Int.zero))
    SEP ().

Definition shape_ab_spec :=
  DECLARE _nf_shape_ab
  WITH a : Z, b : Z, c : Z, imm : Z
  PRE [ tuchar, tuchar, tuchar, tuint ]
    PROP (0 <= a <= Byte.max_unsigned; 0 <= b <= Byte.max_unsigned; 0 <= c <= Byte.max_unsigned; 0 <= imm <= Int.max_unsigned)
    PARAMS (Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c); Vint (Int.repr imm))
    SEP ()
  POST [ tint ]
    PROP ()
    RETURN (Vint (if (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)) then Int.one else Int.zero))
    SEP ().

Definition shape_abc_spec :=
  DECLARE _nf_shape_abc
  WITH a : Z, b : Z, c : Z, imm : Z
  PRE [ tuchar, tuchar, tuchar, tuint ]
    PROP (0 <= a <= Byte.max_unsigned; 0 <= b <= Byte.max_unsigned; 0 <= c <= Byte.max_unsigned; 0 <= imm <= Int.max_unsigned)
    PARAMS (Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c); Vint (Int.repr imm))
    SEP ()
  POST [ tint ]
    PROP ()
    RETURN (Vint (if (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)) then Int.one else Int.zero))
    SEP ().

Definition shape_ab_imm_spec :=
  DECLARE _nf_shape_ab_imm
  WITH a : Z, b : Z, c : Z
  PRE [ tuchar, tuchar, tuchar ]
    PROP (0 <= a <= Byte.max_unsigned; 0 <= b <= Byte.max_unsigned; 0 <= c <= Byte.max_unsigned)
    PARAMS (Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c))
    SEP ()
  POST [ tint ]
    PROP ()
    RETURN (Vint (if (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) then Int.one else Int.zero))
    SEP ().

Definition shape_imm_spec :=
  DECLARE _nf_shape_imm
  WITH a : Z, b : Z, c : Z
  PRE [ tuchar, tuchar, tuchar ]
    PROP (0 <= a <= Byte.max_unsigned; 0 <= b <= Byte.max_unsigned; 0 <= c <= Byte.max_unsigned)
    PARAMS (Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c))
    SEP ()
  POST [ tint ]
    PROP ()
    RETURN (Vint (if (andb (andb (M.is_zero a) (M.is_zero b)) (M.is_zero c)) then Int.one else Int.zero))
    SEP ().

Definition canonical_ok (op a b c imm : Z) : bool :=
  match M.decode op a b c imm with Some _ => true | None => false end.

Definition canonical_spec :=
  DECLARE _nf_canonical
  WITH op : Z, a : Z, b : Z, c : Z, imm : Z
  PRE [ tuchar, tuchar, tuchar, tuchar, tuint ]
    PROP (0 <= op <= Byte.max_unsigned; 0 <= a <= Byte.max_unsigned; 0 <= b <= Byte.max_unsigned;
          0 <= c <= Byte.max_unsigned; 0 <= imm <= Int.max_unsigned)
    PARAMS (Vint (Int.repr op); Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c); Vint (Int.repr imm))
    SEP ()
  POST [ tint ]
    PROP ()
    RETURN (Vint (if canonical_ok op a b c imm then Int.one else Int.zero))
    SEP ().

Definition Gprog4 : funspecs := ltac:(with_library prog [is_reg_spec; is_zero_spec; shape_a_spec; shape_a_imm_spec; shape_ab_spec; shape_abc_spec; shape_ab_imm_spec; shape_imm_spec; canonical_spec]).

Lemma body_nf_is_reg : semax_body Vprog Gprog4 f_nf_is_reg is_reg_spec.
Proof.
  start_function.
  forward.
  entailer!.
  unfold M.is_reg, Int.lt.
  rewrite !Int.signed_repr by rep_lia.
  destruct (zlt r 16) as [L|L].
  - replace (andb (0 <=? r) (r <? 16)) with true
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    reflexivity.
  - replace (andb (0 <=? r) (r <? 16)) with false
      by (symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    reflexivity.
Qed.

Lemma body_nf_is_zero : semax_body Vprog Gprog4 f_nf_is_zero is_zero_spec.
Proof.
  start_function.
  forward.
  entailer!.
  unfold M.is_zero, Int.eq.
  rewrite !Int.unsigned_repr by rep_lia.
  destruct (zeq x 0) as [->|N]; [reflexivity|].
  replace (x =? 0) with false by (symmetry; apply Z.eqb_neq; exact N). reflexivity.
Qed.

Lemma body_nf_shape_a : semax_body Vprog Gprog4 f_nf_shape_a shape_a_spec.
Proof.
  start_function.
  forward_call (a).
  destruct (M.is_reg a) eqn:E0.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (b).
  destruct (M.is_zero b) eqn:E1.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (c).
  destruct (M.is_zero c) eqn:E2.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (imm).
  forward.
Qed.

Lemma body_nf_shape_a_imm : semax_body Vprog Gprog4 f_nf_shape_a_imm shape_a_imm_spec.
Proof.
  start_function.
  forward_call (a).
  destruct (M.is_reg a) eqn:E0.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (b).
  destruct (M.is_zero b) eqn:E1.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (c).
  forward.
Qed.

Lemma body_nf_shape_ab : semax_body Vprog Gprog4 f_nf_shape_ab shape_ab_spec.
Proof.
  start_function.
  forward_call (a).
  destruct (M.is_reg a) eqn:E0.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (b).
  destruct (M.is_reg b) eqn:E1.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (c).
  destruct (M.is_zero c) eqn:E2.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (imm).
  forward.
Qed.

Lemma body_nf_shape_abc : semax_body Vprog Gprog4 f_nf_shape_abc shape_abc_spec.
Proof.
  start_function.
  forward_call (a).
  destruct (M.is_reg a) eqn:E0.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (b).
  destruct (M.is_reg b) eqn:E1.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (c).
  destruct (M.is_reg c) eqn:E2.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (imm).
  forward.
Qed.

Lemma body_nf_shape_ab_imm : semax_body Vprog Gprog4 f_nf_shape_ab_imm shape_ab_imm_spec.
Proof.
  start_function.
  forward_call (a).
  destruct (M.is_reg a) eqn:E0.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (b).
  destruct (M.is_reg b) eqn:E1.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (c).
  forward.
Qed.

Lemma body_nf_shape_imm : semax_body Vprog Gprog4 f_nf_shape_imm shape_imm_spec.
Proof.
  start_function.
  forward_call (a).
  destruct (M.is_zero a) eqn:E0.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (b).
  destruct (M.is_zero b) eqn:E1.
  2: { forward_if; [ | contradiction ]. forward. }
  forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
  forward_call (c).
  forward.
Qed.

Lemma canon_1 : forall a b c imm, canonical_ok 1 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_zero b)) (M.is_zero c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_zero b)) (M.is_zero c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_51 : forall a b c imm, canonical_ok 51 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_zero b)) (M.is_zero c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_zero b)) (M.is_zero c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_2 : forall a b c imm, canonical_ok 2 a b c imm = (andb (andb (M.is_reg a) (M.is_zero b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_reg a) (M.is_zero b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_49 : forall a b c imm, canonical_ok 49 a b c imm = (andb (andb (M.is_reg a) (M.is_zero b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_reg a) (M.is_zero b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_50 : forall a b c imm, canonical_ok 50 a b c imm = (andb (andb (M.is_reg a) (M.is_zero b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_reg a) (M.is_zero b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_3 : forall a b c imm, canonical_ok 3 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_16 : forall a b c imm, canonical_ok 16 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_17 : forall a b c imm, canonical_ok 17 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_18 : forall a b c imm, canonical_ok 18 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_19 : forall a b c imm, canonical_ok 19 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_20 : forall a b c imm, canonical_ok 20 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_21 : forall a b c imm, canonical_ok 21 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_22 : forall a b c imm, canonical_ok 22 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_23 : forall a b c imm, canonical_ok 23 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_24 : forall a b c imm, canonical_ok 24 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_25 : forall a b c imm, canonical_ok 25 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_26 : forall a b c imm, canonical_ok 26 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_27 : forall a b c imm, canonical_ok 27 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_32 : forall a b c imm, canonical_ok 32 a b c imm = (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_33 : forall a b c imm, canonical_ok 33 a b c imm = (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_34 : forall a b c imm, canonical_ok 34 a b c imm = (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_35 : forall a b c imm, canonical_ok 35 a b c imm = (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_48 : forall a b c imm, canonical_ok 48 a b c imm = (andb (andb (M.is_zero a) (M.is_zero b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_zero a) (M.is_zero b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_64 : forall a b c imm, canonical_ok 64 a b c imm = (andb (andb (M.is_zero a) (M.is_zero b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_zero a) (M.is_zero b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_65 : forall a b c imm, canonical_ok 65 a b c imm = (andb (andb (M.is_zero a) (M.is_zero b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_zero a) (M.is_zero b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_4 : forall a b c imm, canonical_ok 4 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_5 : forall a b c imm, canonical_ok 5 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_6 : forall a b c imm, canonical_ok 6 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_7 : forall a b c imm, canonical_ok 7 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_28 : forall a b c imm, canonical_ok 28 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_29 : forall a b c imm, canonical_ok 29 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_80 : forall a b c imm, canonical_ok 80 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_81 : forall a b c imm, canonical_ok 81 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_82 : forall a b c imm, canonical_ok 82 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_83 : forall a b c imm, canonical_ok 83 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_30 : forall a b c imm, canonical_ok 30 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_31 : forall a b c imm, canonical_ok 31 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_36 : forall a b c imm, canonical_ok 36 a b c imm = (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_37 : forall a b c imm, canonical_ok 37 a b c imm = (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_38 : forall a b c imm, canonical_ok 38 a b c imm = (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_39 : forall a b c imm, canonical_ok 39 a b c imm = (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)); reflexivity.
Qed.

Lemma canon_96 : forall a b c imm, canonical_ok 96 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_97 : forall a b c imm, canonical_ok 97 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_98 : forall a b c imm, canonical_ok 98 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_99 : forall a b c imm, canonical_ok 99 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_100 : forall a b c imm, canonical_ok 100 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_101 : forall a b c imm, canonical_ok 101 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_102 : forall a b c imm, canonical_ok 102 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_reg c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_104 : forall a b c imm, canonical_ok 104 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_105 : forall a b c imm, canonical_ok 105 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_106 : forall a b c imm, canonical_ok 106 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_107 : forall a b c imm, canonical_ok 107 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_108 : forall a b c imm, canonical_ok 108 a b c imm = (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)).
Proof.
  intros. unfold canonical_ok, M.decode, M.regs3.
  cbn -[M.is_reg M.is_zero andb].
  destruct (andb (andb (andb (M.is_reg a) (M.is_reg b)) (M.is_zero c)) (M.is_zero imm)); reflexivity.
Qed.

Lemma canon_other : forall op a b c imm,
  ~ In op [1; 51; 2; 49; 50; 3; 4; 5; 6; 7; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 28; 29; 80; 81; 82; 83; 26; 27; 30; 31; 32; 33; 34; 35; 36; 37; 38; 39; 48; 64; 65; 96; 97; 98; 99; 100; 101; 102; 104; 105; 106; 107; 108] ->
  canonical_ok op a b c imm = false.
Proof.
  intros op a b c imm N. unfold canonical_ok, M.decode, M.alu_of_opcode.
  repeat match goal with
  | |- context [if ?x =? ?y then _ else _] =>
      destruct (Z.eqb_spec x y); [ exfalso; apply N; subst; simpl; tauto | ]
  end.
  reflexivity.
Qed.

Ltac to_call args :=
  first [ forward_call args | (forward; to_call args) ].

(* A switch leaves op <> k behind for every label it has passed, and Floyd's automation
   takes time exponential in how many it is holding. *)
Ltac clear_ne :=
  repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => clear H end.

Lemma body_nf_canonical : semax_body Vprog Gprog4 f_nf_canonical canonical_spec.
Proof.
  start_function.
  forward_if.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_1. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_51. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_2. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_49. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_50. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_3. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_4. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_5. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_6. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_7. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_16. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_17. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_18. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_19. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_20. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_21. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_22. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_23. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_24. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_25. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_28. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_29. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_80. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_81. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_82. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_83. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_26. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_27. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_30. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_31. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_32. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_33. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_34. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_35. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_36. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_37. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_38. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_39. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_48. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_64. entailer!.
  - clear_ne. to_call (a, b, c). forward. rewrite canon_65. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_96. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_97. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_98. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_99. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_100. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_101. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_102. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_104. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_105. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_106. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_107. entailer!.
  - clear_ne. to_call (a, b, c, imm). forward. rewrite canon_108. entailer!.
  - assert (E : canonical_ok op a b c imm = false).
    { apply canon_other. intro Hin. simpl in Hin.
      repeat (destruct Hin as [<- | Hin]; [ congruence | ]).
      exact Hin. }
    clear_ne.
    forward.
    rewrite E. entailer!.
Qed.

Definition cost_spec :=
  DECLARE _nf_cost
  WITH op : Z
  PRE [ tuchar ]
    PROP (0 <= op <= Byte.max_unsigned)
    PARAMS (Vint (Int.repr op))
    SEP ()
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (M.opcode_cost op)))
    SEP ().

Definition Gprog_cost : funspecs := ltac:(with_library prog [cost_spec]).

Lemma body_nf_cost : semax_body Vprog Gprog_cost f_nf_cost cost_spec.
Proof. start_function. forward. Qed.
