(* The ALU, and division. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Simple.
Import NanoFahr.Machine (Prog, State).

Definition mulhu_spec :=
  DECLARE _nf_mulhu
  WITH x : Z, y : Z
  PRE [ tulong, tulong ]
    PROP (0 <= x < two64; 0 <= y < two64)
    PARAMS (Vlong (Int64.repr x); Vlong (Int64.repr y))
    SEP ()
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (x * y / 2 ^ 64)))
    SEP ().

Definition ov_range (s : Z) : Z := if orb (s <? - 2 ^ 63) (2 ^ 63 <=? s) then 1 else 0.

Definition ovadd_spec :=
  DECLARE _nf_ovadd
  WITH x : Z, y : Z
  PRE [ tulong, tulong ]
    PROP (0 <= x < two64; 0 <= y < two64)
    PARAMS (Vlong (Int64.repr x); Vlong (Int64.repr y))
    SEP ()
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (ov_range (S.to_signed x + S.to_signed y))))
    SEP ().

Definition ovsub_spec :=
  DECLARE _nf_ovsub
  WITH x : Z, y : Z
  PRE [ tulong, tulong ]
    PROP (0 <= x < two64; 0 <= y < two64)
    PARAMS (Vlong (Int64.repr x); Vlong (Int64.repr y))
    SEP ()
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (ov_range (S.to_signed x - S.to_signed y))))
    SEP ().

Definition mulhs_spec :=
  DECLARE _nf_mulhs
  WITH x : Z, y : Z
  PRE [ tulong, tulong ]
    PROP (0 <= x < two64; 0 <= y < two64)
    PARAMS (Vlong (Int64.repr x); Vlong (Int64.repr y))
    SEP ()
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (S.to_signed x * S.to_signed y / 2 ^ 64)))
    SEP ().

Definition cadd_spec :=
  DECLARE _nf_cadd
  WITH x : Z, y : Z
  PRE [ tulong, tulong ]
    PROP (0 <= x < two64; 0 <= y < two64)
    PARAMS (Vlong (Int64.repr x); Vlong (Int64.repr y))
    SEP ()
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (S.alu_eval M.Cadd x y)))
    SEP ().

Definition csub_spec :=
  DECLARE _nf_csub
  WITH x : Z, y : Z
  PRE [ tulong, tulong ]
    PROP (0 <= x < two64; 0 <= y < two64)
    PARAMS (Vlong (Int64.repr x); Vlong (Int64.repr y))
    SEP ()
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (S.alu_eval M.Csub x y)))
    SEP ().

Definition cmul_spec :=
  DECLARE _nf_cmul
  WITH x : Z, y : Z
  PRE [ tulong, tulong ]
    PROP (0 <= x < two64; 0 <= y < two64)
    PARAMS (Vlong (Int64.repr x); Vlong (Int64.repr y))
    SEP ()
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (S.alu_eval M.Cmul x y)))
    SEP ().

Definition ext_opcode (f : M.ext) : Z :=
  match f with M.Sext8 => 4 | M.Sext16 => 5 | M.Sext32 => 6 | M.Zext32 => 7 end.

Definition ext_spec :=
  DECLARE _nf_ext
  WITH f : M.ext, x : Z
  PRE [ tuchar, tulong ]
    PROP (0 <= x < two64)
    PARAMS (Vint (Int.repr (ext_opcode f)); Vlong (Int64.repr x))
    SEP ()
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (S.ext_eval f x)))
    SEP ().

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

Definition exec_ext_spec :=
  DECLARE _nf_exec_ext
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State,
       f : M.ext, a : Z, b : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuchar ]
    PROP (readable_share sh; prog_ok p l; running_ok p st; 0 <= a < 16; 0 <= b < 16)
    PARAMS (pp; s; Vint (Int.repr (ext_opcode f)); Vint (Int.repr a); Vint (Int.repr b))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st (M.Ext f a b))).

(* What each division opcode computes, on registers read as unsigned words. *)
Definition div_eval (op x y : Z) : Z :=
  if op =? 26 then x / y
  else if op =? 27 then x mod y
  else if op =? 30 then Z.quot (S.to_signed x) (S.to_signed y)
  else Z.rem (S.to_signed x) (S.to_signed y).

Definition div_eval_spec :=
  DECLARE _nf_div_eval
  WITH op : Z, x : Z, y : Z
  PRE [ tuchar, tulong, tulong ]
    PROP (op = 26 \/ op = 27 \/ op = 30 \/ op = 31; 0 <= x < two64; 0 < y < two64)
    PARAMS (Vint (Int.repr op); Vlong (Int64.repr x); Vlong (Int64.repr y))
    SEP ()
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (div_eval op x y)))
    SEP ().

(* op is 26 for divu, 27 for remu, 30 for divs and 31 for rems. *)
Definition exec_div_spec :=
  DECLARE _nf_exec_div
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State,
       op : Z, i : M.instr, a : Z, b : Z, c : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuchar, tuchar ]
    PROP (readable_share sh; prog_ok p l; running_ok p st;
          0 <= a < 16; 0 <= b < 16; 0 <= c < 16;
          (op = 26 /\ i = M.Divu a b c) \/ (op = 27 /\ i = M.Remu a b c) \/
          (op = 30 /\ i = M.Divs a b c) \/ (op = 31 /\ i = M.Rems a b c))
    PARAMS (pp; s; Vint (Int.repr op); Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st i)).

Definition Gprog2 : funspecs :=
  ltac:(with_library prog [mulhu_spec; ovadd_spec; ovsub_spec; mulhs_spec; cadd_spec; csub_spec; cmul_spec; ext_spec; alu_spec; div_eval_spec; goto_spec;
                           exec_ext_spec; exec_alu_spec; exec_div_spec]).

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

Lemma signed64 : forall x, 0 <= x < two64 -> Int64.signed (Int64.repr x) = S.to_signed x.
Proof.
  intros x Hx. unfold Int64.signed, S.to_signed. rewrite unsigned64 by assumption.
  change Int64.half_modulus with (2 ^ 63). change Int64.modulus with (2 ^ 64).
  destruct (zlt x (2 ^ 63)) as [L|L]; destruct (Z.ltb_spec x (2 ^ 63)); try lia; reflexivity.
Qed.

Lemma lt64 : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.lt (Int64.repr x) (Int64.repr y) = (S.to_signed x <? S.to_signed y).
Proof.
  intros. unfold Int64.lt. rewrite !signed64 by assumption.
  destruct (zlt (S.to_signed x) (S.to_signed y)); symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Lemma shr64 : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.shr (Int64.repr x) (Int64.repr (Z.land y 63)) = Int64.repr (Z.shiftr (S.to_signed x) (y mod 64)).
Proof.
  intros. unfold Int64.shr. rewrite signed64 by assumption.
  rewrite unsigned64 by (apply shift_amount). rewrite mask63. reflexivity.
Qed.

Lemma mulhu_math : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  x / 2 ^ 32 * (y / 2 ^ 32) + x mod 2 ^ 32 * (y / 2 ^ 32) / 2 ^ 32 + x / 2 ^ 32 * (y mod 2 ^ 32) / 2 ^ 32
    + (x mod 2 ^ 32 * (y mod 2 ^ 32) / 2 ^ 32 + (x mod 2 ^ 32 * (y / 2 ^ 32)) mod 2 ^ 32
       + (x / 2 ^ 32 * (y mod 2 ^ 32)) mod 2 ^ 32) / 2 ^ 32
  = x * y / 2 ^ 64.
Proof.
  intros x y Hx Hy.
  change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616.
  pose proof (Z.div_mod x 4294967296 ltac:(lia)) as Ex.
  pose proof (Z.div_mod y 4294967296 ltac:(lia)) as Ey.
  set (x1 := x / 4294967296) in *. set (x0 := x mod 4294967296) in *.
  set (y1 := y / 4294967296) in *. set (y0 := y mod 4294967296) in *.
  pose proof (Z.div_mod (x0 * y0) 4294967296 ltac:(lia)) as E00.
  pose proof (Z.div_mod (x0 * y1) 4294967296 ltac:(lia)) as E01.
  pose proof (Z.div_mod (x1 * y0) 4294967296 ltac:(lia)) as E10.
  pose proof (Z.mod_pos_bound (x0 * y0) 4294967296 ltac:(lia)) as R00.
  set (c := x0 * y0 / 4294967296) in *. set (c' := (x0 * y0) mod 4294967296) in *.
  set (a := x0 * y1 / 4294967296) in *. set (a' := (x0 * y1) mod 4294967296) in *.
  set (b := x1 * y0 / 4294967296) in *. set (b' := (x1 * y0) mod 4294967296) in *.
  pose proof (Z.div_mod (c + a' + b') 4294967296 ltac:(lia)) as Em.
  pose proof (Z.mod_pos_bound (c + a' + b') 4294967296 ltac:(lia)) as Rm.
  set (d := (c + a' + b') / 4294967296) in *. set (d' := (c + a' + b') mod 4294967296) in *.
  apply Z.div_unique with (r := 4294967296 * d' + c').
  - left. lia.
  - assert (P : x * y = 18446744073709551616 * (x1 * y1) + 4294967296 * (x0 * y1 + x1 * y0) + x0 * y0).
    { rewrite Ex at 1. rewrite Ey at 1. ring. }
    rewrite P. lia.
Qed.

Lemma shru32 : forall a, 0 <= a < two64 ->
  Int64.shru (Int64.repr a) (Int64.repr 32) = Int64.repr (a / 2 ^ 32).
Proof.
  intros a Ha. unfold Int64.shru. rewrite unsigned64 by assumption.
  rewrite unsigned64 by (unfold two64; lia). rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma land_low : forall x k, 0 <= k -> Z.land x (2 ^ k - 1) = x mod 2 ^ k.
Proof. intros x k Hk. change (2 ^ k - 1) with (Z.pred (2 ^ k)). rewrite <- Z.ones_equiv. apply Z.land_ones. lia. Qed.

Lemma and64 : forall a k m, 0 <= a < two64 -> 0 <= k <= 64 -> m = 2 ^ k - 1 ->
  Int64.and (Int64.repr a) (Int64.repr m) = Int64.repr (a mod 2 ^ k).
Proof.
  intros a k m Ha Hk ->. unfold Int64.and. rewrite unsigned64 by assumption.
  assert (0 < 2 ^ k <= 2 ^ 64) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
  rewrite unsigned64 by (unfold two64; change (2 ^ 64) with 18446744073709551616 in *; lia).
  rewrite land_low by lia. reflexivity.
Qed.

Lemma low32_range : forall x, 0 <= x mod 2 ^ 32 < 2 ^ 32.
Proof. intro. apply Z.mod_pos_bound. lia. Qed.

Lemma high32_range : forall x, 0 <= x < two64 -> 0 <= x / 2 ^ 32 < 2 ^ 32.
Proof.
  intros x Hx. split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. unfold two64 in Hx. change (2 ^ 32 * 2 ^ 32) with 18446744073709551616. lia.
Qed.

Lemma limb_product : forall a b, 0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 -> 0 <= a * b < two64.
Proof. intros a b A B. change (2 ^ 32) with 4294967296 in *. unfold two64. nia. Qed.

Lemma body_nf_mulhu : semax_body Vprog Gprog2 f_nf_mulhu mulhu_spec.
Proof.
  start_function.
  forward. forward. forward. forward. forward. forward. forward. forward. forward. forward.
  entailer!.
  pose proof (low32_range x) as X0. pose proof (low32_range y) as Y0.
  pose proof (high32_range x H) as X1. pose proof (high32_range y H0) as Y1.
  assert (Lx : Z.land x 4294967295 = x mod 2 ^ 32) by (apply land_low with (k := 32); lia).
  assert (Ly : Z.land y 4294967295 = y mod 2 ^ 32) by (apply land_low with (k := 32); lia).
  rewrite Lx, Ly, !shru32 by assumption.
  rewrite !mul64_repr.
  rewrite !shru32 by (apply limb_product; assumption).
  rewrite !and64 with (k := 32) by (first [apply limb_product; assumption | lia | reflexivity]).
  rewrite !add64_repr.
  assert (Rm : 0 <= x mod 2 ^ 32 * (y mod 2 ^ 32) / 2 ^ 32 + (x mod 2 ^ 32 * (y / 2 ^ 32)) mod 2 ^ 32
                + (x / 2 ^ 32 * (y mod 2 ^ 32)) mod 2 ^ 32 < two64).
  { pose proof (limb_product _ _ X0 Y0) as P.
    pose proof (Z.mod_pos_bound (x mod 2 ^ 32 * (y / 2 ^ 32)) (2 ^ 32) ltac:(lia)).
    pose proof (Z.mod_pos_bound (x / 2 ^ 32 * (y mod 2 ^ 32)) (2 ^ 32) ltac:(lia)).
    assert (0 <= x mod 2 ^ 32 * (y mod 2 ^ 32) / 2 ^ 32 < 2 ^ 32).
    { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|].
      unfold two64 in P. change (2 ^ 32 * 2 ^ 32) with 18446744073709551616. lia. }
    change (2 ^ 32) with 4294967296 in *. unfold two64. lia. }
  rewrite shru32 by exact Rm.
  rewrite !add64_repr.
  rewrite mulhu_math by assumption. reflexivity.
Qed.

Lemma sext_low_cases : forall n x, 0 <= n - 1 ->
  S.sext_low n x = if x mod 2 ^ n <? 2 ^ (n - 1) then x mod 2 ^ n else x mod 2 ^ n - 2 ^ n.
Proof. reflexivity. Qed.

Lemma byte_low : forall x k, 0 <= k <= 64 -> 0 <= x mod 2 ^ k < two64.
Proof.
  intros x k Hk.
  assert (L : 2 ^ k <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
  assert (P : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  pose proof (Z.mod_pos_bound x (2 ^ k) P). unfold two64. change (2 ^ 64) with 18446744073709551616 in L. lia.
Qed.

Ltac ext_case x n top :=
  forward;
  rewrite and64 with (k := n) by (first [assumption | lia | reflexivity]);
  assert (Hv : 0 <= x mod 2 ^ n < two64) by (apply byte_low; lia);
  forward_if;
  [ forward; entailer!; cbn [S.ext_eval]; rewrite sext_low_cases by lia;
    match goal with H : Int64.ltu _ _ = _ |- _ => rewrite ltu64 in H by (first [exact Hv | unfold two64; lia]) end;
    change (2 ^ (n - 1)) with top;
    match goal with H : _ <? top = ?v |- _ => let E := fresh in assert (E : x mod 2 ^ n <? top = v) by exact H; rewrite E end;
    reflexivity
  | forward; entailer!; cbn [S.ext_eval]; rewrite sext_low_cases by lia;
    match goal with H : Int64.ltu _ _ = _ |- _ => rewrite ltu64 in H by (first [exact Hv | unfold two64; lia]) end;
    change (2 ^ (n - 1)) with top;
    match goal with H : _ <? top = ?v |- _ => let E := fresh in assert (E : x mod 2 ^ n <? top = v) by exact H; rewrite E end;
    reflexivity ].

Lemma top_bit : forall a, 0 <= a < two64 -> a / 2 ^ 63 = if a <? 2 ^ 63 then 0 else 1.
Proof.
  intros a H. unfold two64 in H. destruct (Z.ltb_spec a (2 ^ 63)).
  - apply Z.div_small. lia.
  - symmetry. apply (Z.div_unique_pos a (2 ^ 63) 1 (a - 2 ^ 63)); lia.
Qed.

Lemma ovadd_math : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Z.shiftr (Z.land (Z.lxor x ((x + y) mod 2 ^ 64)) (Z.lxor y ((x + y) mod 2 ^ 64))) 63
  = ov_range (S.to_signed x + S.to_signed y).
Proof.
  intros x y Hx Hy.
  set (r := (x + y) mod 2 ^ 64).
  assert (Hr : 0 <= r < two64) by (unfold r, two64; apply Z.mod_pos_bound; lia).
  rewrite Z.shiftr_land, !Z.shiftr_lxor, !Z.shiftr_div_pow2 by lia.
  rewrite (top_bit x Hx), (top_bit y Hy), (top_bit r Hr).
  assert (Er : r = x + y \/ r = x + y - 2 ^ 64).
  { unfold r. destruct (Z.ltb_spec (x + y) (2 ^ 64)).
    - left. apply Z.mod_small. unfold two64 in *. lia.
    - right. replace (x + y) with (x + y - 2 ^ 64 + 1 * 2 ^ 64) at 1 by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. unfold two64 in *. lia. }
  unfold ov_range, S.to_signed, two64 in *.
  destruct (Z.ltb_spec x (2 ^ 63)); destruct (Z.ltb_spec y (2 ^ 63)); destruct (Z.ltb_spec r (2 ^ 63));
    match goal with
    | |- context [?s <? - 2 ^ 63] => destruct (Z.ltb_spec s (- 2 ^ 63))
    end;
    match goal with
    | |- context [2 ^ 63 <=? ?s] => destruct (Z.leb_spec (2 ^ 63) s)
    end;
    first [ reflexivity | exfalso; lia ].
Qed.

Lemma log2_word : forall a, 0 <= a < two64 -> Z.log2 a < 64.
Proof.
  intros a H. destruct (Z.eq_dec a 0) as [->|N]; [reflexivity|].
  apply Z.log2_lt_pow2; unfold two64 in H; lia.
Qed.

Lemma lxor_word : forall a b, 0 <= a < two64 -> 0 <= b < two64 -> 0 <= Z.lxor a b < two64.
Proof.
  intros a b Ha Hb.
  assert (N : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
  split; [exact N|].
  destruct (Z.eq_dec (Z.lxor a b) 0) as [E|E]; [rewrite E; unfold two64; lia|].
  change two64 with (2 ^ 64). apply Z.log2_lt_pow2; [lia|].
  pose proof (Z.log2_lxor a b ltac:(lia) ltac:(lia)).
  pose proof (log2_word a Ha). pose proof (log2_word b Hb). lia.
Qed.

Lemma land_word : forall a b, 0 <= a < two64 -> 0 <= b < two64 -> 0 <= Z.land a b < two64.
Proof.
  intros a b Ha Hb.
  assert (N : 0 <= Z.land a b) by (apply Z.land_nonneg; lia).
  split; [exact N|].
  destruct (Z.eq_dec (Z.land a b) 0) as [E|E]; [rewrite E; unfold two64; lia|].
  change two64 with (2 ^ 64). apply Z.log2_lt_pow2; [lia|].
  pose proof (Z.log2_land a b ltac:(lia) ltac:(lia)).
  pose proof (log2_word a Ha). lia.
Qed.

Lemma ovadd_word : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.shru
    (Int64.and (Int64.xor (Int64.repr x) (Int64.repr (x + y)))
               (Int64.xor (Int64.repr y) (Int64.repr (x + y))))
    (Int64.repr 63) = Int64.repr (ov_range (S.to_signed x + S.to_signed y)).
Proof.
  intros x y Hx Hy.
  rewrite <- ovadd_math by assumption.
  rewrite <- (repr_wrap (x + y)). unfold M.wrap, M.word_mod.
  set (r := (x + y) mod 2 ^ 64).
  assert (Hr : 0 <= r < two64) by (unfold r, two64; apply Z.mod_pos_bound; lia).
  rewrite !xor64 by assumption.
  pose proof (lxor_word x r Hx Hr) as A. pose proof (lxor_word y r Hy Hr) as B.
  pose proof (land_word _ _ A B) as C.
  unfold Int64.and, Int64.shru.
  rewrite (unsigned64 (Z.lxor x r) A), (unsigned64 (Z.lxor y r) B), (unsigned64 _ C).
  rewrite (unsigned64 63) by (unfold two64; lia).
  reflexivity.
Qed.

Lemma body_nf_ovadd : semax_body Vprog Gprog2 f_nf_ovadd ovadd_spec.
Proof.
  start_function.
  forward.
  forward.
  entailer!!.
  rewrite ovadd_word by assumption. reflexivity.
Qed.

Lemma ovsub_math : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Z.shiftr (Z.land (Z.lxor x y) (Z.lxor x ((x - y) mod 2 ^ 64))) 63
  = ov_range (S.to_signed x - S.to_signed y).
Proof.
  intros x y Hx Hy.
  set (r := (x - y) mod 2 ^ 64).
  assert (Hr : 0 <= r < two64) by (unfold r, two64; apply Z.mod_pos_bound; lia).
  rewrite Z.shiftr_land, !Z.shiftr_lxor, !Z.shiftr_div_pow2 by lia.
  rewrite (top_bit x Hx), (top_bit y Hy), (top_bit r Hr).
  assert (Er : r = x - y \/ r = x - y + 2 ^ 64).
  { unfold r. destruct (Z.leb_spec 0 (x - y)).
    - left. apply Z.mod_small. unfold two64 in *. lia.
    - right. replace (x - y) with (x - y + 2 ^ 64 + (-1) * 2 ^ 64) at 1 by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. unfold two64 in *. lia. }
  unfold ov_range, S.to_signed, two64 in *.
  destruct (Z.ltb_spec x (2 ^ 63)); destruct (Z.ltb_spec y (2 ^ 63)); destruct (Z.ltb_spec r (2 ^ 63));
    match goal with
    | |- context [?s <? - 2 ^ 63] => destruct (Z.ltb_spec s (- 2 ^ 63))
    end;
    match goal with
    | |- context [2 ^ 63 <=? ?s] => destruct (Z.leb_spec (2 ^ 63) s)
    end;
    first [ reflexivity | exfalso; lia ].
Qed.

Lemma ovsub_word : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.shru
    (Int64.and (Int64.xor (Int64.repr x) (Int64.repr y))
               (Int64.xor (Int64.repr x) (Int64.repr (x - y))))
    (Int64.repr 63) = Int64.repr (ov_range (S.to_signed x - S.to_signed y)).
Proof.
  intros x y Hx Hy.
  rewrite <- ovsub_math by assumption.
  rewrite <- (repr_wrap (x - y)). unfold M.wrap, M.word_mod.
  set (r := (x - y) mod 2 ^ 64).
  assert (Hr : 0 <= r < two64) by (unfold r, two64; apply Z.mod_pos_bound; lia).
  rewrite !xor64 by assumption.
  pose proof (lxor_word x y Hx Hy) as A. pose proof (lxor_word x r Hx Hr) as B.
  pose proof (land_word _ _ A B) as C.
  unfold Int64.and, Int64.shru.
  rewrite (unsigned64 (Z.lxor x y) A), (unsigned64 (Z.lxor x r) B), (unsigned64 _ C).
  rewrite (unsigned64 63) by (unfold two64; lia).
  reflexivity.
Qed.

Lemma body_nf_ovsub : semax_body Vprog Gprog2 f_nf_ovsub ovsub_spec.
Proof.
  start_function.
  forward.
  forward.
  entailer!!.
  rewrite ovsub_word by assumption. reflexivity.
Qed.

Lemma undefined_repr : Int64.repr (-9223372036854775808) = Int64.repr S.undefined_word.
Proof. apply Int64.eqm_samerepr. exists (-1). reflexivity. Qed.

Lemma undefined_word_range : 0 <= S.undefined_word < two64.
Proof. unfold S.undefined_word, two64. lia. Qed.

Lemma signed_range : forall x, 0 <= x < two64 -> - 2 ^ 63 <= S.to_signed x < 2 ^ 63.
Proof. intros x H. unfold S.to_signed, two64 in *. destruct (Z.ltb_spec x (2 ^ 63)); lia. Qed.

Lemma signed_add : forall x y, Int64.repr (S.to_signed x + S.to_signed y) = Int64.repr (x + y).
Proof.
  intros. apply Int64.eqm_samerepr. unfold S.to_signed.
  destruct (x <? 2 ^ 63); destruct (y <? 2 ^ 63);
    [ exists 0 | exists (-1) | exists (-1) | exists (-2) ]; change Int64.modulus with (2 ^ 64); lia.
Qed.

Lemma signed_sub : forall x y, Int64.repr (S.to_signed x - S.to_signed y) = Int64.repr (x - y).
Proof.
  intros. apply Int64.eqm_samerepr. unfold S.to_signed.
  destruct (x <? 2 ^ 63); destruct (y <? 2 ^ 63);
    [ exists 0 | exists 1 | exists (-1) | exists 0 ]; change Int64.modulus with (2 ^ 64); lia.
Qed.

Lemma signed_mul : forall x y, Int64.repr (S.to_signed x * S.to_signed y) = Int64.repr (x * y).
Proof.
  intros. apply Int64.eqm_samerepr. unfold S.to_signed.
  destruct (x <? 2 ^ 63); destruct (y <? 2 ^ 63);
    [ exists 0 | exists (- x) | exists (- y) | exists (2 ^ 64 - x - y) ];
    change Int64.modulus with (2 ^ 64); ring.
Qed.

Lemma eq_undefined : forall x, 0 <= x < two64 ->
  Int64.eq (Int64.repr x) (Int64.repr (-9223372036854775808)) = (x =? S.undefined_word).
Proof.
  intros x H. rewrite undefined_repr. apply eq64; [exact H | exact undefined_word_range].
Qed.

Lemma checked_left : forall y s, S.checked S.undefined_word y s = S.undefined_word.
Proof. intros. unfold S.checked. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma checked_right : forall x s, S.checked x S.undefined_word s = S.undefined_word.
Proof.
  intros. unfold S.checked. rewrite Z.eqb_refl, orb_true_r. reflexivity.
Qed.

Lemma checked_fits : forall x y s, x <> S.undefined_word -> y <> S.undefined_word ->
  - 2 ^ 63 <= s < 2 ^ 63 -> Int64.repr (S.checked x y s) = Int64.repr s.
Proof.
  intros x y s Nx Ny R. unfold S.checked.
  replace (x =? S.undefined_word) with false by (symmetry; apply Z.eqb_neq; exact Nx).
  replace (y =? S.undefined_word) with false by (symmetry; apply Z.eqb_neq; exact Ny).
  replace (2 ^ 63 <=? s) with false by (symmetry; apply Z.leb_gt; lia).
  cbn [orb]. destruct (Z.leb_spec s (- 2 ^ 63)); [|reflexivity].
  assert (E : s = - 2 ^ 63) by lia. subst s.
  apply Int64.eqm_samerepr. exists 1. reflexivity.
Qed.

Lemma checked_out : forall x y s, s < - 2 ^ 63 \/ 2 ^ 63 <= s -> S.checked x y s = S.undefined_word.
Proof.
  intros x y s R. unfold S.checked.
  destruct R as [R|R].
  - replace (s <=? - 2 ^ 63) with true by (symmetry; apply Z.leb_le; lia).
    rewrite orb_true_r, orb_true_l. reflexivity.
  - replace (2 ^ 63 <=? s) with true by (symmetry; apply Z.leb_le; lia).
    rewrite orb_true_r. reflexivity.
Qed.

Lemma ov_range_zero : forall s, Int64.repr (ov_range s) = Int64.repr 0 -> - 2 ^ 63 <= s < 2 ^ 63.
Proof.
  intros s E. unfold ov_range in E.
  destruct (Z.ltb_spec s (- 2 ^ 63)); destruct (Z.leb_spec (2 ^ 63) s); cbn [orb] in E;
    first [ lia | discriminate E ].
Qed.

Lemma ov_range_out : forall s, Int64.repr (ov_range s) <> Int64.repr 0 -> s < - 2 ^ 63 \/ 2 ^ 63 <= s.
Proof.
  intros s E. unfold ov_range in E.
  destruct (Z.ltb_spec s (- 2 ^ 63)); destruct (Z.leb_spec (2 ^ 63) s); cbn [orb] in E;
    first [ lia | exfalso; apply E; reflexivity ].
Qed.

Lemma body_nf_cadd : semax_body Vprog Gprog2 f_nf_cadd cadd_spec.
Proof.
  start_function.
  forward_if.
  { rewrite eq_undefined in H1 by assumption. apply Z.eqb_eq in H1. subst x.
    forward. entailer!!. cbn [S.alu_eval]. rewrite checked_left, undefined_repr. reflexivity. }
  assert (Nx : x <> S.undefined_word).
  { intro Q. apply H1. rewrite Q, undefined_repr. reflexivity. }
  forward_if.
  { rewrite eq_undefined in H2 by assumption. apply Z.eqb_eq in H2. subst y.
    forward. entailer!!. cbn [S.alu_eval]. rewrite checked_right, undefined_repr. reflexivity. }
  assert (Ny : y <> S.undefined_word).
  { intro Q. apply H2. rewrite Q, undefined_repr. reflexivity. }
  forward_call (x, y).
  forward_if.
  { forward. entailer!!. cbn [S.alu_eval].
    rewrite checked_out by (apply ov_range_out; exact H3). rewrite undefined_repr. reflexivity. }
  forward. entailer!!. cbn [S.alu_eval].
  rewrite checked_fits by (first [ exact Nx | exact Ny | (apply ov_range_zero; exact H3) ]).
  rewrite signed_add. reflexivity.
Qed.

Lemma body_nf_csub : semax_body Vprog Gprog2 f_nf_csub csub_spec.
Proof.
  start_function.
  forward_if.
  { rewrite eq_undefined in H1 by assumption. apply Z.eqb_eq in H1. subst x.
    forward. entailer!!. cbn [S.alu_eval]. rewrite checked_left, undefined_repr. reflexivity. }
  assert (Nx : x <> S.undefined_word).
  { intro Q. apply H1. rewrite Q, undefined_repr. reflexivity. }
  forward_if.
  { rewrite eq_undefined in H2 by assumption. apply Z.eqb_eq in H2. subst y.
    forward. entailer!!. cbn [S.alu_eval]. rewrite checked_right, undefined_repr. reflexivity. }
  assert (Ny : y <> S.undefined_word).
  { intro Q. apply H2. rewrite Q, undefined_repr. reflexivity. }
  forward_call (x, y).
  forward_if.
  { forward. entailer!!. cbn [S.alu_eval].
    rewrite checked_out by (apply ov_range_out; exact H3). rewrite undefined_repr. reflexivity. }
  forward. entailer!!. cbn [S.alu_eval].
  rewrite checked_fits by (first [ exact Nx | exact Ny | (apply ov_range_zero; exact H3) ]).
  rewrite signed_sub. reflexivity.
Qed.

Lemma sign_word : forall v, 0 <= v < two64 ->
  Int64.shr (Int64.repr v) (Int64.repr 63) = Int64.repr (if v <? 2 ^ 63 then 0 else -1).
Proof.
  intros v H. unfold Int64.shr. rewrite signed64 by assumption.
  rewrite unsigned64 by (unfold two64; lia).
  rewrite Z.shiftr_div_pow2 by lia. unfold S.to_signed, two64 in *.
  destruct (Z.ltb_spec v (2 ^ 63)) as [L|L].
  - rewrite Z.div_small by lia. reflexivity.
  - f_equal. symmetry. apply (Z.div_unique_pos (v - 2 ^ 64) (2 ^ 63) (-1) (v - 2 ^ 63)); lia.
Qed.

Lemma sign_and : forall x y, 0 <= x < two64 ->
  Int64.and (Int64.shr (Int64.repr x) (Int64.repr 63)) (Int64.repr y)
  = Int64.repr (if x <? 2 ^ 63 then 0 else y).
Proof.
  intros x y H. rewrite sign_word by exact H.
  destruct (x <? 2 ^ 63).
  - apply Int64.and_zero_l.
  - apply Int64.and_mone_l.
Qed.

Lemma mulhs_math : forall x y,
  Int64.repr (x * y / 2 ^ 64 - (if x <? 2 ^ 63 then 0 else y) - (if y <? 2 ^ 63 then 0 else x))
  = Int64.repr (S.to_signed x * S.to_signed y / 2 ^ 64).
Proof.
  intros x y. unfold S.to_signed.
  destruct (x <? 2 ^ 63); destruct (y <? 2 ^ 63).
  - rewrite !Z.sub_0_r. reflexivity.
  - replace (x * (y - 2 ^ 64)) with (x * y + (- x) * 2 ^ 64) by ring.
    rewrite Z.div_add by lia. f_equal. lia.
  - replace ((x - 2 ^ 64) * y) with (x * y + (- y) * 2 ^ 64) by ring.
    rewrite Z.div_add by lia. f_equal. lia.
  - replace ((x - 2 ^ 64) * (y - 2 ^ 64)) with (x * y + (2 ^ 64 - x - y) * 2 ^ 64) by ring.
    rewrite Z.div_add by lia. apply Int64.eqm_samerepr. exists (-1).
    change Int64.modulus with (2 ^ 64). lia.
Qed.

Lemma body_nf_mulhs : semax_body Vprog Gprog2 f_nf_mulhs mulhs_spec.
Proof.
  start_function.
  forward. forward. forward. forward.
  forward_call (x, y).
  forward.
  entailer!!.
  rewrite (sign_and x y H), (sign_and y x H0), !sub64_repr, mulhs_math.
  reflexivity.
Qed.

Lemma product_range : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  - 2 ^ 126 <= S.to_signed x * S.to_signed y <= 2 ^ 126.
Proof.
  intros x y Hx Hy. pose proof (signed_range x Hx). pose proof (signed_range y Hy). nia.
Qed.

Lemma low_is_mod : forall x y,
  (x * y) mod 2 ^ 64 = (S.to_signed x * S.to_signed y) mod 2 ^ 64.
Proof.
  intros x y. pose proof (signed_mul x y) as E.
  apply (f_equal Int64.unsigned) in E. rewrite !Int64.unsigned_repr_eq in E.
  change Int64.modulus with (2 ^ 64) in E. symmetry. exact E.
Qed.

(* The product fits exactly when its high half is the sign of its low half. *)
Lemma product_fits : forall s l, - 2 ^ 126 <= s <= 2 ^ 126 -> l = s mod 2 ^ 64 ->
  (Int64.repr (s / 2 ^ 64) = Int64.repr (if l <? 2 ^ 63 then 0 else -1) -> - 2 ^ 63 <= s < 2 ^ 63) /\
  (Int64.repr (s / 2 ^ 64) <> Int64.repr (if l <? 2 ^ 63 then 0 else -1) -> s < - 2 ^ 63 \/ 2 ^ 63 <= s).
Proof.
  intros s l R El.
  pose proof (Z.div_mod s (2 ^ 64) ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound s (2 ^ 64) ltac:(lia)) as B.
  rewrite <- El in D, B.
  set (q := s / 2 ^ 64) in *.
  assert (Rq : - 2 ^ 62 <= q <= 2 ^ 62) by lia.
  split.
  - intro E. apply (f_equal Int64.signed) in E.
    rewrite Int64.signed_repr in E by (change Int64.min_signed with (- 2 ^ 63); change Int64.max_signed with (2 ^ 63 - 1); lia).
    destruct (Z.ltb_spec l (2 ^ 63)) as [L|L];
      rewrite Int64.signed_repr in E by (change Int64.min_signed with (- 2 ^ 63); change Int64.max_signed with (2 ^ 63 - 1); lia);
      lia.
  - intro N.
    destruct (Z.ltb_spec l (2 ^ 63)) as [L|L].
    + assert (q <> 0) by (intro Q; apply N; rewrite Q; reflexivity). lia.
    + assert (q <> -1) by (intro Q; apply N; rewrite Q; reflexivity). lia.
Qed.

Lemma body_nf_cmul : semax_body Vprog Gprog2 f_nf_cmul cmul_spec.
Proof.
  start_function.
  forward. forward. forward.
  change (Int.unsigned (Int.repr 63)) with 63.
  set (s := S.to_signed x * S.to_signed y).
  set (l := (x * y) mod 2 ^ 64).
  assert (Rl : 0 <= l < two64) by (unfold l, two64; apply Z.mod_pos_bound; lia).
  assert (El : Int64.mul (Int64.repr x) (Int64.repr y) = Int64.repr l).
  { rewrite mul64_repr. unfold l. symmetry. exact (repr_wrap (x * y)). }
  assert (Fit := product_fits s l (product_range x y H H0) (low_is_mod x y)).
  destruct Fit as [Fit Out].
  rewrite El, sign_word by exact Rl.
  forward_if.
  { rewrite eq_undefined in H1 by assumption. apply Z.eqb_eq in H1. subst x.
    forward. entailer!!. cbn [S.alu_eval]. rewrite checked_left, undefined_repr. reflexivity. }
  assert (Nx : x <> S.undefined_word).
  { intro Q. apply H1. rewrite Q, undefined_repr. reflexivity. }
  forward_if.
  { rewrite eq_undefined in H2 by assumption. apply Z.eqb_eq in H2. subst y.
    forward. entailer!!. cbn [S.alu_eval]. rewrite checked_right, undefined_repr. reflexivity. }
  assert (Ny : y <> S.undefined_word).
  { intro Q. apply H2. rewrite Q, undefined_repr. reflexivity. }
  forward_call (x, y).
  forward_if.
  { forward. entailer!!. cbn [S.alu_eval]. fold s.
    rewrite checked_out by (apply Out; assumption). rewrite undefined_repr. reflexivity. }
  forward. entailer!!. cbn [S.alu_eval]. fold s.
  assert (E3 := Int64.same_if_eq _ _ H3).
  rewrite checked_fits by (first [ exact Nx | exact Ny | (apply Fit; exact E3) ]).
  unfold s. rewrite signed_mul. unfold l. exact (f_equal Vlong (repr_wrap (x * y))).
Qed.

Lemma body_nf_ext : semax_body Vprog Gprog2 f_nf_ext ext_spec.
Proof.
  start_function.
  destruct f; cbn [ext_opcode]; forward_if; try (exfalso; lia).
  - ext_case x 8 128.
  - ext_case x 16 32768.
  - ext_case x 32 2147483648.
  - forward. entailer!. cbn [S.ext_eval].
    assert (Lx : Z.land x 4294967295 = x mod 2 ^ 32) by (apply land_low with (k := 32); lia).
    rewrite Lx. reflexivity.
Qed.

Lemma divu64 : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.divu (Int64.repr x) (Int64.repr y) = Int64.repr (x / y).
Proof. intros. unfold Int64.divu. rewrite !unsigned64 by assumption. reflexivity. Qed.

Lemma modu64 : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.modu (Int64.repr x) (Int64.repr y) = Int64.repr (x mod y).
Proof. intros. unfold Int64.modu. rewrite !unsigned64 by assumption. reflexivity. Qed.

Lemma repr_signed : forall x, Int64.repr (S.to_signed x) = Int64.repr x.
Proof.
  intro x. unfold S.to_signed. destruct (x <? 2 ^ 63); [reflexivity|].
  apply Int64.eqm_samerepr. exists (-1). change Int64.modulus with (2 ^ 64). lia.
Qed.

Lemma to_signed_minus_one : S.to_signed 18446744073709551615 = -1.
Proof. reflexivity. Qed.

Lemma quot_m1 : forall a, Z.quot a (-1) = - a.
Proof. intro a. change (-1) with (- (1)). rewrite Z.quot_opp_r by lia. rewrite Z.quot_1_r. reflexivity. Qed.

Lemma rem_m1 : forall a, Z.rem a (-1) = 0.
Proof. intro a. change (-1) with (- (1)). rewrite Z.rem_opp_r by lia. apply Z.rem_1_r. Qed.

Lemma mone_word : forall y, 0 <= y < two64 -> Int64.eq (Int64.repr y) (Int64.repr (-1)) = true ->
  y = 18446744073709551615.
Proof.
  intros y Hy E. apply Int64.same_if_eq in E.
  rewrite <- (unsigned64 y Hy), E. reflexivity.
Qed.

Lemma body_nf_div_eval : semax_body Vprog Gprog2 f_nf_div_eval div_eval_spec.
Proof.
  start_function.
  assert (Hy : Int64.repr y <> Int64.zero) by (intro E0; pose proof (repr64_zero y ltac:(lia) E0); lia).
  forward.
  forward.
  destruct H as [-> | [-> | [-> | ->]]]; forward_if; try (exfalso; lia).
  - forward. entailer!. rewrite divu64 by (assumption || lia). reflexivity.
  - forward. entailer!. rewrite modu64 by (assumption || lia). reflexivity.
  - forward_if.
    + forward. entailer!.
      assert (My : y = 18446744073709551615) by (apply mone_word; [lia | assumption]). subst y.
      change (div_eval 30 x 18446744073709551615) with (Z.quot (S.to_signed x) (S.to_signed 18446744073709551615)).
      rewrite to_signed_minus_one, quot_m1.
      rewrite <- !Int64.neg_repr, repr_signed. reflexivity.
    + forward.
      { apply prop_right. intros [_ M]. apply H. exact M. }
      entailer!. unfold Int64.divs. rewrite !signed64 by (assumption || lia). reflexivity.
  - forward_if.
    + forward. entailer!.
      assert (My : y = 18446744073709551615) by (apply mone_word; [lia | assumption]). subst y.
      change (div_eval 31 x 18446744073709551615) with (Z.rem (S.to_signed x) (S.to_signed 18446744073709551615)).
      rewrite to_signed_minus_one, rem_m1. reflexivity.
    + forward.
      { apply prop_right. intros [_ M]. apply H. exact M. }
      entailer!. unfold Int64.mods. rewrite !signed64 by (assumption || lia). reflexivity.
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
  - forward_if.
    + forward. rewrite lt64 in H1 by assumption.
      entailer!. cbn [S.alu_eval]. rewrite H1. reflexivity.
    + forward. rewrite lt64 in H1 by assumption.
      entailer!. cbn [S.alu_eval]. rewrite H1. reflexivity.
  - forward.
    + entailer!. apply alu_case_mask; assumption.
    + entailer!. cbn [S.alu_eval]. rewrite shr64 by assumption. reflexivity.
  - forward_call (x, y). forward.
  - forward_call (x, y). forward.
  - forward_call (x, y). forward.
  - forward_call (x, y). forward.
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



Lemma body_nf_exec_ext : semax_body Vprog Gprog2 f_nf_exec_ext exec_ext_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P F]]].
  pose proof (running_next p l st H Hr) as Hn.
  pose proof (reg_range st b W) as Hb.
  unfold state_rep, state_vals.
  forward.
  forward.
  read_reg st b.
  forward_call (f, M.regs st b).
  forward.
  finish_write pp sh p l s st a (S.ext_eval f (M.regs st b)) (M.pc st + 1).
Qed.

Lemma after_div_zero : forall p st op i a b c,
  ((op = 26 /\ i = M.Divu a b c) \/ (op = 27 /\ i = M.Remu a b c) \/
   (op = 30 /\ i = M.Divs a b c) \/ (op = 31 /\ i = M.Rems a b c)) -> M.regs st c = 0 ->
  after p st i = S.with_stat st (M.Trapped M.DivZero).
Proof.
  intros p st op i a b c H Z0. destruct H as [[_ ->] | [[_ ->] | [[_ ->] | [_ ->]]]];
    unfold after; cbn; rewrite Z0; reflexivity.
Qed.

Lemma after_div_nonzero : forall p st op i a b c,
  ((op = 26 /\ i = M.Divu a b c) \/ (op = 27 /\ i = M.Remu a b c) \/
   (op = 30 /\ i = M.Divs a b c) \/ (op = 31 /\ i = M.Rems a b c)) -> M.regs st c <> 0 ->
  after p st i =
    S.goto p (S.set_reg (M.regs st) a (div_eval op (M.regs st b) (M.regs st c))) (M.mem st) st (M.pc st + 1).
Proof.
  intros p st op i a b c H N.
  replace (M.regs st c =? 0) with false in * by (symmetry; apply Z.eqb_neq; exact N).
  destruct H as [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]]; unfold after; cbn;
    replace (M.regs st c =? 0) with false by (symmetry; apply Z.eqb_neq; exact N);
    reflexivity.
Qed.

Lemma body_nf_exec_div : semax_body Vprog Gprog2 f_nf_exec_div exec_div_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P F]]].
  pose proof (running_next p l st H Hr) as Hn.
  pose proof (reg_range st b W) as Hb.
  pose proof (reg_range st c W) as Hc.
  match goal with Hd : (_ /\ _) \/ _ |- _ => rename Hd into Hk end.
  assert (Hop : op = 26 \/ op = 27 \/ op = 30 \/ op = 31) by (intuition assumption).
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
    rewrite (after_div_zero p st op i a b c) by assumption.
    unfold state_rep, state_vals, S.with_stat. cbn [M.regs M.pc M.fuel M.stat fst snd].
    rewrite R. cbn [halt_code status_code]. apply derives_refl.
  - assert (Nc : M.regs st c <> 0)
      by (intro Z0; match goal with Hx : Int64.repr (M.regs st c) <> _ |- _ =>
            apply Hx; rewrite Z0; reflexivity end).
    forward_call (op, M.regs st b, M.regs st c).
    forward.
    finish_write pp sh p l s st a (div_eval op (M.regs st b) (M.regs st c)) (M.pc st + 1).
    rewrite goto_with_regs, (after_div_nonzero p st op i a b c) by assumption. cancel.
Qed.
