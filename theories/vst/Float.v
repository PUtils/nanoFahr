(* The f64 module: float arithmetic through a union, and comparison and ftoi on the bits. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Simple NanoFahr.vst.Arith.
Require NanoFahr.FloatSpec.
Module FS := NanoFahr.FloatSpec.
Import NanoFahr.Machine (Prog, State).

Definition canon64_spec :=
  DECLARE _nf_canon64
  WITH r : int64
  PRE [ tulong ] PROP () PARAMS (Vlong r) SEP ()
  POST [ tulong ] PROP () RETURN (Vlong (FS.canon64 r)) SEP ().

Definition canon32_spec :=
  DECLARE _nf_canon32
  WITH r : int
  PRE [ tuint ] PROP () PARAMS (Vint r) SEP ()
  POST [ tuint ] PROP () RETURN (Vint (FS.canon32 r)) SEP ().

Definition float2_spec (name : ident) (fn : Z -> Z -> Z) : ident * funspec :=
  DECLARE name
  WITH x : Z, y : Z
  PRE [ tulong, tulong ]
    PROP () PARAMS (Vlong (Int64.repr x); Vlong (Int64.repr y)) SEP ()
  POST [ tulong ] PROP () RETURN (Vlong (Int64.repr (fn x y))) SEP ().

Definition float1_spec (name : ident) (fn : Z -> Z) : ident * funspec :=
  DECLARE name
  WITH x : Z
  PRE [ tulong ] PROP () PARAMS (Vlong (Int64.repr x)) SEP ()
  POST [ tulong ] PROP () RETURN (Vlong (Int64.repr (fn x))) SEP ().

Definition fadd_spec := float2_spec _nf_fadd (S.f_add F).
Definition fsub_spec := float2_spec _nf_fsub (S.f_sub F).
Definition fmul_spec := float2_spec _nf_fmul (S.f_mul F).
Definition fdiv_spec := float2_spec _nf_fdiv (S.f_div F).
Definition itof_spec := float1_spec _nf_itof (S.f_of_long F).
Definition ftos_spec := float1_spec _nf_ftos (S.f_to_single F).
Definition stof_spec := float1_spec _nf_stof (S.f_of_single F).

Definition fbin_opcode (f : M.fbin) : Z :=
  match f with M.FAdd => 96 | M.FSub => 97 | M.FMul => 98 | M.FDiv => 99 end.
Definition fcmp_opcode (f : M.fcmp) : Z :=
  match f with M.FLt => 100 | M.FLe => 101 | M.FEq => 102 end.
Definition fun1_opcode (f : M.fun1) : Z :=
  match f with M.FSqrt => 104 | M.IToF => 105 | M.FToI => 106 | M.FToS => 107 | M.SToF => 108 end.

Definition fbin_spec :=
  DECLARE _nf_fbin
  WITH f : M.fbin, x : Z, y : Z
  PRE [ tuchar, tulong, tulong ]
    PROP () PARAMS (Vint (Int.repr (fbin_opcode f)); Vlong (Int64.repr x); Vlong (Int64.repr y)) SEP ()
  POST [ tulong ] PROP () RETURN (Vlong (Int64.repr (S.fbin_eval F f x y))) SEP ().

Definition is_nan_spec :=
  DECLARE _nf_is_nan
  WITH x : Z
  PRE [ tulong ] PROP (0 <= x < two64) PARAMS (Vlong (Int64.repr x)) SEP ()
  POST [ tint ] PROP () RETURN (Vint (if S.f_is_nan x then Int.one else Int.zero)) SEP ().

Definition fkey_spec :=
  DECLARE _nf_fkey
  WITH x : Z
  PRE [ tulong ] PROP (0 <= x < two64) PARAMS (Vlong (Int64.repr x)) SEP ()
  POST [ tulong ] PROP () RETURN (Vlong (Int64.repr (S.f_key x))) SEP ().

Definition fcmp_spec :=
  DECLARE _nf_fcmp
  WITH f : M.fcmp, x : Z, y : Z
  PRE [ tuchar, tulong, tulong ]
    PROP (0 <= x < two64; 0 <= y < two64)
    PARAMS (Vint (Int.repr (fcmp_opcode f)); Vlong (Int64.repr x); Vlong (Int64.repr y)) SEP ()
  POST [ tulong ] PROP () RETURN (Vlong (Int64.repr (S.fcmp_eval f x y))) SEP ().

Definition signed_as_spec :=
  DECLARE _nf_signed_as
  WITH x : Z, v : Z
  PRE [ tulong, tulong ]
    PROP (0 <= x < two64) PARAMS (Vlong (Int64.repr x); Vlong (Int64.repr v)) SEP ()
  POST [ tulong ] PROP () RETURN (Vlong (Int64.repr (if x <? 2 ^ 63 then v else - v))) SEP ().

Definition ftoi_spec :=
  DECLARE _nf_ftoi
  WITH x : Z
  PRE [ tulong ] PROP (0 <= x < two64) PARAMS (Vlong (Int64.repr x)) SEP ()
  POST [ tulong ] PROP () RETURN (Vlong (Int64.repr (S.f_to_long x))) SEP ().

(* nf_sqrt_raw is in nf_sqrt.c and is not proved. That it returns Float.sqrt is a hypothesis of
   all_functions_correct, stated from this specification. See TRUST.md. *)
Definition sqrt_raw_spec :=
  DECLARE _nf_sqrt_raw
  WITH x : float
  PRE [ tdouble ] PROP () PARAMS (Vfloat x) SEP ()
  POST [ tdouble ] PROP () RETURN (Vfloat (Float.sqrt x)) SEP ().

Definition fsqrt_spec := float1_spec _nf_fsqrt (S.f_sqrt F).

Definition fun1_spec :=
  DECLARE _nf_fun1
  WITH f : M.fun1, x : Z
  PRE [ tuchar, tulong ]
    PROP (0 <= x < two64)
    PARAMS (Vint (Int.repr (fun1_opcode f)); Vlong (Int64.repr x)) SEP ()
  POST [ tulong ] PROP () RETURN (Vlong (Int64.repr (S.fun1_eval F f x))) SEP ().

Definition module_on_spec :=
  DECLARE _nf_module_on
  WITH pp : val, sh : share, p : Prog, l : layout, op : Z
  PRE [ tptr t_prog, tuchar ]
    PROP (readable_share sh; 0 <= op <= Byte.max_unsigned)
    PARAMS (pp; Vint (Int.repr op))
    SEP (data_at sh t_prog (prog_vals p l) pp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (if M.module_on (M.modules p) op then Int.one else Int.zero))
    SEP (data_at sh t_prog (prog_vals p l) pp).

Definition exec_fbin_spec :=
  DECLARE _nf_exec_fbin
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State,
       f : M.fbin, a : Z, b : Z, c : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuchar, tuchar ]
    PROP (readable_share sh; prog_ok p l; running_ok p st; 0 <= a < 16; 0 <= b < 16; 0 <= c < 16)
    PARAMS (pp; s; Vint (Int.repr (fbin_opcode f)); Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st)
  POST [ tvoid ] PROP () RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st (M.FBin f a b c))).

Definition exec_fcmp_spec :=
  DECLARE _nf_exec_fcmp
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State,
       f : M.fcmp, a : Z, b : Z, c : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuchar, tuchar ]
    PROP (readable_share sh; prog_ok p l; running_ok p st; 0 <= a < 16; 0 <= b < 16; 0 <= c < 16)
    PARAMS (pp; s; Vint (Int.repr (fcmp_opcode f)); Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st)
  POST [ tvoid ] PROP () RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st (M.FCmp f a b c))).

Definition exec_fun1_spec :=
  DECLARE _nf_exec_fun1
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State,
       f : M.fun1, a : Z, b : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuchar ]
    PROP (readable_share sh; prog_ok p l; running_ok p st; 0 <= a < 16; 0 <= b < 16)
    PARAMS (pp; s; Vint (Int.repr (fun1_opcode f)); Vint (Int.repr a); Vint (Int.repr b))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st)
  POST [ tvoid ] PROP () RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st (M.FUn f a b))).

Definition GprogF : funspecs :=
  ltac:(with_library prog [canon64_spec; canon32_spec; fadd_spec; fsub_spec; fmul_spec; fdiv_spec;
                           fbin_spec; is_nan_spec; fkey_spec; fcmp_spec; signed_as_spec; ftoi_spec;
                           itof_spec; ftos_spec; stof_spec; sqrt_raw_spec; fsqrt_spec; fun1_spec;
                           module_on_spec; goto_spec; exec_fbin_spec; exec_fcmp_spec; exec_fun1_spec]).

Lemma body_nf_canon64 : semax_body Vprog GprogF f_nf_canon64 canon64_spec.
Proof.
  start_function.
  forward_if.
  - forward. entailer!!. unfold FS.canon64. match goal with H : Int64.ltu _ _ = true |- _ => rewrite H end. reflexivity.
  - forward. entailer!!. unfold FS.canon64. match goal with H : Int64.ltu _ _ = false |- _ => rewrite H end. reflexivity.
Qed.

Lemma body_nf_canon32 : semax_body Vprog GprogF f_nf_canon32 canon32_spec.
Proof.
  start_function.
  forward_if.
  - forward. entailer!!. unfold FS.canon32, Int.ltu.
    rewrite (Int.unsigned_repr 2139095040) by rep_lia.
    destruct (zlt _ _); [reflexivity | lia].
  - forward. entailer!!. unfold FS.canon32, Int.ltu.
    rewrite (Int.unsigned_repr 2139095040) by rep_lia.
    destruct (zlt _ _); [lia | reflexivity].
Qed.

Lemma body_nf_fadd : semax_body Vprog GprogF f_nf_fadd fadd_spec.
Proof.
  start_function.
  forward. forward. forward. forward. forward. forward. forward.
  forward_call (Float.to_bits (Float.add (Float.of_bits (Int64.repr x)) (Float.of_bits (Int64.repr y)))).
  forward.
  entailer!!.
  unfold F, FS.ops, FS.bits64, FS.of64. cbn [S.f_add].
  rewrite Int64.repr_unsigned. reflexivity.
Qed.

Lemma body_nf_fsub : semax_body Vprog GprogF f_nf_fsub fsub_spec.
Proof.
  start_function.
  forward. forward. forward. forward. forward. forward. forward.
  forward_call (Float.to_bits (Float.sub (Float.of_bits (Int64.repr x)) (Float.of_bits (Int64.repr y)))).
  forward.
  entailer!!.
  unfold F, FS.ops, FS.bits64, FS.of64. cbn [S.f_sub].
  rewrite Int64.repr_unsigned. reflexivity.
Qed.

Lemma body_nf_fmul : semax_body Vprog GprogF f_nf_fmul fmul_spec.
Proof.
  start_function.
  forward. forward. forward. forward. forward. forward. forward.
  forward_call (Float.to_bits (Float.mul (Float.of_bits (Int64.repr x)) (Float.of_bits (Int64.repr y)))).
  forward.
  entailer!!.
  unfold F, FS.ops, FS.bits64, FS.of64. cbn [S.f_mul].
  rewrite Int64.repr_unsigned. reflexivity.
Qed.

Lemma body_nf_fdiv : semax_body Vprog GprogF f_nf_fdiv fdiv_spec.
Proof.
  start_function.
  forward. forward. forward. forward. forward. forward. forward.
  forward_call (Float.to_bits (Float.div (Float.of_bits (Int64.repr x)) (Float.of_bits (Int64.repr y)))).
  forward.
  entailer!!.
  unfold F, FS.ops, FS.bits64, FS.of64. cbn [S.f_div].
  rewrite Int64.repr_unsigned. reflexivity.
Qed.

Lemma body_nf_fbin : semax_body Vprog GprogF f_nf_fbin fbin_spec.
Proof.
  start_function.
  destruct f; cbn [fbin_opcode S.fbin_eval]; forward_if; try (exfalso; lia).
  - forward_call (x, y). forward.
  - forward_call (x, y). forward.
  - forward_call (x, y). forward.
  - forward_call (x, y). forward.
Qed.

Lemma two32_bits : Float.to_bits
    (IEEE754_extra.BofZ 53 1024 (eq_refl Datatypes.Lt) (eq_refl Datatypes.Lt) (2 ^ 32))
  = Int64.repr 4751297606875873280.
Proof. vm_compute. reflexivity. Qed.

Lemma two32_float : Float.of_bits (Int64.repr 4751297606875873280) =
  IEEE754_extra.BofZ 53 1024 (eq_refl Datatypes.Lt) (eq_refl Datatypes.Lt) (2 ^ 32).
Proof. rewrite <- two32_bits. apply Float.of_to_bits. Qed.

Lemma body_nf_itof : semax_body Vprog GprogF f_nf_itof itof_spec.
Proof.
  start_function.
  forward. forward. forward. forward. forward.
  (* Left visible, Floyd tries to evaluate the constant, and does not come back. *)
  match goal with |- context [Vfloat (Float.add ?a ?b)] => remember (Float.add a b) as fv eqn:Efv end.
  forward. forward.
  forward_call (Float.to_bits fv).
  forward.
  entailer!!.
  unfold F, FS.ops, FS.bits64. cbn [S.f_of_long].
  rewrite Int64.repr_unsigned, Float.of_long_decomp, <- two32_float.
  reflexivity.
Qed.

Lemma body_nf_ftos : semax_body Vprog GprogF f_nf_ftos ftos_spec.
Proof.
  start_function.
  forward. forward. forward. forward. forward.
  forward_call (Float32.to_bits (Float.to_single (Float.of_bits (Int64.repr x)))).
  forward.
  entailer!!.
Qed.

Lemma low_half_repr : forall x, Int.repr (Int64.Z_mod_modulus x) = Int.repr x.
Proof.
  intro x. rewrite Int64.Z_mod_modulus_eq. apply Int.eqm_samerepr.
  apply Int.eqm_sym. apply Zbits.eqmod_divides with Int64.modulus.
  - apply Zbits.eqmod_mod. reflexivity.
  - exists 4294967296. reflexivity.
Qed.

Lemma body_nf_stof : semax_body Vprog GprogF f_nf_stof stof_spec.
Proof.
  start_function.
  forward. forward. forward. forward. forward. forward.
  forward_call (Float.to_bits (Float.of_single (Float32.of_bits (Int.repr (Int64.Z_mod_modulus x))))).
  forward.
  entailer!!.
  unfold F, FS.ops, FS.bits64. cbn [S.f_of_single].
  rewrite Int64.repr_unsigned, low_half_repr. reflexivity.
Qed.

Lemma low63_range : forall x, 0 <= S.f_low63 x < 2 ^ 63.
Proof. intro. unfold S.f_low63. apply Z.mod_pos_bound. lia. Qed.

Lemma top_bit_repr : Int64.repr (-9223372036854775808) = Int64.repr 9223372036854775808.
Proof. apply Int64.eqm_samerepr. exists (-1). reflexivity. Qed.

Lemma land63 : forall x, Z.land x 9223372036854775807 = S.f_low63 x.
Proof. intro x. change 9223372036854775807 with (2 ^ 63 - 1). apply land_low. lia. Qed.

Lemma low63_word : forall x, 0 <= S.f_low63 x < two64.
Proof. intro x. pose proof (low63_range x). unfold two64. lia. Qed.

Lemma body_nf_is_nan : semax_body Vprog GprogF f_nf_is_nan is_nan_spec.
Proof.
  start_function.
  forward.
  entailer!!.
  rewrite land63, ltu64 by (apply low63_word || (unfold two64; lia)).
  unfold S.f_is_nan. destruct (_ <? _); reflexivity.
Qed.

Lemma top_ltu : forall x, 0 <= x < two64 ->
  Int64.ltu (Int64.repr x) (Int64.repr (-9223372036854775808)) = (x <? 2 ^ 63).
Proof.
  intros x H. rewrite top_bit_repr, ltu64 by (assumption || (unfold two64; lia)). reflexivity.
Qed.

Lemma body_nf_fkey : semax_body Vprog GprogF f_nf_fkey fkey_spec.
Proof.
  start_function.
  forward.
  forward_if.
  - rewrite top_ltu in H0 by exact H.
    forward. entailer!!.
    rewrite land63. unfold S.f_key. rewrite H0, Z.sub_0_l. reflexivity.
  - rewrite top_ltu in H0 by exact H.
    forward. entailer!!.
    rewrite land63. unfold S.f_key. rewrite H0. reflexivity.
Qed.

Lemma key_range : forall x, -(2 ^ 63) < S.f_key x < 2 ^ 63.
Proof.
  intro x. pose proof (low63_range x). unfold S.f_key. destruct (x <? 2 ^ 63); lia.
Qed.

Lemma key_signed : forall x, Int64.signed (Int64.repr (S.f_key x)) = S.f_key x.
Proof.
  intro x. pose proof (key_range x). apply Int64.signed_repr.
  change Int64.min_signed with (-(2 ^ 63)). change Int64.max_signed with (2 ^ 63 - 1). lia.
Qed.

Lemma key_lt : forall x y,
  Int64.lt (Int64.repr (S.f_key x)) (Int64.repr (S.f_key y)) = (S.f_key x <? S.f_key y).
Proof.
  intros. unfold Int64.lt. rewrite !key_signed.
  destruct (zlt _ _); symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Lemma key_eq : forall x y,
  Int64.eq (Int64.repr (S.f_key x)) (Int64.repr (S.f_key y)) = (S.f_key x =? S.f_key y).
Proof.
  intros. destruct (Int64.eq _ _) eqn:E.
  - apply Int64.same_if_eq in E.
    assert (S.f_key x = S.f_key y) as ->.
    { rewrite <- key_signed, E, key_signed. reflexivity. }
    symmetry. apply Z.eqb_refl.
  - symmetry. apply Z.eqb_neq. intro Q. rewrite Q, Int64.eq_true in E. discriminate E.
Qed.

Lemma body_nf_fcmp : semax_body Vprog GprogF f_nf_fcmp fcmp_spec.
Proof.
  start_function.
  forward_call (x).
  destruct (S.f_is_nan x) eqn:Nx.
  { forward_if; [ | exfalso; apply Int.one_not_zero; assumption ].
    forward. entailer!!. unfold S.fcmp_eval. rewrite Nx. reflexivity. }
  forward_if; [ contradiction | ].
  forward_call (y).
  destruct (S.f_is_nan y) eqn:Ny.
  { forward_if; [ | exfalso; apply Int.one_not_zero; assumption ].
    forward. entailer!!. unfold S.fcmp_eval. rewrite Nx, Ny. reflexivity. }
  forward_if; [ contradiction | ].
  forward_call (x).
  forward_call (y).
  destruct f; cbn [fcmp_opcode]; forward_if; try (exfalso; lia).
  - forward_if.
    + rewrite key_lt in H3. forward. entailer!!. unfold S.fcmp_eval. rewrite Nx, Ny. cbn [orb].
      rewrite H3. reflexivity.
    + rewrite key_lt in H3. forward. entailer!!. unfold S.fcmp_eval. rewrite Nx, Ny. cbn [orb].
      rewrite H3. reflexivity.
  - forward_if.
    + rewrite key_lt in H3. apply Z.ltb_ge in H3. forward. entailer!!. unfold S.fcmp_eval. rewrite Nx, Ny. cbn [orb].
      replace (S.f_key x <=? S.f_key y) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
    + rewrite key_lt in H3. apply Z.ltb_lt in H3. forward. entailer!!. unfold S.fcmp_eval. rewrite Nx, Ny. cbn [orb].
      replace (S.f_key x <=? S.f_key y) with false by (symmetry; apply Z.leb_gt; lia). reflexivity.
  - forward_if.
    + rewrite key_eq in H3. forward. entailer!!. unfold S.fcmp_eval. rewrite Nx, Ny. cbn [orb].
      rewrite H3. reflexivity.
    + assert (N : S.f_key x <> S.f_key y) by (intro Q; apply H3; rewrite Q; reflexivity).
      forward. entailer!!. unfold S.fcmp_eval. rewrite Nx, Ny. cbn [orb].
      replace (S.f_key x =? S.f_key y) with false by (symmetry; apply Z.eqb_neq; exact N). reflexivity.
Qed.

Lemma body_nf_signed_as : semax_body Vprog GprogF f_nf_signed_as signed_as_spec.
Proof.
  start_function.
  forward_if.
  - rewrite top_ltu in H0 by exact H.
    forward. entailer!!. rewrite H0. reflexivity.
  - rewrite top_ltu in H0 by exact H.
    forward. entailer!!. rewrite H0. reflexivity.
Qed.

Definition ex (x : Z) : Z := x / 2 ^ 52 mod 2 ^ 11.
Definition mant (x : Z) : Z := x mod 2 ^ 52 + 2 ^ 52.

Lemma ex_range : forall x, 0 <= ex x < 2048.
Proof. intro x. unfold ex. apply Z.mod_pos_bound. lia. Qed.

Lemma mant_range : forall x, 2 ^ 52 <= mant x < 2 ^ 53.
Proof.
  intro x. unfold mant. pose proof (Z.mod_pos_bound x (2 ^ 52) ltac:(lia)). lia.
Qed.

Lemma tl_nan : forall x, S.f_is_nan x = true -> S.f_to_long x = 0.
Proof. intros x N. unfold S.f_to_long. cbv zeta. rewrite N. reflexivity. Qed.

Lemma tl_low : forall x, S.f_is_nan x = false -> ex x < 1023 -> S.f_to_long x = 0.
Proof.
  intros x N L. unfold S.f_to_long. cbv zeta. rewrite N. fold (ex x).
  replace (ex x <? 1023) with true by (symmetry; apply Z.ltb_lt; exact L). reflexivity.
Qed.

Lemma tl_high : forall x, S.f_is_nan x = false -> 1086 <= ex x ->
  S.f_to_long x = if x <? 2 ^ 63 then 2 ^ 63 - 1 else - 2 ^ 63.
Proof.
  intros x N L. unfold S.f_to_long. cbv zeta. rewrite N. fold (ex x).
  replace (ex x <? 1023) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (1086 <=? ex x) with true by (symmetry; apply Z.leb_le; exact L). reflexivity.
Qed.

Lemma tl_right : forall x, S.f_is_nan x = false -> 1023 <= ex x < 1075 ->
  S.f_to_long x = if x <? 2 ^ 63 then mant x / 2 ^ (1075 - ex x) else - (mant x / 2 ^ (1075 - ex x)).
Proof.
  intros x N L. unfold S.f_to_long. cbv zeta. rewrite N. fold (ex x). fold (mant x).
  replace (ex x <? 1023) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (1086 <=? ex x) with false by (symmetry; apply Z.leb_gt; lia).
  replace (ex x <? 1075) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma tl_left : forall x, S.f_is_nan x = false -> 1075 <= ex x < 1086 ->
  S.f_to_long x = if x <? 2 ^ 63 then mant x * 2 ^ (ex x - 1075) else - (mant x * 2 ^ (ex x - 1075)).
Proof.
  intros x N L. unfold S.f_to_long. cbv zeta. rewrite N. fold (ex x). fold (mant x).
  replace (ex x <? 1023) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (1086 <=? ex x) with false by (symmetry; apply Z.leb_gt; lia).
  replace (ex x <? 1075) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma ex_bits : forall x, 0 <= x < two64 ->
  Int64.and (Int64.shru (Int64.repr x) (Int64.repr 52)) (Int64.repr 2047) = Int64.repr (ex x).
Proof.
  intros x H. unfold ex.
  assert (S : Int64.shru (Int64.repr x) (Int64.repr 52) = Int64.repr (x / 2 ^ 52)).
  { unfold Int64.shru. rewrite unsigned64 by assumption.
    rewrite unsigned64 by (unfold two64; lia). rewrite Z.shiftr_div_pow2 by lia. reflexivity. }
  rewrite S. apply and64; [ | lia | reflexivity ].
  split; [apply Z.div_pos; lia | ].
  apply Z.le_lt_trans with x; [ | lia ]. apply Z.div_le_upper_bound; lia.
Qed.

Lemma mant_bits : forall x, 0 <= x < two64 ->
  Int64.add (Int64.and (Int64.repr x) (Int64.repr 4503599627370495)) (Int64.repr 4503599627370496)
  = Int64.repr (mant x).
Proof.
  intros x H. rewrite (and64 x 52 4503599627370495) by (assumption || lia || reflexivity).
  unfold mant. pose proof (Z.mod_pos_bound x (2 ^ 52) ltac:(lia)).
  unfold Int64.add. rewrite !unsigned64 by (unfold two64; lia). reflexivity.
Qed.

Lemma shift_right_mant : forall x, 1023 <= ex x < 1075 ->
  Int64.shru (Int64.repr (mant x)) (Int64.repr (1075 - ex x))
  = Int64.repr (mant x / 2 ^ (1075 - ex x)).
Proof.
  intros x L. pose proof (mant_range x).
  unfold Int64.shru.
  rewrite !unsigned64 by (unfold two64; lia).
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma shift_left_mant : forall x, 1075 <= ex x < 1086 ->
  Int64.shl (Int64.repr (mant x)) (Int64.repr (ex x - 1075))
  = Int64.repr (mant x * 2 ^ (ex x - 1075)).
Proof.
  intros x L. pose proof (mant_range x).
  unfold Int64.shl.
  rewrite !unsigned64 by (unfold two64; lia).
  rewrite Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Lemma mod_word : forall t, 0 <= t < two64 -> Int64.Z_mod_modulus t = t.
Proof.
  intros t Ht. rewrite Int64.Z_mod_modulus_eq. apply Z.mod_small.
  unfold two64 in Ht. change Int64.modulus with 18446744073709551616. lia.
Qed.

Lemma body_nf_ftoi : semax_body Vprog GprogF f_nf_ftoi ftoi_spec.
Proof.
  start_function.
  forward. forward. forward.
  change (Int.unsigned (Int.repr 52)) with 52.
  rewrite ex_bits, mant_bits by exact H.
  pose proof (ex_range x) as Re. pose proof (mant_range x) as Rm.
  assert (We : 0 <= ex x < two64) by (unfold two64; lia).
  forward_call (x).
  destruct (S.f_is_nan x) eqn:Nx.
  { forward_if; [ | exfalso; apply Int.one_not_zero; assumption ].
    forward. entailer!!. rewrite tl_nan by exact Nx. reflexivity. }
  forward_if; [ contradiction | ].
  forward_if.
  { forward. entailer!!. rewrite tl_low by (assumption || lia). reflexivity. }
  forward_if.
  { forward_if.
    - rewrite top_ltu in H3 by exact H. forward. entailer!!.
      rewrite tl_high, H3 by (assumption || lia). reflexivity.
    - rewrite top_ltu in H3 by exact H. forward. entailer!!.
      rewrite tl_high, H3 by (assumption || lia). reflexivity. }
  forward_if.
  { forward_call (x, mant x / 2 ^ (1075 - ex x)).
    - rewrite (mod_word (ex x)) by exact We. rewrite mod_word by (unfold two64; lia). lia.
    - entailer!!. rewrite shift_right_mant by lia. reflexivity.
    - forward. entailer!!. rewrite (tl_right x) by (assumption || lia). reflexivity. }
  forward_call (x, mant x * 2 ^ (ex x - 1075)).
  - rewrite (mod_word (ex x)) by exact We. rewrite mod_word by (unfold two64; lia). lia.
  - entailer!!. rewrite shift_left_mant by lia. reflexivity.
  - forward. entailer!!. rewrite (tl_left x) by (assumption || lia). reflexivity.
Qed.

Lemma body_nf_fsqrt : semax_body Vprog GprogF f_nf_fsqrt fsqrt_spec.
Proof.
  start_function.
  forward. forward.
  forward_call (Float.of_bits (Int64.repr x)).
  forward. forward.
  forward_call (Float.to_bits (Float.sqrt (Float.of_bits (Int64.repr x)))).
  forward.
  entailer!!.
  unfold F, FS.ops, FS.bits64, FS.of64. cbn [S.f_sqrt].
  rewrite Int64.repr_unsigned. reflexivity.
Qed.

Lemma body_nf_fun1 : semax_body Vprog GprogF f_nf_fun1 fun1_spec.
Proof.
  start_function.
  destruct f; cbn [fun1_opcode S.fun1_eval]; forward_if; try (exfalso; lia).
  - forward_call (x). forward.
  - forward_call (x). forward.
  - forward_call (x). forward.
  - forward_call (x). forward.
  - forward_call (x). forward.
Qed.

Lemma body_nf_module_on : semax_body Vprog GprogF f_nf_module_on module_on_spec.
Proof.
  start_function.
  forward_if.
  - forward. entailer!!. unfold M.module_on.
    replace (op <? 96) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - unfold prog_vals. forward. forward. entailer!!. unfold M.module_on, M.module_f64.
    replace (op <? 96) with false by (symmetry; apply Z.ltb_ge; lia).
    assert (Lo : Z.land (M.modules p) 1 = M.modules p mod 2) by (apply (land_low _ 1); lia).
    pose proof (Z.mod_pos_bound (M.modules p) 2 ltac:(lia)).
    rewrite Lo, eq64 by (unfold two64; lia).
    destruct (M.modules p mod 2 =? 0); reflexivity.
Qed.

Lemma body_nf_exec_fbin : semax_body Vprog GprogF f_nf_exec_fbin exec_fbin_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P Fu]]].
  pose proof (running_next p l st H Hr) as Hn.
  unfold state_rep, state_vals.
  forward. forward.
  read_reg st b.
  read_reg st c.
  forward_call (f, M.regs st b, M.regs st c).
  forward.
  finish_write pp sh p l s st a (S.fbin_eval F f (M.regs st b) (M.regs st c)) (M.pc st + 1).
Qed.

Lemma body_nf_exec_fcmp : semax_body Vprog GprogF f_nf_exec_fcmp exec_fcmp_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P Fu]]].
  pose proof (running_next p l st H Hr) as Hn.
  pose proof (reg_range st b W) as Hb.
  pose proof (reg_range st c W) as Hc.
  unfold state_rep, state_vals.
  forward. forward.
  read_reg st b.
  read_reg st c.
  forward_call (f, M.regs st b, M.regs st c).
  forward.
  finish_write pp sh p l s st a (S.fcmp_eval f (M.regs st b) (M.regs st c)) (M.pc st + 1).
Qed.

Lemma body_nf_exec_fun1 : semax_body Vprog GprogF f_nf_exec_fun1 exec_fun1_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P Fu]]].
  pose proof (running_next p l st H Hr) as Hn.
  pose proof (reg_range st b W) as Hb.
  unfold state_rep, state_vals.
  forward. forward.
  read_reg st b.
  forward_call (f, M.regs st b).
  forward.
  finish_write pp sh p l s st a (S.fun1_eval F f (M.regs st b)) (M.pc st + 1).
Qed.
