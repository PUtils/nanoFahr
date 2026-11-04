(* nf_file.c implements File.v: on any bytes at all, nf_parse is memory-safe and answers
   exactly as parse does. The host's world and the VM are not involved, so this file stands
   alone, with its own Clight. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_file_clight.
Require NanoFahr.Machine NanoFahr.File.
Module M := NanoFahr.Machine.
Module F := NanoFahr.File.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition two64 : Z := 18446744073709551616.
Definition t_limits := Tstruct _nf_limits noattr.
Definition t_image := Tstruct _nf_image noattr.

Definition file_vals (f : list Z) : list val := map (fun x => Vint (Int.repr x)) f.

Definition file_rep (sh : share) (f : list Z) (p : val) : mpred :=
  data_at sh (tarray tuchar (Zlength f)) (file_vals f) p.

Definition limits_vals (l : F.Limits) : reptype t_limits :=
  (Vlong (Int64.repr (F.max_code l)),
   (Vlong (Int64.repr (F.max_mem l)),
    (Vlong (Int64.repr (F.max_io l)),
     (Vlong (Int64.repr (F.max_caps l)),
      Vlong (Int64.repr (F.allow_modules l)))))).

Definition limits_ok (l : F.Limits) : Prop :=
  0 <= F.max_code l < two64 /\ 0 <= F.max_mem l < two64 /\
  0 <= F.max_io l < two64 /\ 0 <= F.max_caps l < two64 /\ 0 <= F.allow_modules l < two64.

Definition image_vals (i : F.Image) : reptype t_image :=
  (Vlong (Int64.repr (F.i_code_len i)),
   (Vlong (Int64.repr (F.i_mem_size i)),
    (Vlong (Int64.repr (F.i_io_cap i)),
     (Vlong (Int64.repr (F.i_cap_count i)),
      (Vlong (Int64.repr (F.i_data_len i)),
       (Vlong (Int64.repr (F.code_off i)),
        (Vlong (Int64.repr (F.data_off i)),
         Vlong (Int64.repr (F.i_modules i))))))))).

Definition error_code (e : F.file_error) : Z :=
  match e with
  | F.Truncated => 1 | F.BadMagic => 2 | F.BadVersion => 3 | F.TooLarge => 4
  | F.BadData => 5 | F.BadLength => 6 | F.BadCaps => 7 | F.BadModules => 9
  end.

Definition parse_code (r : F.parsed) : Z :=
  match r with F.Accepted _ => 0 | F.Rejected e => error_code e end.

Definition parse_out (r : F.parsed) (out : val) : mpred :=
  match r with
  | F.Accepted i => data_at Tsh t_image (image_vals i) out
  | F.Rejected _ => data_at_ Tsh t_image out
  end.

Lemma unsigned64 : forall t, 0 <= t < two64 -> Int64.unsigned (Int64.repr t) = t.
Proof.
  intros t Ht. apply Int64.unsigned_repr.
  change Int64.max_unsigned with 18446744073709551615. unfold two64 in Ht. lia.
Qed.

Lemma ltu64 : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.ltu (Int64.repr x) (Int64.repr y) = (x <? y).
Proof.
  intros x y Hx Hy. unfold Int64.ltu. rewrite !unsigned64 by assumption.
  destruct (zlt x y); symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Lemma Zlength_file_vals : forall f, Zlength (file_vals f) = Zlength f.
Proof. intro. unfold file_vals. apply Zlength_map. Qed.

Lemma byte_at_Znth : forall f i, 0 <= i < Zlength f -> F.byte_at f i = Znth i f.
Proof.
  intros f i R. unfold F.byte_at, Znth.
  destruct (Z_lt_dec i 0); [lia | reflexivity].
Qed.

Lemma Znth_file_vals : forall (d : Inhabitant val) f i, 0 <= i < Zlength f ->
  @Znth val d i (file_vals f) = Vint (Int.repr (F.byte_at f i)).
Proof.
  intros d f i R. unfold file_vals. rewrite Znth_map by exact R.
  rewrite byte_at_Znth by exact R. reflexivity.
Qed.

Lemma file_len_Zlength : forall f, F.file_len f = Zlength f.
Proof. intro. unfold F.file_len. rewrite Zlength_correct. reflexivity. Qed.

Definition le32_spec :=
  DECLARE _nf_le32
  WITH fp : val, sh : share, f : list Z, a : Z
  PRE [ tptr tuchar, tulong ]
    PROP (readable_share sh; F.all_bytes f; Zlength f <= Ptrofs.max_signed; 0 <= a; a + 4 <= Zlength f)
    PARAMS (fp; Vlong (Int64.repr a))
    SEP (file_rep sh f fp)
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (F.le32 f a)))
    SEP (file_rep sh f fp).

Definition Gprog0 : funspecs := ltac:(with_library prog [le32_spec]).

Lemma byte_range : forall f j, F.all_bytes f -> 0 <= F.byte_at f j <= Byte.max_unsigned.
Proof.
  intros f j B. pose proof (F.byte_at_range f j B). change Byte.max_unsigned with 255. lia.
Qed.

Lemma byte_tc : forall f j, F.all_bytes f -> tc_val tuchar (Vint (Int.repr (F.byte_at f j))).
Proof.
  intros f j B. pose proof (F.byte_at_range f j B). cbn. rewrite Int.unsigned_repr by rep_lia. rep_lia.
Qed.

Lemma byte_unsigned : forall f j, F.all_bytes f ->
  Int.unsigned (Int.repr (F.byte_at f j)) = F.byte_at f j.
Proof. intros f j B. pose proof (F.byte_at_range f j B). apply Int.unsigned_repr. rep_lia. Qed.

Lemma body_nf_le32 : semax_body Vprog Gprog0 f_nf_le32 le32_spec.
Proof.
  start_function.
  unfold file_rep in *.
  rename H into B.
  change Ptrofs.max_signed with 9223372036854775807 in H0.
  forward.
  { rewrite Znth_file_vals by lia. entailer!. apply byte_tc; exact B. }
  rewrite Znth_file_vals by lia.
  forward.
  forward.
  { rewrite Znth_file_vals by lia. entailer!. apply byte_tc; exact B. }
  rewrite Znth_file_vals by lia.
  forward.
  forward.
  { rewrite Znth_file_vals by lia. entailer!. apply byte_tc; exact B. }
  rewrite Znth_file_vals by lia.
  forward.
  forward.
  { rewrite Znth_file_vals by lia. entailer!. apply byte_tc; exact B. }
  rewrite Znth_file_vals by lia.
  forward.
  forward.
  apply prop_right. rewrite !byte_unsigned by exact B. reflexivity.
Qed.

Definition le64_spec :=
  DECLARE _nf_le64
  WITH fp : val, sh : share, f : list Z, a : Z
  PRE [ tptr tuchar, tulong ]
    PROP (readable_share sh; F.all_bytes f; Zlength f <= Ptrofs.max_signed; 0 <= a; a + 8 <= Zlength f)
    PARAMS (fp; Vlong (Int64.repr a))
    SEP (file_rep sh f fp)
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (F.le64 f a)))
    SEP (file_rep sh f fp).

Definition cap_at_spec :=
  DECLARE _nf_cap_at
  WITH fp : val, sh : share, f : list Z, k : Z
  PRE [ tptr tuchar, tulong ]
    PROP (readable_share sh; F.all_bytes f; Zlength f <= Ptrofs.max_signed; 0 <= k;
          F.header_bytes + 4 * k + 4 <= Zlength f)
    PARAMS (fp; Vlong (Int64.repr k))
    SEP (file_rep sh f fp)
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (F.cap_at f k)))
    SEP (file_rep sh f fp).

Definition caps_sorted_spec :=
  DECLARE _nf_caps_sorted
  WITH fp : val, sh : share, f : list Z, c : Z
  PRE [ tptr tuchar, tulong ]
    PROP (readable_share sh; F.all_bytes f; Zlength f <= Ptrofs.max_signed; 0 <= c;
          F.header_bytes + 4 * c <= Zlength f)
    PARAMS (fp; Vlong (Int64.repr c))
    SEP (file_rep sh f fp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (if F.caps_sorted f c then Int.one else Int.zero))
    SEP (file_rep sh f fp).

Definition Gprog1 : funspecs := ltac:(with_library prog [le32_spec; le64_spec; cap_at_spec; caps_sorted_spec]).

Lemma body_nf_le64 : semax_body Vprog Gprog1 f_nf_le64 le64_spec.
Proof.
  start_function.
  rename H into B.
  change Ptrofs.max_signed with 9223372036854775807 in H0.
  forward_call (fp, sh, f, a).
  forward_call (fp, sh, f, a + 4).
  forward.
Qed.

Lemma cap_range : forall f k, F.all_bytes f -> 0 <= F.cap_at f k < two64.
Proof. intros f k B. pose proof (F.le32_range f (F.header_bytes + 4 * k) B). unfold F.cap_at, two64. lia. Qed.

Lemma body_nf_cap_at : semax_body Vprog Gprog1 f_nf_cap_at cap_at_spec.
Proof.
  start_function.
  rename H into B.
  change Ptrofs.max_signed with 9223372036854775807 in H0.
  forward_call (fp, sh, f, F.header_bytes + 4 * k).
  { unfold F.header_bytes in *; lia. }
  forward.
Qed.

Lemma body_nf_caps_sorted : semax_body Vprog Gprog1 f_nf_caps_sorted caps_sorted_spec.
Proof.
  start_function.
  rename H into B.
  change Ptrofs.max_signed with 9223372036854775807 in H0.
  unfold F.header_bytes in H2.
  assert (Hc : 0 <= c < two64) by (unfold two64; lia).
  forward.
  forward_while (EX i : Z,
    PROP (1 <= i; i <= c \/ i = 1; forall j, 0 <= j < i - 1 -> F.cap_at f j < F.cap_at f (j + 1))
    LOCAL (temp _i (Vlong (Int64.repr i)); temp _f fp; temp _count (Vlong (Int64.repr c)))
    SEP (file_rep sh f fp)).
  - Exists 1. entailer!.
  - entailer!.
  - assert (Hi : 0 <= i < two64) by (unfold two64; lia).
    rewrite ltu64 in HRE by assumption. apply Z.ltb_lt in HRE.
    forward_call (fp, sh, f, i - 1).
    { unfold F.header_bytes; lia. }
    forward_call (fp, sh, f, i).
    { unfold F.header_bytes; lia. }
    pose proof (cap_range f (i - 1) B) as Ra. pose proof (cap_range f i B) as Rb.
    forward_if.
    + rewrite ltu64 in H5 by assumption.
      assert (Ns : F.caps_sorted f c = false).
      { destruct (F.caps_sorted f c) eqn:S; [|reflexivity]. exfalso.
        pose proof (F.sorted_from_spec f _ 0 S (i - 1)) as X.
        replace (i - 1 + 1) with i in X by lia. apply Z.ltb_ge in H5.
        assert (Y : F.cap_at f (i - 1) < F.cap_at f i) by (apply X; lia). lia. }
      forward. rewrite Ns. entailer!.
    + rewrite ltu64 in H5 by assumption. apply Z.ltb_lt in H5.
      forward.
      Exists (i + 1). entailer!.
      intros j R. destruct (Z.eq_dec j (i - 1)) as [->|N].
      * replace (i - 1 + 1) with i by lia. exact H5.
      * apply H4. lia.
  - assert (Hi : 0 <= i < two64) by (unfold two64; lia).
    rewrite ltu64 in HRE by assumption. apply Z.ltb_ge in HRE.
    assert (S : F.caps_sorted f c = true).
    { apply F.sorted_from_intro. intros j R. apply H4. lia. }
    forward. rewrite S. entailer!.
Qed.

Definition parse_spec :=
  DECLARE _nf_parse
  WITH fp : val, sh : share, f : list Z, lp : val, lsh : share, l : F.Limits, out : val
  PRE [ tptr tuchar, tulong, tptr t_limits, tptr t_image ]
    PROP (readable_share sh; readable_share lsh; F.all_bytes f; Zlength f <= Ptrofs.max_signed;
          limits_ok l)
    PARAMS (fp; Vlong (Int64.repr (Zlength f)); lp; out)
    SEP (file_rep sh f fp; data_at lsh t_limits (limits_vals l) lp; data_at_ Tsh t_image out)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (parse_code (F.parse l f))))
    SEP (file_rep sh f fp; data_at lsh t_limits (limits_vals l) lp; parse_out (F.parse l f) out).

Definition Gprog2 : funspecs := ltac:(with_library prog [le32_spec; le64_spec; caps_sorted_spec; parse_spec]).

(* Each check of parse decided by what the C just tested. *)
Ltac decide_parse :=
  unfold F.parse; cbv zeta; rewrite ?file_len_Zlength; change F.header_bytes with 56;
  repeat match goal with
  | |- context [if ?a <? ?b then _ else _] =>
      first [ rewrite (proj2 (Z.ltb_lt a b)) by (unfold F.header_bytes in *; lia)
            | rewrite (proj2 (Z.ltb_ge a b)) by (unfold F.header_bytes in *; lia) ]
  | |- context [if negb (?a =? ?b) then _ else _] =>
      first [ rewrite (proj2 (Z.eqb_eq a b)) by (unfold F.magic, F.version in *; lia)
            | rewrite (proj2 (Z.eqb_neq a b)) by (unfold F.magic, F.version in *; lia) ];
      cbn [negb]
  end.

Lemma repr64_ne : forall x y, Int64.repr x <> Int64.repr y -> x <> y.
Proof. intros x y H E. apply H. f_equal. exact E. Qed.

Lemma repr64_eq : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.repr x = Int64.repr y -> x = y.
Proof.
  intros x y Hx Hy E. rewrite <- (unsigned64 x Hx), <- (unsigned64 y Hy), E. reflexivity.
Qed.

Lemma eq64_true : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.eq (Int64.repr x) (Int64.repr y) = true -> x = y.
Proof.
  intros x y Hx Hy E. pose proof (Int64.eq_spec (Int64.repr x) (Int64.repr y)) as S.
  rewrite E in S. apply repr64_eq; assumption.
Qed.

Lemma divu64 : forall x k, 0 <= x < two64 -> 0 < k < two64 ->
  Int64.divu (Int64.repr x) (Int64.repr k) = Int64.repr (x / k).
Proof.
  intros. unfold Int64.divu. rewrite !unsigned64 by lia. reflexivity.
Qed.

Lemma le32_range64 : forall f k, F.all_bytes f -> 0 <= F.le32 f k < two64.
Proof. intros f k B. pose proof (F.le32_range f k B). unfold two64. lia. Qed.

Lemma land_range : forall x y, 0 <= x < two64 -> 0 <= y -> 0 <= Z.land x y < two64.
Proof.
  intros x y Hx Hy. assert (N : 0 <= Z.land x y) by (apply Z.land_nonneg; lia).
  destruct (Z.eq_dec (Z.land x y) 0) as [E|Ne]; [unfold two64; lia|].
  destruct (Z.eq_dec x 0) as [->|Nx]; [rewrite Z.land_0_l in Ne; contradiction|].
  split; [exact N|].
  change two64 with (2 ^ 64). apply Z.log2_lt_pow2; [lia|].
  pose proof (Z.log2_land x y ltac:(lia) ltac:(lia)) as M.
  assert (Lx : Z.log2 x < 64) by (apply Z.log2_lt_pow2; unfold two64 in Hx; lia).
  lia.
Qed.

Lemma and64_repr : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.and (Int64.repr x) (Int64.repr y) = Int64.repr (Z.land x y).
Proof. intros. unfold Int64.and. rewrite !unsigned64 by assumption. reflexivity. Qed.

Ltac reject_ltu H l f E :=
  try (rewrite ltu64 in H by (unfold two64; lia); apply Z.ltb_lt in H);
  assert (Ep : F.parse l f = F.Rejected E) by (decide_parse; reflexivity);
  forward; rewrite Ep; entailer!.

Lemma body_nf_parse : semax_body Vprog Gprog2 f_nf_parse parse_spec.
Proof.
  start_function.
  rename H into B. rename H0 into Lm.
  destruct H1 as (L1 & L2 & L3 & L4 & L5).
  pose proof Lm as Lm'. change Ptrofs.max_signed with 9223372036854775807 in Lm'.
  pose proof (Zlength_nonneg f) as L0.
  assert (F_len : F.file_len f = Zlength f) by apply file_len_Zlength.
  assert (Hlen : 0 <= Zlength f < two64) by (unfold two64; lia).
  forward_if.
  { assert (Ep : F.parse l f = F.Rejected F.Truncated) by (decide_parse; reflexivity).
    forward. rewrite Ep. entailer!. }
  pose proof (le32_range64 f 0 B) as R0.
  pose proof (le32_range64 f 4 B) as R4.
  forward_call (fp, sh, f, 0).
  forward_if.
  { apply repr64_ne in H0.
    assert (Ep : F.parse l f = F.Rejected F.BadMagic) by (decide_parse; reflexivity).
    forward. rewrite Ep. entailer!. }
  apply eq64_true in H0; [|assumption|unfold two64; lia].
  forward_call (fp, sh, f, 4).
  forward_if.
  { apply repr64_ne in H1.
    assert (Ep : F.parse l f = F.Rejected F.BadVersion) by (decide_parse; reflexivity).
    forward. rewrite Ep. entailer!. }
  apply eq64_true in H1; [|assumption|unfold two64; lia].
  pose proof (F.le64_range f 8 B) as Rn. pose proof (F.le64_range f 16 B) as Rm.
  pose proof (F.le64_range f 24 B) as Ri. pose proof (F.le64_range f 32 B) as Rc.
  pose proof (F.le64_range f 40 B) as Rd.
  forward_call (fp, sh, f, 8).
  forward_call (fp, sh, f, 16).
  forward_call (fp, sh, f, 24).
  forward_call (fp, sh, f, 32).
  forward_call (fp, sh, f, 40).
  unfold two64 in *.
  forward.
  forward_if.
  { reject_ltu H2 l f F.TooLarge. }
  try (rewrite ltu64 in H2 by (unfold two64; lia); apply Z.ltb_ge in H2).
  forward.
  forward_if.
  { reject_ltu H3 l f F.TooLarge. }
  try (rewrite ltu64 in H3 by (unfold two64; lia); apply Z.ltb_ge in H3).
  forward.
  forward_if.
  { reject_ltu H4 l f F.TooLarge. }
  try (rewrite ltu64 in H4 by (unfold two64; lia); apply Z.ltb_ge in H4).
  forward.
  forward_if.
  { reject_ltu H5 l f F.TooLarge. }
  try (rewrite ltu64 in H5 by (unfold two64; lia); apply Z.ltb_ge in H5).
  forward_if.
  { reject_ltu H6 l f F.BadData. }
  try (rewrite ltu64 in H6 by (unfold two64; lia); apply Z.ltb_ge in H6).
  forward.
  rewrite sub64_repr.
  assert (Rb : 0 <= Zlength f - 56 < 18446744073709551616) by lia.
  forward_if.
  { rewrite divu64 in H7 by (unfold two64; lia).
    rewrite !unsigned64 in H7 by (unfold two64; Z.div_mod_to_equations; lia).
    assert (Ep : F.parse l f = F.Rejected F.BadLength) by (decide_parse; reflexivity).
    forward. rewrite Ep. entailer!. }
  rewrite divu64 in H7 by (unfold two64; lia).
  rewrite !unsigned64 in H7 by (unfold two64; Z.div_mod_to_equations; lia).
  assert (Hc4 : 4 * F.le64 f 32 <= Zlength f - 56) by (Z.div_mod_to_equations; lia).
  forward.
  rewrite mul64_repr, sub64_repr.
  assert (Rr : 0 <= Zlength f - 56 - 4 * F.le64 f 32 < 18446744073709551616) by lia.
  forward_if.
  { rewrite divu64 in H8 by (unfold two64; lia).
    rewrite !unsigned64 in H8 by (unfold two64; Z.div_mod_to_equations; lia).
    assert (Ep : F.parse l f = F.Rejected F.BadLength) by (decide_parse; reflexivity).
    forward. rewrite Ep. entailer!. }
  rewrite divu64 in H8 by (unfold two64; lia).
  rewrite !unsigned64 in H8 by (unfold two64; Z.div_mod_to_equations; lia).
  assert (Hn8 : 8 * F.le64 f 8 <= Zlength f - 56 - 4 * F.le64 f 32) by (Z.div_mod_to_equations; lia).
  forward_if.
  { rewrite mul64_repr, sub64_repr in H9. apply repr64_ne in H9.
    change (Int.signed (Int.repr 8)) with 8 in H9.
    assert (Ep : F.parse l f = F.Rejected F.BadLength) by (decide_parse; reflexivity).
    forward. rewrite Ep. entailer!. }
  rewrite mul64_repr, sub64_repr in H9.
  change (Int.signed (Int.repr 8)) with 8 in H9.
  apply eq64_true in H9; [|unfold two64; lia|unfold two64; lia].
  forward_call (fp, sh, f, F.le64 f 32).
  { unfold F.header_bytes; change Ptrofs.max_signed with 9223372036854775807; lia. }
  destruct (F.caps_sorted f (F.le64 f 32)) eqn:Sorted.
  - forward_if.
    { exfalso. apply Int.one_not_zero. exact H10. }
    pose proof (F.le64_range f 48 B) as Ro.
    forward_call (fp, sh, f, 48).
    forward.
    pose proof (land_range (F.le64 f 48) (F.allow_modules l)) as Rl.
    specialize (Rl ltac:(unfold two64; lia) ltac:(lia)).
    unfold two64 in Rl.
    forward_if.
    { rewrite and64_repr in H11 by (unfold two64; lia). apply repr64_ne in H11.
      assert (Ep : F.parse l f = F.Rejected F.BadModules).
      { decide_parse. rewrite Sorted. reflexivity. }
      forward. rewrite Ep. entailer!. }
    rewrite and64_repr in H11 by (unfold two64; lia).
    apply eq64_true in H11; [|unfold two64; lia|unfold two64; lia].
    assert (Ep : F.parse l f = F.Accepted (F.mkImage (F.le64 f 8) (F.le64 f 16) (F.le64 f 24) (F.le64 f 32) (F.le64 f 40) (F.le64 f 48))).
    { decide_parse. rewrite Sorted. reflexivity. }
    forward. forward. forward. forward. forward.
    forward.
    forward.
    forward.
    forward.
    rewrite Ep. unfold parse_out, image_vals, F.code_off, F.data_off, F.header_bytes. cbn.
    entailer!.
  - forward_if.
    2: { exfalso. apply H10. reflexivity. }
    assert (Ep : F.parse l f = F.Rejected F.BadCaps).
    { decide_parse. rewrite Sorted. reflexivity. }
    forward. rewrite Ep. entailer!.
Qed.

(* --- Capabilities --- *)

Definition allow_rep (sh : share) (allow : list Z) (p : val) : mpred :=
  data_at sh (tarray tuchar (Zlength allow)) (file_vals allow) p.

(* The table nf_grant leaves: 1 for each capability the file requested, 0 for the rest. *)
Definition table_vals (f : list Z) (i : F.Image) (n : Z) : list val :=
  map (fun c => Vint (Int.repr (if F.requested f i c then 1 else 0))) (upto (Z.to_nat n)).

Definition grant_out (r : bool) (f : list Z) (i : F.Image) (n : Z) (g : val) : mpred :=
  if r then data_at Tsh (tarray tuchar n) (table_vals f i n) g
  else data_at_ Tsh (tarray tuchar n) g.

(* Facts about an accepted file, in the form the rest of this file uses. *)
Definition accepted (l : F.Limits) (f : list Z) (i : F.Image) : Prop :=
  F.parse l f = F.Accepted i.

Lemma accepted_len : forall l f i, F.all_bytes f -> accepted l f i ->
  0 <= F.i_cap_count i /\ 0 <= F.i_code_len i /\ 0 <= F.i_data_len i <= F.i_mem_size i /\
  Zlength f = F.data_off i + F.i_data_len i.
Proof.
  intros l f i B A. destruct (F.parse_accepted l f i B A) as (R0 & _ & _ & R1 & R2 & E & _).
  rewrite file_len_Zlength in E. repeat split; lia.
Qed.

Definition grant_spec :=
  DECLARE _nf_grant
  WITH fp : val, sh : share, f : list Z, ip : val, ish : share, i : F.Image, l : F.Limits,
       ap : val, ash : share, allow : list Z, g : val
  PRE [ tptr tuchar, tptr t_image, tptr tuchar, tptr tuchar, tulong ]
    PROP (readable_share sh; readable_share ish; readable_share ash;
          F.all_bytes f; Zlength f <= Ptrofs.max_signed; accepted l f i;
          F.all_bytes allow; Zlength allow <= Ptrofs.max_signed)
    PARAMS (fp; ip; ap; g; Vlong (Int64.repr (Zlength allow)))
    SEP (file_rep sh f fp; data_at ish t_image (image_vals i) ip; allow_rep ash allow ap;
         data_at_ Tsh (tarray tuchar (Zlength allow)) g)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (if F.grant_ok allow f i then 0 else 8)))
    SEP (file_rep sh f fp; data_at ish t_image (image_vals i) ip; allow_rep ash allow ap;
         grant_out (F.grant_ok allow f i) f i (Zlength allow) g).

Definition init_mem_spec :=
  DECLARE _nf_init_mem
  WITH fp : val, sh : share, f : list Z, ip : val, ish : share, i : F.Image, l : F.Limits, m : val
  PRE [ tptr tuchar, tptr t_image, tptr tuchar ]
    PROP (readable_share sh; readable_share ish;
          F.all_bytes f; Zlength f <= Ptrofs.max_signed; accepted l f i;
          F.i_mem_size i <= Ptrofs.max_signed)
    PARAMS (fp; ip; m)
    SEP (file_rep sh f fp; data_at ish t_image (image_vals i) ip;
         data_at_ Tsh (tarray tuchar (F.i_mem_size i)) m)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (file_rep sh f fp; data_at ish t_image (image_vals i) ip;
         data_at Tsh (tarray tuchar (F.i_mem_size i))
           (map (fun x => Vint (Int.repr (F.load_mem f i x))) (upto (Z.to_nat (F.i_mem_size i)))) m).

Definition Gprog3 : funspecs := ltac:(with_library prog [le32_spec; cap_at_spec; grant_spec; init_mem_spec]).

(* A list written from the front: the first k entries are g, the rest undefined. *)
Definition prefix_vals (g : Z -> Z) (k n : Z) : list val :=
  map (fun x => if x <? k then Vint (Int.repr (g x)) else Vundef) (upto (Z.to_nat n)).

Lemma Zlength_prefix : forall g k n, 0 <= n -> Zlength (prefix_vals g k n) = n.
Proof. intros. unfold prefix_vals. rewrite Zlength_map, Zlength_upto, Z2Nat.id by lia. reflexivity. Qed.

Lemma Znth_prefix : forall (d : Inhabitant val) g k n x, 0 <= x < n ->
  @Znth val d x (prefix_vals g k n) = if x <? k then Vint (Int.repr (g x)) else Vundef.
Proof.
  intros d g k n x R. unfold prefix_vals. rewrite Znth_map.
  - rewrite Znth_upto; [reflexivity | rewrite Z2Nat.id by lia; lia].
  - rewrite Zlength_upto, Z2Nat.id by lia. lia.
Qed.

Lemma prefix_step : forall g k n, 0 <= k < n ->
  upd_Znth k (prefix_vals g k n) (Vint (Int.repr (g k))) = prefix_vals g (k + 1) n.
Proof.
  intros g k n R. apply Znth_eq_ext.
  - rewrite upd_Znth_Zlength by (rewrite Zlength_prefix; lia). rewrite !Zlength_prefix by lia. reflexivity.
  - intros x Hx. rewrite upd_Znth_Zlength in Hx by (rewrite Zlength_prefix; lia).
    rewrite Zlength_prefix in Hx by lia.
    rewrite (Znth_prefix _ g (k + 1) n x) by lia.
    destruct (Z.eq_dec x k) as [->|N].
    + rewrite upd_Znth_same by (rewrite Zlength_prefix; lia).
      replace (k <? k + 1) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
    + rewrite upd_Znth_diff by (rewrite ?Zlength_prefix; lia).
      rewrite Znth_prefix by lia.
      destruct (Z.ltb_spec x k); destruct (Z.ltb_spec x (k + 1)); try lia; reflexivity.
Qed.

Lemma prefix_empty : forall g n, 0 <= n ->
  prefix_vals g 0 n = Zrepeat Vundef n.
Proof.
  intros g n R. apply Znth_eq_ext.
  - rewrite Zlength_prefix, Zlength_Zrepeat; lia.
  - intros x Hx. rewrite Zlength_prefix in Hx by lia.
    rewrite Znth_prefix by lia. rewrite Znth_Zrepeat by lia.
    replace (x <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma prefix_full : forall g n, 0 <= n ->
  prefix_vals g n n = map (fun x => Vint (Int.repr (g x))) (upto (Z.to_nat n)).
Proof.
  intros g n R. apply Znth_eq_ext.
  - rewrite Zlength_prefix, Zlength_map, Zlength_upto, Z2Nat.id; lia.
  - intros x Hx. rewrite Zlength_prefix in Hx by lia.
    rewrite Znth_prefix by lia. rewrite Znth_map.
    2: { rewrite Zlength_upto, Z2Nat.id; lia. }
    rewrite Znth_upto by (rewrite Z2Nat.id; lia).
    replace (x <? n) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma zext8 : forall w, Int.zero_ext 8 (Int.repr w) = Int.repr (w mod 256).
Proof.
  intro w.
  rewrite <- (Int.repr_unsigned (Int.zero_ext 8 (Int.repr w))).
  rewrite Int.zero_ext_mod by (cbn; lia).
  rewrite Int.unsigned_repr_eq.
  change (two_p 8) with 256. change Int.modulus with 4294967296.
  rewrite Z.mod_mod_divide; try lia; [reflexivity | exists 16777216; reflexivity].
Qed.

Lemma load_in : forall f i k, 0 <= k < F.i_data_len i ->
  F.load_mem f i k = F.byte_at f (F.data_off i + k).
Proof.
  intros. unfold F.load_mem.
  replace (andb (0 <=? k) (k <? F.i_data_len i)) with true; [reflexivity|].
  symmetry. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma load_out : forall f i k, F.i_data_len i <= k -> F.load_mem f i k = 0.
Proof.
  intros. unfold F.load_mem.
  replace (andb (0 <=? k) (k <? F.i_data_len i)) with false; [reflexivity|].
  symmetry. apply andb_false_iff. right. apply Z.ltb_ge. lia.
Qed.

Lemma body_nf_init_mem : semax_body Vprog Gprog3 f_nf_init_mem init_mem_spec.
Proof.
  start_function.
  rename H into B. rename H0 into Lm.
  destruct (accepted_len l f i B H1) as (Rc & Rn & Rd & Lf).
  change Ptrofs.max_signed with 9223372036854775807 in *.
  unfold F.data_off, F.code_off, F.header_bytes in Lf.
  assert (DO : F.data_off i = 56 + 4 * F.i_cap_count i + 8 * F.i_code_len i) by reflexivity.
  unfold file_rep in *.
  forward. forward. forward. forward.
  forward_while (EX k : Z,
    PROP (0 <= k <= F.i_data_len i)
    LOCAL (temp _i (Vlong (Int64.repr k)); temp _file fp; temp _mem m;
           temp _data_len (Vlong (Int64.repr (F.i_data_len i)));
           temp _data_off (Vlong (Int64.repr (F.data_off i)));
           temp _mem_size (Vlong (Int64.repr (F.i_mem_size i))))
    SEP (data_at sh (tarray tuchar (Zlength f)) (file_vals f) fp;
         data_at ish t_image (image_vals i) ip;
         data_at Tsh (tarray tuchar (F.i_mem_size i)) (prefix_vals (F.load_mem f i) k (F.i_mem_size i)) m)).
  - Exists 0. entailer!. rewrite prefix_empty by lia. rewrite data_at__eq. apply derives_refl.
  - entailer!.
  - rewrite ltu64 in HRE by (unfold two64; lia). apply Z.ltb_lt in HRE.
    forward.
    { rewrite Znth_file_vals by lia. entailer!. apply byte_tc; exact B. }
    rewrite Znth_file_vals by lia.
    pose proof (F.byte_at_range f (F.data_off i + k) B) as Rb.
    forward.
    rewrite zext8, Z.mod_small by lia.
    forward.
    forward.
    Exists (k + 1). entailer!.
    rewrite <- (load_in f i k) by lia. rewrite prefix_step by lia. apply derives_refl.
  - rewrite ltu64 in HRE by (unfold two64; lia). apply Z.ltb_ge in HRE.
    assert (k = F.i_data_len i) by lia. subst k.
    forward_while (EX k : Z,
      PROP (F.i_data_len i <= k <= F.i_mem_size i)
      LOCAL (temp _i (Vlong (Int64.repr k)); temp _file fp; temp _mem m;
             temp _mem_size (Vlong (Int64.repr (F.i_mem_size i))))
      SEP (data_at sh (tarray tuchar (Zlength f)) (file_vals f) fp;
           data_at ish t_image (image_vals i) ip;
           data_at Tsh (tarray tuchar (F.i_mem_size i)) (prefix_vals (F.load_mem f i) k (F.i_mem_size i)) m)).
    + Exists (F.i_data_len i). entailer!.
    + entailer!.
    + rewrite ltu64 in HRE0 by (unfold two64; lia). apply Z.ltb_lt in HRE0.
      forward.
      forward.
      Exists (k + 1). entailer!.
      rewrite <- prefix_step by lia. rewrite load_out by lia. apply derives_refl.
    + rewrite ltu64 in HRE0 by (unfold two64; lia). apply Z.ltb_ge in HRE0.
      assert (k = F.i_mem_size i) by lia. subst k.
      rewrite prefix_full by lia.
      forward.
      entailer!.
Qed.

(* --- The capability table --- *)

Lemma caps_from_In : forall f n k x,
  In x (F.caps_from f k n) <-> exists j, k <= j < k + Z.of_nat n /\ x = F.cap_at f j.
Proof.
  induction n; intros k x; cbn [F.caps_from].
  - split; [intro H; destruct H | intros [j [R _]]; lia].
  - cbn [In]. rewrite IHn. split.
    + intros [E | [j [R E]]].
      * exists k. split; [lia | auto].
      * exists j. split; [lia | auto].
    + intros [j [R E]]. destruct (Z.eq_dec j k) as [->|N].
      * left. auto.
      * right. exists j. split; [lia | auto].
Qed.

Lemma grant_ok_intro : forall allow f i,
  0 <= F.i_cap_count i ->
  (forall j, 0 <= j < F.i_cap_count i -> F.allowed allow (F.cap_at f j) = true) ->
  F.grant_ok allow f i = true.
Proof.
  intros allow f i R H. unfold F.grant_ok. apply forallb_forall. intros x Hx.
  apply caps_from_In in Hx as [j [Rj E]]. subst x. apply H. lia.
Qed.

Lemma grant_ok_elim : forall allow f i j,
  0 <= j < F.i_cap_count i -> F.allowed allow (F.cap_at f j) = false ->
  F.grant_ok allow f i = false.
Proof.
  intros allow f i j R N. unfold F.grant_ok.
  destruct (forallb _ _) eqn:E; [|reflexivity].
  rewrite forallb_forall in E. rewrite <- N. symmetry. apply E.
  apply caps_from_In. exists j. split; [lia | reflexivity].
Qed.

(* The table after the first k capabilities have been written. *)
Definition upto_vals (f : list Z) (k n : Z) : list val :=
  map (fun c => Vint (Int.repr (if existsb (Z.eqb c) (F.caps_from f 0 (Z.to_nat k)) then 1 else 0)))
      (upto (Z.to_nat n)).

Lemma Zlength_upto_vals : forall f k n, 0 <= n -> Zlength (upto_vals f k n) = n.
Proof. intros. unfold upto_vals. rewrite Zlength_map, Zlength_upto, Z2Nat.id by lia. reflexivity. Qed.

Lemma Znth_upto_vals : forall (d : Inhabitant val) f k n x, 0 <= x < n ->
  @Znth val d x (upto_vals f k n) =
    Vint (Int.repr (if existsb (Z.eqb x) (F.caps_from f 0 (Z.to_nat k)) then 1 else 0)).
Proof.
  intros d f k n x R. unfold upto_vals. rewrite Znth_map.
  - rewrite Znth_upto; [reflexivity | rewrite Z2Nat.id by lia; lia].
  - rewrite Zlength_upto, Z2Nat.id by lia. lia.
Qed.

Lemma caps_from_snoc : forall f n k,
  F.caps_from f k (S n) = F.caps_from f k n ++ [F.cap_at f (k + Z.of_nat n)].
Proof.
  induction n; intros k.
  - cbn. repeat f_equal. lia.
  - change (F.caps_from f k (S (S n))) with (F.cap_at f k :: F.caps_from f (k + 1) (S n)).
    rewrite IHn. cbn [F.caps_from app].
    replace (k + 1 + Z.of_nat n) with (k + Z.of_nat (S n)) by lia. reflexivity.
Qed.

Lemma upto_vals_step : forall f k n, 0 <= k -> 0 <= F.cap_at f k < n ->
  upd_Znth (F.cap_at f k) (upto_vals f k n) (Vint (Int.repr 1)) = upto_vals f (k + 1) n.
Proof.
  intros f k n Hk Hc.
  assert (Sn : Z.to_nat (k + 1) = S (Z.to_nat k)) by lia.
  apply Znth_eq_ext.
  - rewrite upd_Znth_Zlength by (rewrite Zlength_upto_vals; lia). rewrite !Zlength_upto_vals by lia. reflexivity.
  - intros x Hx. rewrite upd_Znth_Zlength in Hx by (rewrite Zlength_upto_vals; lia).
    rewrite Zlength_upto_vals in Hx by lia.
    rewrite (Znth_upto_vals _ f (k + 1) n x) by lia.
    rewrite Sn, caps_from_snoc, existsb_app.
    replace (0 + Z.of_nat (Z.to_nat k)) with k by lia.
    cbn [existsb]. rewrite orb_false_r.
    destruct (Z.eq_dec x (F.cap_at f k)) as [E|N].
    + rewrite E, upd_Znth_same by (rewrite Zlength_upto_vals; lia).
      rewrite Z.eqb_refl, orb_true_r. reflexivity.
    + rewrite upd_Znth_diff by (rewrite ?Zlength_upto_vals; lia).
      rewrite Znth_upto_vals by lia.
      replace (x =? F.cap_at f k) with false by (symmetry; apply Z.eqb_neq; exact N).
      rewrite orb_false_r. reflexivity.
Qed.

Ltac use_ltu :=
  match goal with
  | H : Int64.ltu _ _ = true |- _ => rewrite ltu64 in H by (unfold two64; lia); apply Z.ltb_lt in H
  | H : Int64.ltu _ _ = false |- _ => rewrite ltu64 in H by (unfold two64; lia); apply Z.ltb_ge in H
  end.

Lemma body_nf_grant : semax_body Vprog Gprog3 f_nf_grant grant_spec.
Proof.
  start_function.
  rename H into B. rename H0 into Lm. rename H1 into Acc. rename H2 into BA. rename H3 into La.
  destruct (accepted_len l f i B Acc) as (Rc & Rn & Rd & Lf).
  change Ptrofs.max_signed with 9223372036854775807 in *.
  unfold F.data_off, F.code_off, F.header_bytes in Lf.
  pose proof (Zlength_nonneg allow) as La0.
  forward.
  forward.
  forward_while (EX k : Z,
    PROP (0 <= k <= F.i_cap_count i;
          forall j, 0 <= j < k -> F.allowed allow (F.cap_at f j) = true)
    LOCAL (temp _i (Vlong (Int64.repr k)); temp _file fp; temp _img ip; temp _allow ap;
           temp _granted g; temp _table_len (Vlong (Int64.repr (Zlength allow)));
           temp _count (Vlong (Int64.repr (F.i_cap_count i))))
    SEP (file_rep sh f fp; data_at ish t_image (image_vals i) ip; allow_rep ash allow ap;
         data_at_ Tsh (tarray tuchar (Zlength allow)) g)).
  - Exists 0. entailer!.
  - entailer!.
  - use_ltu.
    forward_call (fp, sh, f, k).
    { unfold F.header_bytes. lia. }
    pose proof (cap_range f k B) as Rcap.
    forward_if.
    + rewrite ltu64 in H1 by (unfold two64 in *; lia). apply Z.ltb_ge in H1.
      assert (NA : F.allowed allow (F.cap_at f k) = false).
      { unfold F.allowed. rewrite file_len_Zlength.
        destruct (Z.ltb_spec (F.cap_at f k) (Zlength allow)); [lia | reflexivity]. }
      assert (Den : F.grant_ok allow f i = false)
        by (apply (grant_ok_elim allow f i k); [lia | exact NA]).
      forward. rewrite Den. unfold grant_out. entailer!.
    + rewrite ltu64 in H1 by (unfold two64 in *; lia). apply Z.ltb_lt in H1.
      unfold allow_rep.
      forward.
      { rewrite Znth_file_vals by lia. entailer!. apply byte_tc; exact BA. }
      rewrite Znth_file_vals by lia.
      pose proof (F.byte_at_range allow (F.cap_at f k) BA) as Rb.
      forward.
      rewrite zext8, Z.mod_small by lia.
      forward_if.
      * rename H2 into Z0.
        assert (NA : F.allowed allow (F.cap_at f k) = false).
        { unfold F.allowed. rewrite Z0. apply andb_false_iff. right. reflexivity. }
        assert (Den : F.grant_ok allow f i = false)
          by (apply (grant_ok_elim allow f i k); [lia | exact NA]).
        forward. rewrite Den. unfold grant_out, allow_rep. entailer!.
      * rename H2 into NZ.
        forward.
        Exists (k + 1). unfold allow_rep. entailer!.
        intros j R. destruct (Z.eq_dec j k) as [->|N].
        -- unfold F.allowed. rewrite file_len_Zlength. apply andb_true_iff. split.
           ++ apply Z.ltb_lt. lia.
           ++ apply negb_true_iff, Z.eqb_neq. exact NZ.
        -- apply H0. lia.
  - use_ltu.
    assert (k = F.i_cap_count i) by lia. subst k.
    assert (OK : F.grant_ok allow f i = true) by (apply grant_ok_intro; [lia | exact H0]).
    forward.
    forward_while (EX k : Z,
      PROP (0 <= k <= Zlength allow)
      LOCAL (temp _i (Vlong (Int64.repr k)); temp _file fp; temp _img ip; temp _allow ap;
             temp _granted g; temp _table_len (Vlong (Int64.repr (Zlength allow)));
             temp _count (Vlong (Int64.repr (F.i_cap_count i))))
      SEP (file_rep sh f fp; data_at ish t_image (image_vals i) ip; allow_rep ash allow ap;
           data_at Tsh (tarray tuchar (Zlength allow)) (prefix_vals (fun _ => 0) k (Zlength allow)) g)).
    + Exists 0. entailer!. rewrite prefix_empty by lia. rewrite data_at__eq. apply derives_refl.
    + entailer!.
    + use_ltu.
      forward.
      forward.
      Exists (k + 1). entailer!.
      rewrite <- (prefix_step (fun _ => 0)) by lia. apply derives_refl.
    + use_ltu.
      assert (k = Zlength allow) by lia. subst k.
      rewrite prefix_full by lia.
      forward.
      forward_while (EX k : Z,
        PROP (0 <= k <= F.i_cap_count i)
        LOCAL (temp _i (Vlong (Int64.repr k)); temp _file fp; temp _img ip; temp _allow ap;
               temp _granted g; temp _table_len (Vlong (Int64.repr (Zlength allow)));
               temp _count (Vlong (Int64.repr (F.i_cap_count i))))
        SEP (file_rep sh f fp; data_at ish t_image (image_vals i) ip; allow_rep ash allow ap;
             data_at Tsh (tarray tuchar (Zlength allow)) (upto_vals f k (Zlength allow)) g)).
      * Exists 0. entailer!.
      * entailer!.
      * use_ltu.
        forward_call (fp, sh, f, k).
        { unfold F.header_bytes. lia. }
        assert (Rcap : 0 <= F.cap_at f k < Zlength allow).
        { specialize (H0 k ltac:(lia)). unfold F.allowed in H0. rewrite file_len_Zlength in H0.
          apply andb_true_iff in H0. destruct H0 as [H0 _]. apply Z.ltb_lt in H0.
          pose proof (cap_range f k B). lia. }
        forward.
        forward.
        Exists (k + 1). entailer!.
        rewrite <- upto_vals_step by lia. apply derives_refl.
      * use_ltu.
        assert (k = F.i_cap_count i) by lia. subst k.
        forward.
        rewrite OK. unfold grant_out, table_vals, upto_vals, F.requested. entailer!.
Qed.

(* Every function in nf_file.c, against one list of specifications. *)
Definition file_specs : funspecs :=
  ltac:(old_with_library prog [le32_spec; le64_spec; cap_at_spec; caps_sorted_spec; parse_spec; grant_spec; init_mem_spec]).

Lemma all_file_functions_correct {Espec : OracleKind} :
  semax_func Vprog file_specs (Genv.globalenv prog) (prog_funct prog) file_specs.
Proof.
  unfold file_specs.
  change (prog_funct prog) with (prog_funct' global_definitions).
  prove_semax_prog_setup_globalenv.
  cbv [global_definitions prog_funct'].
  semax_func_cons body_nf_le32.
  semax_func_cons body_nf_le64.
  semax_func_cons body_nf_cap_at.
  semax_func_cons body_nf_caps_sorted.
  semax_func_cons body_nf_parse.
  semax_func_cons body_nf_grant.
  semax_func_cons body_nf_init_mem.
Qed.
