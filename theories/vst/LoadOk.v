(* Joins the loader to the VM: what a loaded file becomes satisfies prog_ok, the
   assumption every proof about nf_step starts from. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahr.vst.Rep.
Require NanoFahr.File.
Module F := NanoFahr.File.

(* The table nf_grant writes. *)
Definition grant_table (f : list Z) (i : F.Image) (n : Z) : list Z :=
  map (fun c => if F.requested f i c then 1 else 0) (upto (Z.to_nat n)).

(* The hypotheses are what the embedder chooses: how large a table and how much memory,
   and that nf_grant said yes. The rest follows from the file being accepted. *)
Theorem loaded_prog_ok : forall lim f i allow (l : layout),
  F.all_bytes f -> Zlength f <= Ptrofs.max_signed ->
  F.parse lim f = F.Accepted i ->
  F.i_mem_size i <= Ptrofs.max_signed -> F.i_io_cap i <= Ptrofs.max_signed ->
  Zlength allow <= Ptrofs.max_signed ->
  F.grant_ok allow f i = true ->
  l_granted_len l = Zlength allow ->
  l_table l = grant_table f i (Zlength allow) ->
  prog_ok (F.loaded_prog f i) l.
Proof.
  intros lim f i allow l B Lf P Lm Li La G Gl Gt.
  destruct (F.parse_accepted lim f i B P) as (R0 & R1 & R2 & R3 & R4 & Len & _).
  unfold F.data_off, F.code_off, F.header_bytes in Len.
  unfold F.file_len in Len. rewrite <- Zlength_correct in Len.
  change Ptrofs.max_signed with 9223372036854775807 in *.
  pose proof (Zlength_nonneg allow) as A0.
  assert (Tlen : Zlength (l_table l) = Zlength allow).
  { rewrite Gt. unfold grant_table. rewrite Zlength_map, Zlength_upto, Z2Nat.id by lia. reflexivity. }
  unfold prog_ok. cbn [F.loaded_prog M.code_len M.mem_size M.io_cap M.code_byte M.granted].
  change Ptrofs.max_signed with 9223372036854775807.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
  - lia.
  - lia.
  - lia.
  - lia.
  - intros x _. pose proof (F.byte_at_range f (F.code_off i + x) B). rep_lia.
  - apply Forall_forall. intros x Hx. rewrite Gt in Hx. unfold grant_table in Hx.
    apply in_map_iff in Hx. destruct Hx as [c [E _]]. subst x.
    destruct (F.requested f i c); rep_lia.
  - intros c.
    assert (Zt : 0 <= c < Zlength allow ->
              Znth c (l_table l) = if F.requested f i c then 1 else 0).
    { intro R. rewrite Gt. unfold grant_table. rewrite Znth_map.
      - rewrite Znth_upto; [reflexivity | rewrite Z2Nat.id by lia; lia].
      - rewrite Zlength_upto, Z2Nat.id by lia. lia. }
    rewrite Gl.
    destruct (F.requested f i c) eqn:Rq.
    + assert (Al : F.allowed allow c = true).
      { apply (F.grant_within_allowed allow f i c G). exact Rq. }
      unfold F.allowed, F.file_len in Al. rewrite <- Zlength_correct in Al.
      apply andb_true_iff in Al. destruct Al as [Al _]. apply Z.ltb_lt in Al.
      pose proof (F.requested_range f i c B Rq) as C0.
      replace (andb (0 <=? c) (c <? Zlength allow)) with true
        by (symmetry; apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      rewrite Zt by lia. reflexivity.
    + destruct (andb (0 <=? c) (c <? Zlength allow)) eqn:In; [|reflexivity].
      apply andb_true_iff in In. destruct In as [I0 I1].
      apply Z.leb_le in I0. apply Z.ltb_lt in I1.
      rewrite Zt by lia. reflexivity.
  - lia.
Qed.

(* The bytes nf_step reads as code are the code section of the file, so an embedder that
   points code at file + code_off gets exactly code_rep of the loaded program. *)
Theorem loaded_code_vals : forall lim f i,
  F.all_bytes f -> F.parse lim f = F.Accepted i ->
  code_vals (F.loaded_prog f i) =
  map (fun x => Vint (Int.repr x)) (sublist (F.code_off i) (F.data_off i) f).
Proof.
  intros lim f i B P.
  destruct (F.parse_accepted lim f i B P) as (R0 & _ & _ & R3 & R4 & Len & _).
  unfold F.file_len in Len. rewrite <- Zlength_correct in Len.
  assert (DO : F.data_off i = F.code_off i + 8 * F.i_code_len i) by reflexivity.
  assert (C0 : 0 <= F.code_off i) by (unfold F.code_off, F.header_bytes; lia).
  unfold code_vals. cbn [F.loaded_prog M.code_len M.code_byte].
  assert (Ls : Zlength (sublist (F.code_off i) (F.data_off i) f) = F.i_code_len i * 8).
  { rewrite Zlength_sublist by lia. lia. }
  apply Znth_eq_ext.
  - rewrite !Zlength_map, Zlength_upto, Z2Nat.id by lia. rewrite Ls. reflexivity.
  - intros k Hk. rewrite Zlength_map, Zlength_upto, Z2Nat.id in Hk by lia.
    rewrite !Znth_map.
    2: { rewrite Ls. lia. }
    2: { rewrite Zlength_upto, Z2Nat.id by lia. lia. }
    rewrite Znth_upto by (rewrite Z2Nat.id by lia; lia).
    rewrite Znth_sublist by lia.
    unfold F.byte_at, Znth.
    destruct (Z_lt_dec (k + F.code_off i) 0); [lia|].
    do 3 f_equal. lia.
Qed.
