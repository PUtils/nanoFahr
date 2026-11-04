(* nf_sys_run: a whole schedule, against sys_run. The postcondition is what sys_run computes
   for every instance, so everything proved about sys_run holds of the C. In particular
   non_interference, stated for the C at the end of this file. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Host NanoFahr.vst.Io NanoFahr.vst.VmStep NanoFahr.vst.System.
Require NanoFahr.Theorems NanoFahr.Invariants.
Require Import VST.msl.iter_sepcon.
Import NanoFahr.Machine (Prog, State).

Section SysRun.

Variable W : Type.
Variable host : S.Hosts W.
Variable world_rep : val -> W -> mpred.

(* Everything one instance owns. The host's world is separate, because instances share it. *)
Definition inst_rep (insts : val) (progs : Z -> Prog) (ls : Z -> layout)
                    (shc shg : Z -> share) (ss : Z -> State) (j : Z) : mpred :=
  (data_at Tsh t_instance (instance_vals (progs j) (ls j) (ss j)) (element insts j) *
  mem_rep (progs j) (l_mem (ls j)) (ss j) *
  data_at (shc j) (tarray tuchar (M.code_len (progs j) * 8)) (code_vals (progs j)) (l_code (ls j)) *
  data_at (shg j) (tarray tuchar (l_granted_len (ls j))) (table_vals (ls j)) (l_granted (ls j)) *
  func_ptr' (host_fn_spec W host world_rep) (l_host (ls j)) *
  data_at_ Tsh (tarray tuchar (M.io_cap (progs j))) (l_io_buf (ls j)) *
  func_ptr' (host_io_fn_spec W host world_rep) (l_host_io (ls j)))%logic.

Definition sched_vals (sched : list Z) : list val :=
  map (fun i => Vlong (Int64.repr i)) sched.

Definition sys_ok (count : Z) (progs : Z -> Prog) (ls : Z -> layout) (shc shg : Z -> share)
                  (ctx : val) : Prop :=
  forall j, 0 <= j < count ->
    readable_share (shc j) /\ readable_share (shg j) /\ prog_ok (progs j) (ls j) /\
    l_ctx (ls j) = ctx.

Definition sys_run_spec :=
  DECLARE _nf_sys_run
  WITH insts : val, count : Z, sp : val, shs : share, sched : list Z,
       progs : Z -> Prog, ls : Z -> layout, shc : Z -> share, shg : Z -> share,
       ss : Z -> State, w : W, ctx : val
  PRE [ tptr t_instance, tulong, tptr tulong, tulong ]
    PROP (readable_share shs; isptr insts; is_pointer_or_null ctx;
          0 <= count; count <= Ptrofs.max_signed / sizeof t_instance;
          Zlength sched <= Ptrofs.max_signed;
          Forall (fun i => 0 <= i < count) sched;
          sys_ok count progs ls shc shg ctx;
          forall j, 0 <= j < count -> vm_step_pre (ss j))
    PARAMS (insts; Vlong (Int64.repr count); sp; Vlong (Int64.repr (Zlength sched)))
    SEP (data_at shs (tarray tulong (Zlength sched)) (sched_vals sched) sp;
         iter_sepcon (inst_rep insts progs ls shc shg ss) (upto (Z.to_nat count));
         world_rep ctx w)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr 0))
    SEP (data_at shs (tarray tulong (Zlength sched)) (sched_vals sched) sp;
         iter_sepcon (inst_rep insts progs ls shc shg (fst (S.sys_run F host progs sched ss w)))
                     (upto (Z.to_nat count));
         world_rep ctx (snd (S.sys_run F host progs sched ss w))).

Definition Gprog9 : funspecs :=
  ltac:(with_library prog [sys_step_spec W host world_rep; sys_run_spec]).

Lemma in_upto : forall n x, In x (upto n) <-> 0 <= x < Z.of_nat n.
Proof.
  induction n; intro x; cbn [upto In].
  - split; [tauto | lia].
  - rewrite in_map_iff. split.
    + intros [E | [y [E R]]]; [lia|]. apply IHn in R. lia.
    + intro R. destruct (Z.eq_dec x 0) as [->|N]; [left; reflexivity|].
      right. exists (x - 1). split; [lia | apply IHn; lia].
Qed.

Lemma nodup_succ : forall l, NoDup l -> NoDup (map Z.succ l).
Proof.
  induction l as [|a l IH]; intro ND; cbn [map]; constructor.
  - inversion ND; subst. rewrite in_map_iff. intros [y [E R]].
    assert (y = a) by lia. subst. contradiction.
  - inversion ND; subst. apply IH. assumption.
Qed.

Lemma nodup_upto : forall n, NoDup (upto n).
Proof.
  induction n; cbn [upto]; constructor.
  - rewrite in_map_iff. intros [y [E R]]. apply in_upto in R. lia.
  - apply nodup_succ, IHn.
Qed.

Lemma filter_absent : forall l i, ~ In i l -> filter (fun x => negb (x =? i)) l = l.
Proof.
  induction l as [|a l IH]; intros i H; [reflexivity|].
  cbn [filter]. replace (a =? i) with false.
  - cbn [negb]. f_equal. apply IH. intro X. apply H. right. exact X.
  - symmetry. apply Z.eqb_neq. intro E. apply H. left. exact E.
Qed.

(* One instance out of the list, and the rest. *)
Lemma iter_pick : forall l (f : Z -> mpred) i, NoDup l -> In i l ->
  iter_sepcon f l = (f i * iter_sepcon f (filter (fun x => negb (x =? i)) l))%logic.
Proof.
  induction l as [|a l IH]; intros f i ND H; [destruct H|].
  inversion ND; subst. cbn [iter_sepcon filter].
  destruct (Z.eq_dec a i) as [->|N].
  - rewrite Z.eqb_refl. cbn [negb]. rewrite filter_absent by assumption. reflexivity.
  - replace (a =? i) with false by (symmetry; apply Z.eqb_neq; exact N). cbn [negb iter_sepcon].
    destruct H as [E | H]; [congruence|].
    rewrite (IH f i) by assumption.
    rewrite <- !sepcon_assoc. rewrite (sepcon_comm (f a) (f i)). reflexivity.
Qed.

Definition update (ss : Z -> State) (i : Z) (s' : State) : Z -> State :=
  fun j => if j =? i then s' else ss j.

Lemma inst_rep_other : forall insts progs ls shc shg ss i s' x, x <> i ->
  inst_rep insts progs ls shc shg (update ss i s') x = inst_rep insts progs ls shc shg ss x.
Proof.
  intros. unfold inst_rep, update. replace (x =? i) with false by (symmetry; apply Z.eqb_neq; auto).
  reflexivity.
Qed.

Lemma iter_update : forall insts progs ls shc shg ss i s' n, 0 <= i < Z.of_nat n ->
  iter_sepcon (inst_rep insts progs ls shc shg (update ss i s')) (upto n) =
  (inst_rep insts progs ls shc shg (update ss i s') i *
   iter_sepcon (inst_rep insts progs ls shc shg ss) (filter (fun x => negb (x =? i)) (upto n)))%logic.
Proof.
  intros. rewrite (iter_pick (upto n) _ i) by (apply nodup_upto || (apply in_upto; lia)).
  f_equal. apply iter_sepcon_func_strong. intros x Hx.
  apply filter_In in Hx. destruct Hx as [_ Hx]. apply negb_true_iff, Z.eqb_neq in Hx.
  apply inst_rep_other. exact Hx.
Qed.

Lemma sys_run_snoc : forall l progs ss w i,
  S.sys_run F host progs (l ++ [i]) ss w =
  (update (fst (S.sys_run F host progs l ss w)) i
     (fst (S.step F host (progs i) (fst (S.sys_run F host progs l ss w) i) (snd (S.sys_run F host progs l ss w)))),
   snd (S.step F host (progs i) (fst (S.sys_run F host progs l ss w) i) (snd (S.sys_run F host progs l ss w)))).
Proof.
  induction l as [|a l IH]; intros progs ss w i.
  - cbn [app S.sys_run fst snd]. unfold S.sys_step.
    destruct (S.step F host (progs i) (ss i) w) as [s' w'] eqn:E. reflexivity.
  - cbn [app S.sys_run]. destruct (S.sys_step F host progs ss w a) as [ss' w'].
    apply IH.
Qed.

Lemma step_keeps_pre : forall p l st w, prog_ok p l -> vm_step_pre st ->
  vm_step_pre (fst (S.step F host p st w)).
Proof.
  intros p l st w [C _] [Wf [Pc Fu]].
  pose proof (NanoFahr.Invariants.step_preserves_wf F W host p st w Wf) as Wf'.
  pose proof (NanoFahr.Invariants.step_pc_fuel F W host p st w) as [A B].
  refine (conj Wf' (conj _ _)).
  - unfold two64 in *. destruct A as [A | A]; lia.
  - lia.
Qed.

Lemma Znth_sched : forall (d : Inhabitant val) sched k, 0 <= k < Zlength sched ->
  @Znth val d k (sched_vals sched) = Vlong (Int64.repr (Znth k sched)).
Proof.
  intros d sched k R. unfold sched_vals. rewrite Znth_map by exact R. reflexivity.
Qed.

Lemma body_nf_sys_run : semax_body Vprog Gprog9 f_nf_sys_run sys_run_spec.
Proof.
  start_function.
  rename H into Ip. rename H0 into Ctx. rename H1 into C0. rename H2 into C1. rename H3 into Ls.
  rename H4 into Rng. rename H5 into Ok. rename H6 into Pre.
  assert (Lsn : 0 <= Zlength sched) by apply Zlength_nonneg.
  assert (Cn : count < two64).
  { assert (Sz : 0 < sizeof t_instance) by (compute; reflexivity).
    assert (D : Ptrofs.max_signed / sizeof t_instance <= Ptrofs.max_signed) by (apply Z.div_le_upper_bound; [lia | change Ptrofs.max_signed with 9223372036854775807; nia]).
    unfold two64. rep_lia. }
  assert (Ln : Zlength sched < two64) by (unfold two64 in *; rep_lia).
  forward.
  forward_while (EX k : Z,
    PROP (0 <= k <= Zlength sched;
          forall j, 0 <= j < count ->
            vm_step_pre (fst (S.sys_run F host progs (sublist 0 k sched) ss w) j))
    LOCAL (temp _k (Vlong (Int64.repr k)); temp _insts insts; temp _count (Vlong (Int64.repr count));
           temp _sched sp; temp _sched_len (Vlong (Int64.repr (Zlength sched))))
    SEP (data_at shs (tarray tulong (Zlength sched)) (sched_vals sched) sp;
         iter_sepcon (inst_rep insts progs ls shc shg (fst (S.sys_run F host progs (sublist 0 k sched) ss w)))
                     (upto (Z.to_nat count));
         world_rep ctx (snd (S.sys_run F host progs (sublist 0 k sched) ss w)))).
  - Exists 0. rewrite sublist_nil. cbn [S.sys_run fst snd]. entailer!.
  - entailer!.
  - rewrite ltu64 in HRE by (unfold two64 in *; lia). apply Z.ltb_lt in HRE.
    forward.
    { rewrite Znth_sched by lia. entailer!. }
    rewrite Znth_sched by lia.
    set (i := Znth k sched).
    assert (Ri : 0 <= i < count) by (apply (proj1 (Forall_Znth _ _)) with (i := k) in Rng; [exact Rng | lia]).
    set (st := fst (S.sys_run F host progs (sublist 0 k sched) ss w)).
    set (wk := snd (S.sys_run F host progs (sublist 0 k sched) ss w)).
    destruct (Ok i Ri) as (Sc & Sg & Pk & Ec).
    rewrite (iter_pick (upto (Z.to_nat count)) _ i)
      by (apply nodup_upto || (apply in_upto; rewrite Z2Nat.id; lia)).
    Intros.
    gather_SEP 1 3.
    replace_SEP 0
      (if zlt i count
       then data_at Tsh t_instance (instance_vals (progs i) (ls i) (st i)) (element insts i) *
            mem_rep (progs i) (l_mem (ls i)) (st i) *
            data_at (shc i) (tarray tuchar (M.code_len (progs i) * 8)) (code_vals (progs i)) (l_code (ls i)) *
            data_at (shg i) (tarray tuchar (l_granted_len (ls i))) (table_vals (ls i)) (l_granted (ls i)) *
            func_ptr' (host_fn_spec W host world_rep) (l_host (ls i)) *
            data_at_ Tsh (tarray tuchar (M.io_cap (progs i))) (l_io_buf (ls i)) *
            func_ptr' (host_io_fn_spec W host world_rep) (l_host_io (ls i)) *
            world_rep (l_ctx (ls i)) wk
       else emp)%logic.
    { rewrite if_true by lia. rewrite Ec. unfold inst_rep. entailer!. }
    assert (Pi : vm_step_pre (st i)) by (apply H0; exact Ri).
    assert (Sz : 0 <= i < two64) by (unfold two64 in *; lia).
    forward_call (insts, count, i, shc i, shg i, progs i, ls i, st i, wk).
    rewrite !if_true by lia.
    Intros.
    forward_if.
    { discriminate H1. }
    forward.
    assert (Hk : sublist 0 (k + 1) sched = sublist 0 k sched ++ [i]).
    { unfold i. rewrite (sublist_split 0 k (k + 1)) by lia. rewrite sublist_len_1 by lia. reflexivity. }
    set (s' := fst (S.step F host (progs i) (st i) wk)).
    set (w' := snd (S.step F host (progs i) (st i) wk)).
    assert (R1 : S.sys_run F host progs (sublist 0 (k + 1) sched) ss w = (update st i s', w')).
    { rewrite Hk, sys_run_snoc. reflexivity. }
    Exists (k + 1). rewrite R1. cbn [fst snd].
    rewrite iter_update by (rewrite Z2Nat.id; lia).
    entailer!.
    + intros j Rj. unfold update. destruct (j =? i) eqn:E.
      * apply Z.eqb_eq in E. subst j. eapply step_keeps_pre; [exact Pk | exact Pi].
      * apply H0. exact Rj.
    + unfold inst_rep, update. rewrite Z.eqb_refl. unfold s', w'. cancel.
  - rewrite ltu64 in HRE by (unfold two64 in *; lia). apply Z.ltb_ge in HRE.
    assert (k = Zlength sched) by lia. subst k.
    rewrite sublist_same by lia.
    forward.
Qed.

(* non_interference, for the C. When nf_sys_run has run a schedule on two systems that agree
   on instance i, and no other instance in either holds a capability, everything instance i
   owns in C memory is described identically, down to its bytes, and so is the world. *)
Theorem c_non_interference : forall insts ls shc shg sched progs1 progs2 ss1 ss2 w i,
  progs1 i = progs2 i ->
  ss1 i = ss2 i ->
  (forall j c, j <> i -> M.granted (progs1 j) c = false) ->
  (forall j c, j <> i -> M.granted (progs2 j) c = false) ->
  inst_rep insts progs1 ls shc shg (fst (S.sys_run F host progs1 sched ss1 w)) i =
  inst_rep insts progs2 ls shc shg (fst (S.sys_run F host progs2 sched ss2 w)) i /\
  snd (S.sys_run F host progs1 sched ss1 w) = snd (S.sys_run F host progs2 sched ss2 w).
Proof.
  intros insts ls shc shg sched progs1 progs2 ss1 ss2 w i Hp Hs H1 H2.
  destruct (NanoFahr.Theorems.non_interference F W host sched progs1 progs2 ss1 ss2 w i Hp Hs H1 H2) as [A B].
  split; [|exact B].
  unfold inst_rep. rewrite A, Hp. reflexivity.
Qed.

End SysRun.
