(* The security theorems of the first milestone. Each holds for every program,
   including malformed ones, with no well-formedness assumption on the code. *)

From Stdlib Require Import ZArith Bool Lia List.
From NanoFahr Require Import Machine Step.
Open Scope Z_scope.

Section Theorems.

Variable fo : FloatOps.
Variable W : Type.
Variable host : Hosts W.

Local Abbreviation step := (step fo host).
Local Abbreviation exec := (exec fo host).
Local Abbreviation run := (run fo host).
Local Abbreviation sys_step := (sys_step fo host).
Local Abbreviation sys_run := (sys_run fo host).

Ltac split_ifs :=
  repeat match goal with
  | |- context [if ?c then _ else _] => destruct c eqn:?
  | |- context [let (_, _) := ?e in _] => destruct e eqn:?
  end.

Lemma goto_mem : forall p r m s t, mem (goto p r m s t) = m.
Proof. intros. unfold goto. split_ifs; reflexivity. Qed.

Lemma goto_fuel : forall p r m s t, fuel (goto p r m s t) = fuel s.
Proof. intros. unfold goto. split_ifs; reflexivity. Qed.

Lemma goto_running : forall p r m s t,
  stat (goto p r m s t) = Running -> 0 <= pc (goto p r m s t) < code_len p.
Proof.
  intros p r m s t H. unfold goto in *.
  destruct ((0 <=? t) && (t <? code_len p)) eqn:E; [|discriminate].
  apply andb_true_iff in E. destruct E as [E1 E2].
  apply Z.leb_le in E1. apply Z.ltb_lt in E2. simpl. lia.
Qed.

(* ---- Memory confinement ---------------------------------------------------
   A step never changes a byte outside this instance's memory block. *)

Lemma mem_write_outside : forall p m ea n v x,
  in_bounds p ea n = true -> n >= 0 ->
  (x < 0 \/ x >= mem_size p) ->
  mem_write m ea n v x = m x.
Proof.
  intros p m ea n v x B Hn Hx. unfold mem_write, in_bounds in *.
  apply andb_true_iff in B. destruct B as [B1 B2].
  apply Z.leb_le in B1. apply Z.leb_le in B2.
  destruct ((ea <=? x) && (x <? ea + n)) eqn:E; [|reflexivity].
  apply andb_true_iff in E. destruct E as [E1 E2].
  apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.

(* hostio writes only inside the block: its output range was checked against the
   limit, and what it writes is no longer than the limit. *)
Lemma write_bytes_outside : forall p m a lim bs x,
  in_bounds p a lim = true -> Z.of_nat (length bs) <= lim ->
  (x < 0 \/ x >= mem_size p) ->
  write_bytes m a bs x = m x.
Proof.
  intros p m a lim bs x B Hn Hx. unfold write_bytes, in_bounds in *.
  apply andb_true_iff in B. destruct B as [B1 B2].
  apply Z.leb_le in B1. apply Z.leb_le in B2.
  destruct ((a <=? x) && (x <? a + Z.of_nat (length bs))) eqn:E; [|reflexivity].
  apply andb_true_iff in E. destruct E as [E1 E2].
  apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.

Lemma exec_mem_outside : forall p s w i x,
  (x < 0 \/ x >= mem_size p) ->
  mem (fst (exec p s w i)) x = mem s x.
Proof.
  intros p s w i x Hx. destruct i; unfold exec; cbn zeta;
    split_ifs; cbn [fst]; try rewrite goto_mem; try reflexivity.
  (* the two Store cases, then the hostio write *)
  - eapply mem_write_outside; eauto; destruct w0; cbn; lia.
  - match goal with
    | H : negb (in_bounds _ _ _ && in_bounds _ _ _) = false |- _ =>
        apply negb_false_iff, andb_true_iff in H; destruct H as [_ Bo]
    end.
    eapply write_bytes_outside; [ exact Bo | apply Z.ltb_ge; assumption | exact Hx ].
Qed.

Theorem memory_confinement : forall p s w x,
  (x < 0 \/ x >= mem_size p) ->
  mem (fst (step p s w)) x = mem s x.
Proof.
  intros p s w x Hx. unfold step.
  destruct (stat s); try reflexivity.
  split_ifs; try reflexivity.
  destruct (fetch p (pc s)); [|reflexivity].
  apply exec_mem_outside with (s := mkState (regs s) (mem s) (pc s) (fuel s - step_cost p (pc s)) Running).
  exact Hx.
Qed.

(* A memory access at an address outside the block traps, with registers, memory
   and the world all unchanged. *)
Theorem out_of_bounds_traps : forall p s w wd a b imm,
  stat s = Running -> fuel s >= step_cost p (pc s) -> 0 <= pc s < code_len p ->
  (fetch p (pc s) = Some (Load wd a b imm) \/ fetch p (pc s) = Some (Store wd a b imm)) ->
  in_bounds p (wrap (regs s b + sext32 imm)) (width_bytes wd) = false ->
  stat (fst (step p s w)) = Trapped MemFault /\
  mem (fst (step p s w)) = mem s /\
  regs (fst (step p s w)) = regs s /\
  snd (step p s w) = w.
Proof.
  intros p s w wd a b imm HR HF HP HI HB. unfold step. rewrite HR.
  assert (E1 : (fuel s <? step_cost p (pc s)) = false) by (apply Z.ltb_ge; lia).
  rewrite E1.
  assert (E2 : negb ((0 <=? pc s) && (pc s <? code_len p)) = false).
  { apply negb_false_iff, andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
  rewrite E2.
  destruct HI as [HI|HI]; rewrite HI; unfold exec; cbn [regs mem pc]; rewrite HB; auto.
Qed.

(* ---- Control flow ---------------------------------------------------------
   Whatever the program does, a machine that is still Running has a pc inside
   the code. This is not control-flow integrity in the usual sense: jr may still
   reach any instruction. *)

Lemma exec_pc : forall p s w i,
  stat s = Running -> 0 <= pc s < code_len p ->
  stat (fst (exec p s w i)) = Running ->
  0 <= pc (fst (exec p s w i)) < code_len p.
Proof.
  intros p s w i HR HP. destruct i; unfold exec; cbn zeta; split_ifs; cbn [fst];
    try (intro; apply goto_running; assumption);
    intro H; unfold with_stat in H; cbn in H; discriminate.
Qed.

Theorem pc_stays_in_code : forall p s w,
  stat (fst (step p s w)) = Running ->
  stat s = Running /\ 0 <= pc (fst (step p s w)) < code_len p.
Proof.
  intros p s w. unfold step.
  destruct (stat s) eqn:ES; cbn [fst]; try (intro H; rewrite ES in H; discriminate).
  destruct (fuel s <? step_cost p (pc s)); [cbn; discriminate|].
  destruct (negb ((0 <=? pc s) && (pc s <? code_len p))) eqn:E; [cbn; discriminate|].
  apply negb_false_iff, andb_true_iff in E. destruct E as [E1 E2].
  apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  destruct (fetch p (pc s)) as [i|]; cbn [fst]; [|cbn; discriminate].
  intro H. split; [reflexivity|].
  apply exec_pc; [reflexivity|cbn; lia|exact H].
Qed.

(* ---- Capability safety ----------------------------------------------------
   The host's world changes only when the current instruction is a Host call
   whose capability this program was granted. *)

Lemma exec_world : forall p s w i,
  snd (exec p s w i) = w \/
  exists cap, (i = Host cap \/ i = HostIo cap) /\ granted p cap = true.
Proof.
  intros p s w i. destruct i; unfold exec; cbn zeta; split_ifs; cbn [snd]; auto.
  all: right; eexists; split; [ first [left; reflexivity | right; reflexivity]
                              | first [ assumption | apply negb_false_iff; assumption ] ].
Qed.

Theorem capability_safety : forall p s w,
  snd (step p s w) = w \/
  (stat s = Running /\ fuel s >= step_cost p (pc s) /\ 0 <= pc s < code_len p /\
   exists cap, (fetch p (pc s) = Some (Host cap) \/ fetch p (pc s) = Some (HostIo cap)) /\
               granted p cap = true).
Proof.
  intros p s w. unfold step.
  destruct (stat s) eqn:ES; cbn [snd]; auto.
  destruct (fuel s <? step_cost p (pc s)) eqn:F; cbn [snd]; auto.
  destruct (negb ((0 <=? pc s) && (pc s <? code_len p))) eqn:E; cbn [snd]; auto.
  apply negb_false_iff, andb_true_iff in E. destruct E as [E1 E2].
  apply Z.leb_le in E1. apply Z.ltb_lt in E2. apply Z.ltb_ge in F.
  destruct (fetch p (pc s)) as [i|] eqn:FE; cbn [snd]; auto.
  destruct (exec_world p (mkState (regs s) (mem s) (pc s) (fuel s - step_cost p (pc s)) Running) w i)
    as [H|[cap [H1 H2]]]; auto.
  right. repeat split; try lia; try reflexivity.
  exists cap. split; [ destruct H1; subst; auto | exact H2 ].
Qed.

(* ---- Termination ----------------------------------------------------------
   Every executed step burns what its instruction costs, and fuel bounds the run. *)

Lemma exec_fuel : forall p s w i, fuel (fst (exec p s w i)) = fuel s.
Proof.
  intros p s w i. destruct i; unfold exec; cbn zeta; split_ifs; cbn [fst];
    try rewrite goto_fuel; reflexivity.
Qed.

Theorem fuel_decreases : forall p s w,
  stat s = Running -> fuel s >= step_cost p (pc s) ->
  fuel (fst (step p s w)) = fuel s - step_cost p (pc s).
Proof.
  intros p s w HR HF. unfold step. rewrite HR.
  assert (E : (fuel s <? step_cost p (pc s)) = false) by (apply Z.ltb_ge; lia). rewrite E.
  split_ifs; try reflexivity.
  destruct (fetch p (pc s)); [|reflexivity].
  apply exec_fuel with (s := mkState (regs s) (mem s) (pc s) (fuel s - step_cost p (pc s)) Running).
Qed.

Lemma step_stopped : forall p s w, stat s <> Running -> step p s w = (s, w).
Proof.
  intros p s w H. unfold step.
  destruct (stat s); try reflexivity. contradiction.
Qed.

Lemma run_stopped : forall n p s w, stat s <> Running -> run n p s w = (s, w).
Proof.
  induction n; intros p s w H; cbn; [reflexivity|].
  rewrite step_stopped by exact H. apply IHn. exact H.
Qed.

Lemma run_S : forall n p s w,
  run (S n) p s w = let (s', w') := step p s w in run n p s' w'.
Proof. reflexivity. Qed.

Lemma no_fuel_stops : forall p s w,
  stat s = Running -> fuel s < step_cost p (pc s) -> step p s w = (with_stat s OutOfFuel, w).
Proof.
  intros p s w HR HF. unfold step. rewrite HR.
  replace (fuel s <? step_cost p (pc s)) with true by (symmetry; apply Z.ltb_lt; exact HF).
  reflexivity.
Qed.

Lemma termination_le : forall n p s w,
  fuel s <= Z.of_nat n ->
  stat (fst (run (S n) p s w)) <> Running.
Proof.
  induction n; intros p s w HF.
  - rewrite run_S. destruct (stat s) eqn:ES.
    + pose proof (step_cost_pos p (pc s)) as C.
      rewrite no_fuel_stops by (try exact ES; lia). cbn. discriminate.
    + rewrite step_stopped by (rewrite ES; discriminate). cbn. rewrite ES. discriminate.
    + rewrite step_stopped by (rewrite ES; discriminate). cbn. rewrite ES. discriminate.
    + rewrite step_stopped by (rewrite ES; discriminate). cbn. rewrite ES. discriminate.
  - rewrite run_S. destruct (stat s) eqn:ES.
    + pose proof (step_cost_pos p (pc s)) as C.
      destruct (Z_lt_dec (fuel s) (step_cost p (pc s))) as [Lt|Ge].
      * rewrite no_fuel_stops by assumption.
        rewrite run_stopped by (cbn; discriminate). cbn. discriminate.
      * assert (Hf : fuel s >= step_cost p (pc s)) by lia.
        pose proof (fuel_decreases p s w ES Hf) as FD.
        destruct (step p s w) as [s' w'] eqn:E. cbn [fst] in FD.
        destruct (stat s') eqn:ES'.
        -- apply IHn. lia.
        -- rewrite run_stopped by (rewrite ES'; discriminate). cbn. rewrite ES'. discriminate.
        -- rewrite run_stopped by (rewrite ES'; discriminate). cbn. rewrite ES'. discriminate.
        -- rewrite run_stopped by (rewrite ES'; discriminate). cbn. rewrite ES'. discriminate.
    + rewrite step_stopped by (rewrite ES; discriminate).
      rewrite run_stopped by (rewrite ES; discriminate). cbn. rewrite ES. discriminate.
    + rewrite step_stopped by (rewrite ES; discriminate).
      rewrite run_stopped by (rewrite ES; discriminate). cbn. rewrite ES. discriminate.
    + rewrite step_stopped by (rewrite ES; discriminate).
      rewrite run_stopped by (rewrite ES; discriminate). cbn. rewrite ES. discriminate.
Qed.

Theorem termination : forall n p s w,
  fuel s = Z.of_nat n ->
  stat (fst (run (S n) p s w)) <> Running.
Proof. intros n p s w H. apply termination_le. lia. Qed.

(* A run's fuel use is the sum of what its steps cost. The step that stops for lack of fuel
   did not run, so it costs nothing. *)
Fixpoint spent (n : nat) (p : Prog) (s : State) (w : W) : Z :=
  match n with
  | O => 0
  | S k =>
      match stat s with
      | Running =>
          if fuel s <? step_cost p (pc s) then 0
          else
            let (s', w') := step p s w in
            step_cost p (pc s) + spent k p s' w'
      | _ => 0
      end
  end.

Theorem fuel_is_the_sum_of_costs : forall n p s w,
  fuel (fst (run n p s w)) = fuel s - spent n p s w.
Proof.
  induction n; intros p s w; [cbn; lia|].
  rewrite run_S. cbn [spent]. destruct (stat s) eqn:ES.
  - destruct (fuel s <? step_cost p (pc s)) eqn:L.
    + apply Z.ltb_lt in L. rewrite no_fuel_stops by assumption.
      rewrite run_stopped by (cbn; discriminate). cbn. lia.
    + apply Z.ltb_ge in L.
      assert (Hf : fuel s >= step_cost p (pc s)) by lia.
      pose proof (fuel_decreases p s w ES Hf) as FD.
      destruct (step p s w) as [s' w'] eqn:E. cbn [fst] in FD.
      rewrite IHn. lia.
  - rewrite step_stopped by (rewrite ES; discriminate).
    rewrite run_stopped by (rewrite ES; discriminate). cbn. lia.
  - rewrite step_stopped by (rewrite ES; discriminate).
    rewrite run_stopped by (rewrite ES; discriminate). cbn. lia.
  - rewrite step_stopped by (rewrite ES; discriminate).
    rewrite run_stopped by (rewrite ES; discriminate). cbn. lia.
Qed.

(* ---- Isolation between instances ------------------------------------------
   Running one instance leaves every other instance's whole state untouched. This
   follows directly from how sys_step is defined, and the C VM has no multi-instance
   layer yet, so it describes the design rather than anything that runs today. *)

Theorem instance_frame : forall progs ss w i j,
  j <> i -> fst (sys_step progs ss w i) j = ss j.
Proof.
  intros progs ss w i j H. unfold sys_step.
  destruct (step (progs i) (ss i) w) as [s' w']. cbn [fst].
  destruct (j =? i) eqn:E; [apply Z.eqb_eq in E; contradiction|reflexivity].
Qed.

Lemma no_caps_keeps_world : forall p s w,
  (forall c, granted p c = false) -> snd (step p s w) = w.
Proof.
  intros p s w H. destruct (capability_safety p s w) as [E|[_ [_ [_ [c [_ G]]]]]].
  - exact E.
  - rewrite H in G. discriminate.
Qed.

(* Non-interference: if no other instance holds a capability, nothing they hold
   or do can affect instance i. Run two systems that agree only on instance i,
   under any schedule, and instance i ends in the same state in both. *)
Theorem non_interference : forall sched progs1 progs2 ss1 ss2 w i,
  progs1 i = progs2 i ->
  ss1 i = ss2 i ->
  (forall j c, j <> i -> granted (progs1 j) c = false) ->
  (forall j c, j <> i -> granted (progs2 j) c = false) ->
  fst (sys_run progs1 sched ss1 w) i = fst (sys_run progs2 sched ss2 w) i /\
  snd (sys_run progs1 sched ss1 w) = snd (sys_run progs2 sched ss2 w).
Proof.
  induction sched as [|k rest IH]; intros progs1 progs2 ss1 ss2 w i Hp Hs H1 H2.
  - cbn. auto.
  - cbn [sys_run]. unfold sys_step.
    destruct (Z.eq_dec k i) as [->|Hne].
    + rewrite <- Hp, <- Hs.
      destruct (step (progs1 i) (ss1 i) w) as [s' w'].
      apply IH; auto.
      rewrite Z.eqb_refl. reflexivity.
    + pose proof (no_caps_keeps_world (progs1 k) (ss1 k) w (fun c => H1 k c Hne)) as W1.
      pose proof (no_caps_keeps_world (progs2 k) (ss2 k) w (fun c => H2 k c Hne)) as W2.
      destruct (step (progs1 k) (ss1 k) w) as [s1 w1].
      destruct (step (progs2 k) (ss2 k) w) as [s2 w2].
      cbn [snd] in W1, W2. subst w1 w2.
      apply IH; auto.
      assert (E : (i =? k) = false) by (apply Z.eqb_neq; auto).
      rewrite E. exact Hs.
Qed.

End Theorems.
