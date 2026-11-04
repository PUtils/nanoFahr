(* Registers hold 64-bit values and memory holds bytes, at all times. The C VM
   stores them in uint64_t and uint8_t, so its later proof depends on this. *)

From Stdlib Require Import ZArith Bool Lia.
From NanoFahr Require Import Machine Step.
Open Scope Z_scope.

Definition state_wf (s : State) : Prop :=
  (forall x, 0 <= regs s x < word_mod) /\
  (forall x, 0 <= mem s x < 256) /\
  fuel s >= 0 /\
  (forall c, stat s = Halted c -> 0 <= c < word_mod).

Theorem initial_state_wf : forall f,
  f >= 0 -> state_wf (mkState (fun _ => 0) (fun _ => 0) 0 f Running).
Proof.
  intros f Hf. repeat split; cbn; try lia; try discriminate.
  all: unfold word_mod; lia.
Qed.

Lemma wrap_range : forall v, 0 <= wrap v < word_mod.
Proof. intro v. apply Z.mod_pos_bound. unfold word_mod. lia. Qed.

Lemma set_reg_range : forall r n v,
  (forall x, 0 <= r x < word_mod) -> forall x, 0 <= set_reg r n v x < word_mod.
Proof.
  intros r n v H x. unfold set_reg. destruct (x =? n); [apply wrap_range|apply H].
Qed.

Lemma mem_write_range : forall m a n v,
  (forall x, 0 <= m x < 256) -> forall x, 0 <= mem_write m a n v x < 256.
Proof.
  intros m a n v H x. unfold mem_write. destruct (_ && _); [|apply H].
  apply Z.mod_pos_bound. lia.
Qed.

Lemma write_bytes_range : forall m a bs,
  (forall x, 0 <= m x < 256) -> forall x, 0 <= write_bytes m a bs x < 256.
Proof.
  intros m a bs H x. unfold write_bytes. destruct (_ && _); [|apply H].
  apply Z.mod_pos_bound. lia.
Qed.

Lemma goto_wf : forall p r m s t,
  (forall x, 0 <= r x < word_mod) -> (forall x, 0 <= m x < 256) -> fuel s >= 0 ->
  state_wf (goto p r m s t).
Proof.
  intros p r m s t HR HM HF. unfold state_wf, goto.
  destruct (_ && _); cbn;
    refine (conj HR (conj HM (conj HF _))); intros c E; discriminate E.
Qed.

Lemma with_stat_wf : forall s t,
  state_wf s -> (forall c, t = Halted c -> 0 <= c < word_mod) -> state_wf (with_stat s t).
Proof.
  intros s t [A [B [C _]]] H. unfold state_wf, with_stat. cbn. auto.
Qed.

Lemma exec_wf : forall (fo : FloatOps) W (host : Hosts W) p s w i,
  state_wf s -> state_wf (fst (exec fo host p s w i)).
Proof.
  intros fo W host p s w i Hs.
  pose proof Hs as Hs'. destruct Hs' as [A [B [C D]]].
  destruct i; unfold exec; cbn zeta;
    repeat match goal with
    | |- context [if ?c then _ else _] => destruct c eqn:?
    | |- context [let (_, _) := ?e in _] => destruct e eqn:?
    end;
    cbn [fst];
    try (apply goto_wf; auto using set_reg_range, mem_write_range, write_bytes_range; fail);
    apply with_stat_wf; auto; intros ? E; try discriminate E.
  (* halt reports a register *)
  inversion E. subst. apply A.
Qed.

(* Holds for any code, including malformed code. *)
Theorem step_preserves_wf : forall (fo : FloatOps) W (host : Hosts W) p s w,
  state_wf s -> state_wf (fst (step fo host p s w)).
Proof.
  intros fo W host p s w Hs. pose proof Hs as Hs'. destruct Hs' as [A [B [C D]]].
  unfold step. destruct (stat s) eqn:ES; try exact Hs.
  destruct (fuel s <? step_cost p (pc s)) eqn:F.
  - apply with_stat_wf; auto. intros c' E; discriminate E.
  - apply Z.ltb_ge in F.
    assert (W1 : state_wf (mkState (regs s) (mem s) (pc s) (fuel s - step_cost p (pc s)) Running)).
    { unfold state_wf. cbn. refine (conj A (conj B (conj _ _))); [lia|].
      intros c' E; discriminate E. }
    destruct (negb _).
    + apply with_stat_wf; auto. intros c' E; discriminate E.
    + destruct (fetch p (pc s)) as [i|].
      * apply exec_wf; auto.
      * apply with_stat_wf; auto. intros c' E; discriminate E.
Qed.

Theorem run_preserves_wf : forall (fo : FloatOps) W (host : Hosts W) n p s w,
  state_wf s -> state_wf (fst (run fo host n p s w)).
Proof.
  intros fo W host n p. induction n as [|n IH]; intros s w Hs; [exact Hs|].
  cbn [run].
  pose proof (step_preserves_wf fo W host p s w Hs) as H.
  destruct (step fo host p s w) as [s' w']. apply IH. exact H.
Qed.

(* A step moves the pc only to somewhere inside the code, and never adds fuel. So a host's
   bookkeeping about either stays true over a whole run. *)
Lemma goto_pc : forall p r m s t,
  pc (goto p r m s t) = pc s \/ (0 <= pc (goto p r m s t) < code_len p).
Proof.
  intros. unfold goto. destruct (_ && _) eqn:E; cbn; [right | left; reflexivity].
  apply andb_true_iff in E. destruct E as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
Qed.

Lemma goto_fuel : forall p r m s t, fuel (goto p r m s t) = fuel s.
Proof. intros. unfold goto. destruct (_ && _); reflexivity. Qed.

Lemma exec_pc_fuel : forall (fo : FloatOps) W (host : Hosts W) p s w i,
  (pc (fst (exec fo host p s w i)) = pc s \/ 0 <= pc (fst (exec fo host p s w i)) < code_len p) /\
  fuel (fst (exec fo host p s w i)) = fuel s.
Proof.
  intros fo W host p s w i.
  destruct i; unfold exec; cbn zeta;
    repeat match goal with
    | |- context [if ?c then _ else _] => destruct c eqn:?
    | |- context [let (_, _) := ?e in _] => destruct e eqn:?
    end;
    cbn [fst];
    try (split; [apply goto_pc | apply goto_fuel]; fail);
    (split; [left; reflexivity | reflexivity]).
Qed.

Theorem step_pc_fuel : forall (fo : FloatOps) W (host : Hosts W) p s w,
  (pc (fst (step fo host p s w)) = pc s \/ 0 <= pc (fst (step fo host p s w)) < code_len p) /\
  fuel (fst (step fo host p s w)) <= fuel s.
Proof.
  intros fo W host p s w. unfold step.
  destruct (stat s); try (cbn [fst]; split; [left; reflexivity | lia]).
  pose proof (step_cost_pos p (pc s)) as C.
  destruct (fuel s <? step_cost p (pc s)); [cbn; split; [left; reflexivity | lia]|].
  destruct (negb _); [cbn; split; [left; reflexivity | lia]|].
  destruct (fetch p (pc s)) as [i|]; [|cbn; split; [left; reflexivity | lia]].
  pose proof (exec_pc_fuel fo W host p (mkState (regs s) (mem s) (pc s) (fuel s - step_cost p (pc s)) Running) w i) as [A B].
  cbn in *. split; [exact A | lia].
Qed.
