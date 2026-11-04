(* What a program can read: the host, and memory. Theorems.v bounds what a
   program can change; these bound what it can learn, which is a separate claim. *)

From Stdlib Require Import ZArith Bool Lia List.
From NanoFahr Require Import Machine Step Encoding.
Open Scope Z_scope.

Ltac split_ifs :=
  repeat match goal with
  | |- context [if ?c then _ else _] => destruct c eqn:?
  end.

Definition charged (p : Prog) (s : State) : State :=
  mkState (regs s) (mem s) (pc s) (fuel s - step_cost p (pc s)) Running.

Lemma step_running : forall (fo : FloatOps) W (host : Hosts W) p s w,
  stat s = Running -> fuel s >= step_cost p (pc s) -> 0 <= pc s < code_len p ->
  step fo host p s w =
    match fetch p (pc s) with
    | None => (with_stat (charged p s) (Trapped Illegal), w)
    | Some i => exec fo host p (charged p s) w i
    end.
Proof.
  intros fo W host p s w HR HF HP. unfold step. rewrite HR.
  assert (E1 : (fuel s <? step_cost p (pc s)) = false) by (apply Z.ltb_ge; lia).
  assert (E2 : negb ((0 <=? pc s) && (pc s <? code_len p)) = false).
  { apply negb_false_iff, andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
  rewrite E1, E2. reflexivity.
Qed.

(* ---- The host ------------------------------------------------------------- *)

Definition granted_host_call (p : Prog) (s : State) : Prop :=
  exists cap, (fetch p (pc s) = Some (Host cap) \/ fetch p (pc s) = Some (HostIo cap)) /\
              granted p cap = true.

(* Unless the current instruction is a granted host call, the result does not
   depend on the host in any way: swap in a different host and nothing changes.
   This is what rules out a program reading the host without a capability. *)
Theorem host_unreachable_without_capability :
  forall (fo : FloatOps) W (h1 h2 : Hosts W) p s w,
  ~ granted_host_call p s ->
  step fo h1 p s w = step fo h2 p s w.
Proof.
  intros fo W h1 h2 p s w H. unfold step.
  destruct (stat s); try reflexivity.
  destruct (fuel s <? step_cost p (pc s)); [reflexivity|].
  destruct (negb _); [reflexivity|].
  destruct (fetch p (pc s)) as [i|] eqn:F; [|reflexivity].
  destruct i; try reflexivity.
  - cbn. destruct (granted p cap) eqn:G; [|reflexivity].
    exfalso. apply H. exists cap. auto.
  - cbn. destruct (granted p cap) eqn:G; [|reflexivity].
    exfalso. apply H. exists cap. auto.
Qed.

(* The same over a whole run, for a program holding no capabilities at all. *)
Theorem run_host_independent :
  forall (fo : FloatOps) W (h1 h2 : Hosts W) n p s w,
  (forall c, granted p c = false) ->
  run fo h1 n p s w = run fo h2 n p s w.
Proof.
  intros fo W h1 h2 n p. induction n as [|n IH]; intros s w G; [reflexivity|].
  cbn [run].
  rewrite (host_unreachable_without_capability fo W h1 h2 p s w).
  - destruct (step fo h2 p s w) as [s' w']. apply IH. exact G.
  - intros [c [_ E]]. rewrite G in E. discriminate.
Qed.

(* A granted call invokes exactly the capability named, with r1 and r2, and its
   only effects are r0 and the world. *)
Theorem granted_call_is_exact :
  forall (fo : FloatOps) W (host : Hosts W) p s w cap,
  stat s = Running -> fuel s >= step_cost p (pc s) -> 0 <= pc s < code_len p ->
  fetch p (pc s) = Some (Host cap) -> granted p cap = true ->
  step fo host p s w =
    let (ret, w') := h_word host cap (regs s 1) (regs s 2) w in
    (goto p (set_reg (regs s) 0 ret) (mem s) (charged p s) (pc s + 1), w').
Proof.
  intros fo W host p s w cap HR HF HP HI HG.
  rewrite (step_running fo W host p s w HR HF HP), HI. cbn. rewrite HG. reflexivity.
Qed.

(* An ungranted call traps and changes nothing else. *)
Theorem ungranted_call_traps :
  forall (fo : FloatOps) W (host : Hosts W) p s w cap,
  stat s = Running -> fuel s >= step_cost p (pc s) -> 0 <= pc s < code_len p ->
  fetch p (pc s) = Some (Host cap) -> granted p cap = false ->
  step fo host p s w = (with_stat (charged p s) (Trapped BadCap), w).
Proof.
  intros fo W host p s w cap HR HF HP HI HG.
  rewrite (step_running fo W host p s w HR HF HP), HI. cbn. rewrite HG. reflexivity.
Qed.

(* ---- Byte calls ---------------------------------------------------------- *)

(* The conditions under which hostio reaches the host. *)
Definition hostio_ok (p : Prog) (s : State) : Prop :=
  in_bounds p (regs s 1) (regs s 2) = true /\ in_bounds p (regs s 3) (regs s 4) = true /\
  regs s 2 <= io_cap p /\ regs s 4 <= io_cap p.

(* A granted byte call that passes every check gives the host exactly the input range,
   and if the answer fits, its only effects are r0, r1, the output range and the world. *)
Theorem hostio_exact :
  forall (fo : FloatOps) W (host : Hosts W) p s w cap,
  stat s = Running -> fuel s >= step_cost p (pc s) -> 0 <= pc s < code_len p ->
  fetch p (pc s) = Some (HostIo cap) -> granted p cap = true -> hostio_ok p s ->
  step fo host p s w =
    let '(ret, out, w') :=
      h_bytes host cap (regs s 5) (read_bytes (mem s) (regs s 1) (Z.to_nat (regs s 2))) (regs s 4) w in
    let n := Z.of_nat (length out) in
    if regs s 4 <? n then (with_stat (charged p s) (Trapped HostFault), w')
    else (goto p (set_reg (set_reg (regs s) 0 ret) 1 n)
            (write_bytes (mem s) (regs s 3) out) (charged p s) (pc s + 1), w').
Proof.
  intros fo W host p s w cap HR HF HP HI HG [B1 [B2 [L1 L2]]].
  rewrite (step_running fo W host p s w HR HF HP), HI. cbn.
  rewrite HG, B1, B2. cbn.
  replace (regs s 2 <=? io_cap p) with true by (symmetry; apply Z.leb_le; exact L1).
  replace (regs s 4 <=? io_cap p) with true by (symmetry; apply Z.leb_le; exact L2). cbn.
  destruct (h_bytes host cap _ _ _ _) as [[ret out] w']. reflexivity.
Qed.

(* Each refusal happens before the host runs: only the status and fuel change, and the
   world does not. *)
Theorem hostio_denied :
  forall (fo : FloatOps) W (host : Hosts W) p s w cap,
  stat s = Running -> fuel s >= step_cost p (pc s) -> 0 <= pc s < code_len p ->
  fetch p (pc s) = Some (HostIo cap) -> granted p cap = false ->
  step fo host p s w = (with_stat (charged p s) (Trapped BadCap), w).
Proof.
  intros fo W host p s w cap HR HF HP HI HG.
  rewrite (step_running fo W host p s w HR HF HP), HI. cbn. rewrite HG. reflexivity.
Qed.

Theorem hostio_out_of_bounds :
  forall (fo : FloatOps) W (host : Hosts W) p s w cap,
  stat s = Running -> fuel s >= step_cost p (pc s) -> 0 <= pc s < code_len p ->
  fetch p (pc s) = Some (HostIo cap) -> granted p cap = true ->
  in_bounds p (regs s 1) (regs s 2) && in_bounds p (regs s 3) (regs s 4) = false ->
  step fo host p s w = (with_stat (charged p s) (Trapped MemFault), w).
Proof.
  intros fo W host p s w cap HR HF HP HI HG B.
  rewrite (step_running fo W host p s w HR HF HP), HI. cbn. rewrite HG. cbn.
  cbn in B. rewrite B. reflexivity.
Qed.

Theorem hostio_too_large :
  forall (fo : FloatOps) W (host : Hosts W) p s w cap,
  stat s = Running -> fuel s >= step_cost p (pc s) -> 0 <= pc s < code_len p ->
  fetch p (pc s) = Some (HostIo cap) -> granted p cap = true ->
  in_bounds p (regs s 1) (regs s 2) && in_bounds p (regs s 3) (regs s 4) = true ->
  (regs s 2 > io_cap p \/ regs s 4 > io_cap p) ->
  step fo host p s w = (with_stat (charged p s) (Trapped IoTooLarge), w).
Proof.
  intros fo W host p s w cap HR HF HP HI HG B L.
  rewrite (step_running fo W host p s w HR HF HP), HI. cbn. rewrite HG. cbn.
  cbn in B. rewrite B. cbn.
  replace ((regs s 2 <=? io_cap p) && (regs s 4 <=? io_cap p)) with false; [reflexivity|].
  symmetry. apply andb_false_iff. destruct L as [L|L]; [left|right]; apply Z.leb_gt; lia.
Qed.

(* A host that claims more than the limit traps, and memory and registers stay as they
   were. Its world may have changed: it did run. *)
Theorem hostio_bad_host_writes_nothing :
  forall (fo : FloatOps) W (host : Hosts W) p s w cap ret out w',
  stat s = Running -> fuel s >= step_cost p (pc s) -> 0 <= pc s < code_len p ->
  fetch p (pc s) = Some (HostIo cap) -> granted p cap = true -> hostio_ok p s ->
  h_bytes host cap (regs s 5) (read_bytes (mem s) (regs s 1) (Z.to_nat (regs s 2))) (regs s 4) w
    = (ret, out, w') ->
  regs s 4 < Z.of_nat (length out) ->
  step fo host p s w = (with_stat (charged p s) (Trapped HostFault), w').
Proof.
  intros fo W host p s w cap ret out w' HR HF HP HI HG Ok Eh L.
  rewrite (hostio_exact fo W host p s w cap HR HF HP HI HG Ok), Eh. cbn.
  replace (regs s 4 <? Z.of_nat (length out)) with true by (symmetry; apply Z.ltb_lt; exact L).
  reflexivity.
Qed.

(* The only bytes a successful byte call changes are the ones it returned. *)
Theorem hostio_write_confined : forall m a bs x,
  (x < a \/ x >= a + Z.of_nat (length bs)) -> write_bytes m a bs x = m x.
Proof.
  intros m a bs x H. unfold write_bytes.
  replace ((a <=? x) && (x <? a + Z.of_nat (length bs))) with false; [reflexivity|].
  symmetry. apply andb_false_iff. destruct H as [H|H]; [left; apply Z.leb_gt | right; apply Z.ltb_ge]; lia.
Qed.

(* What the host is given is exactly the bytes of the input range, in order. *)
Theorem read_bytes_exact : forall n m a i,
  (i < n)%nat -> nth i (read_bytes m a n) 0 = m (a + Z.of_nat i).
Proof.
  induction n as [|n IH]; intros m a i H; [lia|].
  destruct i as [|i]; cbn.
  - f_equal. lia.
  - rewrite IH by lia. f_equal. lia.
Qed.

(* ---- Memory reads --------------------------------------------------------- *)

(* Two states the program cannot tell apart: everything equal, except possibly
   what lies outside its memory block. *)
Definition agree (p : Prog) (s1 s2 : State) : Prop :=
  (forall x, regs s1 x = regs s2 x) /\
  (forall x, 0 <= x < mem_size p -> mem s1 x = mem s2 x) /\
  pc s1 = pc s2 /\ fuel s1 = fuel s2 /\ stat s1 = stat s2.

Lemma load_le_agree : forall n m1 m2 a,
  (forall k, a <= k < a + Z.of_nat n -> m1 k = m2 k) ->
  load_le m1 a n = load_le m2 a n.
Proof.
  induction n as [|n IH]; intros m1 m2 a H; [reflexivity|].
  cbn [load_le]. rewrite H by lia.
  rewrite (IH m1 m2 (a + 1)); [reflexivity|].
  intros k Hk. apply H. lia.
Qed.

Lemma width_agrees : forall wd, Z.of_nat (width_nat wd) = width_bytes wd.
Proof. destruct wd; reflexivity. Qed.

Lemma read_bytes_agree : forall n m1 m2 a,
  (forall k, a <= k < a + Z.of_nat n -> m1 k = m2 k) ->
  read_bytes m1 a n = read_bytes m2 a n.
Proof.
  induction n as [|n IH]; intros m1 m2 a H; [reflexivity|].
  cbn [read_bytes]. rewrite H by lia. f_equal.
  apply IH. intros k Hk. apply H. lia.
Qed.

Lemma write_bytes_agree : forall p m1 m2 a bs x,
  (forall y, 0 <= y < mem_size p -> m1 y = m2 y) ->
  0 <= x < mem_size p ->
  write_bytes m1 a bs x = write_bytes m2 a bs x.
Proof. intros. unfold write_bytes. destruct (_ && _); auto. Qed.

Lemma set_reg_agree : forall r1 r2 n v x,
  (forall y, r1 y = r2 y) -> set_reg r1 n v x = set_reg r2 n v x.
Proof. intros. unfold set_reg. destruct (x =? n); auto. Qed.

Lemma mem_write_agree : forall p m1 m2 a n v x,
  (forall y, 0 <= y < mem_size p -> m1 y = m2 y) ->
  0 <= x < mem_size p ->
  mem_write m1 a n v x = mem_write m2 a n v x.
Proof. intros. unfold mem_write. destruct (_ && _); auto. Qed.

Lemma goto_agree : forall p r1 r2 m1 m2 s1 s2 t,
  (forall x, r1 x = r2 x) ->
  (forall x, 0 <= x < mem_size p -> m1 x = m2 x) ->
  pc s1 = pc s2 -> fuel s1 = fuel s2 ->
  agree p (goto p r1 m1 s1 t) (goto p r2 m2 s2 t).
Proof.
  intros. unfold goto. destruct (_ && _); repeat split; cbn; auto.
Qed.

Lemma with_stat_agree : forall p s1 s2 t,
  agree p s1 s2 -> agree p (with_stat s1 t) (with_stat s2 t).
Proof.
  intros p s1 s2 t [A [B [C [D _]]]]. repeat split; cbn; auto.
Qed.

Lemma exec_agree : forall (fo : FloatOps) W (host : Hosts W) p s1 s2 w i,
  agree p s1 s2 ->
  agree p (fst (exec fo host p s1 w i)) (fst (exec fo host p s2 w i)) /\
  snd (exec fo host p s1 w i) = snd (exec fo host p s2 w i).
Proof.
  intros fo W host p s1 s2 w i Ag.
  pose proof Ag as Ag'. destruct Ag' as [HR [HM [HP [HF HS]]]].
  assert (Hset : forall n v x, set_reg (regs s1) n v x = set_reg (regs s2) n v x)
    by (intros; apply set_reg_agree; exact HR).
  destruct i; unfold exec; cbn zeta; repeat rewrite HR; rewrite ?HP;
    split_ifs; cbn [fst snd]; try (split; [|reflexivity]);
    try (apply with_stat_agree; exact Ag);
    try (apply goto_agree; auto; fail).
  - (* load, in bounds: the bytes read are all inside the block *)
    assert (E : load_le (mem s1) (wrap (regs s2 b + sext32 imm)) (width_nat w0)
              = load_le (mem s2) (wrap (regs s2 b + sext32 imm)) (width_nat w0)).
    { apply load_le_agree. rewrite width_agrees. intros k Hk. apply HM.
      unfold in_bounds in Heqb0. apply andb_true_iff in Heqb0. destruct Heqb0 as [B1 B2].
      apply Z.leb_le in B1. apply Z.leb_le in B2. lia. }
    rewrite E. apply goto_agree; auto.
  - (* store, in bounds *)
    apply goto_agree; auto.
    intros x Hx. apply (mem_write_agree p); auto.
  - (* host, granted *)
    destruct (h_word host cap (regs s2 1) (regs s2 2) w) as [ret w'].
    cbn. split; [apply goto_agree; auto|reflexivity].
  - (* hostio, past every check: the input bytes are all inside the block *)
    match goal with
    | H : negb (in_bounds _ _ _ && in_bounds _ _ _) = false |- _ =>
        apply negb_false_iff, andb_true_iff in H; destruct H as [Bi _]
    end.
    unfold in_bounds in Bi. apply andb_true_iff in Bi. destruct Bi as [Bi1 Bi2].
    apply Z.leb_le in Bi1. apply Z.leb_le in Bi2.
    assert (E : read_bytes (mem s1) (regs s2 1) (Z.to_nat (regs s2 2))
              = read_bytes (mem s2) (regs s2 1) (Z.to_nat (regs s2 2))).
    { apply read_bytes_agree. intros k Hk. apply HM. lia. }
    rewrite E.
    destruct (h_bytes host cap _ _ _ _) as [[ret out] w'].
    destruct (regs s2 4 <? Z.of_nat (length out)); cbn.
    + split; [apply with_stat_agree; exact Ag | reflexivity].
    + split; [|reflexivity]. apply goto_agree; auto.
      * intro x. apply set_reg_agree. intro y. apply set_reg_agree. exact HR.
      * intros x Hx. apply (write_bytes_agree p); auto.
Qed.

(* A program cannot observe anything outside its own memory block: start it on
   two states that differ only out there and each step stays indistinguishable. *)
Theorem read_confinement : forall (fo : FloatOps) W (host : Hosts W) p s1 s2 w,
  agree p s1 s2 ->
  agree p (fst (step fo host p s1 w)) (fst (step fo host p s2 w)) /\
  snd (step fo host p s1 w) = snd (step fo host p s2 w).
Proof.
  intros fo W host p s1 s2 w Ag.
  pose proof Ag as Ag'. destruct Ag' as [HR [HM [HP [HF HS]]]].
  unfold step. rewrite <- HS. rewrite <- HF, <- HP.
  destruct (stat s1).
  - destruct (fuel s1 <? step_cost p (pc s1)).
    + split; [apply with_stat_agree; exact Ag|reflexivity].
    + assert (Ag1 : agree p (mkState (regs s1) (mem s1) (pc s1) (fuel s1 - step_cost p (pc s1)) Running)
                            (mkState (regs s2) (mem s2) (pc s1) (fuel s1 - step_cost p (pc s1)) Running))
        by (repeat split; cbn; auto).
      destruct (negb _).
      * split; [apply with_stat_agree; exact Ag1|reflexivity].
      * destruct (fetch p (pc s1)) as [i|].
        -- apply exec_agree. exact Ag1.
        -- split; [apply with_stat_agree; exact Ag1|reflexivity].
  - split; [exact Ag|reflexivity].
  - split; [exact Ag|reflexivity].
  - split; [exact Ag|reflexivity].
Qed.

Theorem run_read_confinement :
  forall (fo : FloatOps) W (host : Hosts W) n p s1 s2 w,
  agree p s1 s2 ->
  agree p (fst (run fo host n p s1 w)) (fst (run fo host n p s2 w)) /\
  snd (run fo host n p s1 w) = snd (run fo host n p s2 w).
Proof.
  intros fo W host n p. induction n as [|n IH]; intros s1 s2 w Ag.
  - cbn. auto.
  - cbn [run].
    pose proof (read_confinement fo W host p s1 s2 w Ag) as [A B].
    destruct (step fo host p s1 w) as [s1' w1].
    destruct (step fo host p s2 w) as [s2' w2].
    cbn [fst snd] in A, B. subst w2. apply IH. exact A.
Qed.

(* ---- Modules --------------------------------------------------------------- *)

Definition uses_floats (i : instr) : bool :=
  match i with FBin _ _ _ _ | FUn _ _ _ => true | _ => false end.

Lemma fetch_module_off : forall p i x,
  Z.land (modules p) module_f64 = 0 ->
  fetch p i = Some x -> uses_floats x = false.
Proof.
  intros p i x Off F. unfold fetch, module_on in F. rewrite Off in F.
  destruct (code_byte p (i * 8 + 0) <? 96) eqn:L; [|discriminate F].
  apply Z.ltb_lt in L.
  destruct (encode_decode _ _ _ _ _ _ F) as [E _].
  destruct x; try reflexivity; exfalso;
    try destruct f; cbn in E; inversion E; lia.
Qed.

(* A program without the f64 module cannot reach a float instruction: at any byte from opcode
   96 up it traps Illegal, whatever its file declared and whatever the operands are. *)
Theorem module_off_traps : forall (fo : FloatOps) W (host : Hosts W) p s w,
  stat s = Running -> fuel s >= step_cost p (pc s) -> 0 <= pc s < code_len p ->
  Z.land (modules p) module_f64 = 0 ->
  96 <= code_byte p (pc s * 8 + 0) ->
  stat (fst (step fo host p s w)) = Trapped Illegal.
Proof.
  intros fo W host p s w R F P Off B.
  rewrite (step_running fo W host p s w R F P).
  unfold fetch, module_on. rewrite Off.
  replace (code_byte p (pc s * 8 + 0) <? 96) with false by (symmetry; apply Z.ltb_ge; lia).
  reflexivity.
Qed.

(* So without the module, no float function can affect anything. *)
Theorem step_floats_unreachable : forall (f1 f2 : FloatOps) W (host : Hosts W) p s w,
  Z.land (modules p) module_f64 = 0 ->
  step f1 host p s w = step f2 host p s w.
Proof.
  intros f1 f2 W host p s w Off. unfold step.
  destruct (stat s); try reflexivity.
  destruct (fuel s <? step_cost p (pc s)); [reflexivity|].
  destruct (negb _); [reflexivity|].
  destruct (fetch p (pc s)) as [i|] eqn:F; [|reflexivity].
  pose proof (fetch_module_off p (pc s) i Off F) as U.
  destruct i; try discriminate U; reflexivity.
Qed.

Theorem run_floats_unreachable : forall (f1 f2 : FloatOps) W (host : Hosts W) n p s w,
  Z.land (modules p) module_f64 = 0 ->
  run f1 host n p s w = run f2 host n p s w.
Proof.
  intros f1 f2 W host n p. induction n as [|n IH]; intros s w Off; [reflexivity|].
  cbn [run]. rewrite (step_floats_unreachable f1 f2 W host p s w Off).
  destruct (step f2 host p s w) as [s' w']. apply IH. exact Off.
Qed.
