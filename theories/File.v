(* The .nfb file format: what a file means, and which files mean anything.

   A file is a 56-byte header, then the capabilities it requests, its code and the
   initial contents of memory, ending exactly at the end of the file. Everything is
   little endian.

     0   4  magic "NFAH"
     4   4  version
     8   8  code length, in instructions
    16   8  memory size, in bytes
    24   8  I/O buffer size, in bytes
    32   8  number of capabilities requested
    40   8  data length, in bytes
    48   8  optional modules it needs, one bit each: 1 is f64, 2 is q64
    56      capabilities, 4 bytes each, strictly increasing
            code, 8 bytes per instruction
            data, copied to address 0

   Code is not validated, because bad bytecode traps. A file can only request: the host
   decides, so a hostile file is exactly as dangerous as a hostile program, which the
   machine's theorems cover for every Prog. *)

From Stdlib Require Import ZArith List Bool Lia.
From NanoFahr Require Import Machine Invariants.
Import ListNotations.
Open Scope Z_scope.

Definition header_bytes : Z := 56.
Definition magic : Z := 1212237390.
Definition version : Z := 1.

Definition file_len (f : list Z) : Z := Z.of_nat (length f).
Definition byte_at (f : list Z) (i : Z) : Z := nth (Z.to_nat i) f 0.

Definition le32 (f : list Z) (at_ : Z) : Z :=
  imm_of_bytes (byte_at f at_) (byte_at f (at_ + 1)) (byte_at f (at_ + 2)) (byte_at f (at_ + 3)).

Definition le64 (f : list Z) (at_ : Z) : Z :=
  le32 f at_ + 4294967296 * le32 f (at_ + 4).

(* What the host is willing to load. Parsing cannot be called without saying. *)
Record Limits : Type := mkLimits {
  max_code : Z;
  max_mem : Z;
  max_io : Z;
  max_caps : Z;
  allow_modules : Z
}.

Record Image : Type := mkImage {
  i_code_len : Z;
  i_mem_size : Z;
  i_io_cap : Z;
  i_cap_count : Z;
  i_data_len : Z;
  i_modules : Z
}.

Inductive file_error : Type :=
  | Truncated | BadMagic | BadVersion | TooLarge | BadData | BadLength | BadCaps | BadModules.

Inductive parsed : Type :=
  | Rejected (e : file_error)
  | Accepted (i : Image).

Definition cap_at (f : list Z) (k : Z) : Z := le32 f (header_bytes + 4 * k).

(* The capabilities at k, k+1, ... *)
Fixpoint caps_from (f : list Z) (k : Z) (n : nat) : list Z :=
  match n with
  | O => []
  | S n' => cap_at f k :: caps_from f (k + 1) n'
  end.

Fixpoint sorted_from (f : list Z) (k : Z) (n : nat) : bool :=
  match n with
  | O => true
  | S n' => (cap_at f k <? cap_at f (k + 1)) && sorted_from f (k + 1) n'
  end.

Definition caps_sorted (f : list Z) (count : Z) : bool :=
  sorted_from f 0 (Z.to_nat (count - 1)).

(* The checks run in this order, and the C returns the same error. *)
Definition parse (l : Limits) (f : list Z) : parsed :=
  let len := file_len f in
  if len <? header_bytes then Rejected Truncated else
  if negb (le32 f 0 =? magic) then Rejected BadMagic else
  if negb (le32 f 4 =? version) then Rejected BadVersion else
  let n := le64 f 8 in
  let m := le64 f 16 in
  let io := le64 f 24 in
  let c := le64 f 32 in
  let d := le64 f 40 in
  let o := le64 f 48 in
  if max_code l <? n then Rejected TooLarge else
  if max_mem l <? m then Rejected TooLarge else
  if max_io l <? io then Rejected TooLarge else
  if max_caps l <? c then Rejected TooLarge else
  if m <? d then Rejected BadData else
  let body := len - header_bytes in
  if body / 4 <? c then Rejected BadLength else
  let rest := body - 4 * c in
  if rest / 8 <? n then Rejected BadLength else
  if negb (d =? rest - 8 * n) then Rejected BadLength else
  if negb (caps_sorted f c) then Rejected BadCaps else
  (* A module the host does not offer is refused here, rather than trapping later. *)
  if negb (Z.land o (allow_modules l) =? o) then Rejected BadModules else
  Accepted (mkImage n m io c d o).

Definition code_off (i : Image) : Z := header_bytes + 4 * i_cap_count i.
Definition data_off (i : Image) : Z := code_off i + 8 * i_code_len i.

Definition requested (f : list Z) (i : Image) (c : Z) : bool :=
  existsb (Z.eqb c) (caps_from f 0 (Z.to_nat (i_cap_count i))).

Definition allowed (allow : list Z) (c : Z) : bool :=
  (c <? file_len allow) && negb (byte_at allow c =? 0).

(* All or nothing: a host that refuses one capability refuses the file, rather than
   starting a program that will trap when it reaches that call. *)
Definition grant_ok (allow : list Z) (f : list Z) (i : Image) : bool :=
  forallb (allowed allow) (caps_from f 0 (Z.to_nat (i_cap_count i))).

Definition load_mem (f : list Z) (i : Image) (x : Z) : Z :=
  if (0 <=? x) && (x <? i_data_len i) then byte_at f (data_off i + x) else 0.

(* The program a file becomes. It holds what it requested and nothing else. *)
Definition loaded_prog (f : list Z) (i : Image) : Prog :=
  mkProg (fun x => byte_at f (code_off i + x)) (i_code_len i) (i_mem_size i)
         (requested f i) (i_io_cap i) (i_modules i).

Definition loaded_state (f : list Z) (i : Image) (fuel : Z) : State :=
  mkState (fun _ => 0) (load_mem f i) 0 fuel Running.

(* The inverse of parse. *)
Definition le32_bytes (v : Z) : list Z :=
  [v mod 256; v / 256 mod 256; v / 65536 mod 256; v / 16777216 mod 256].

Definition le64_bytes (v : Z) : list Z :=
  le32_bytes (v mod 4294967296) ++ le32_bytes (v / 4294967296).

Definition serialize (i : Image) (caps code data : list Z) : list Z :=
  le32_bytes magic ++ le32_bytes version ++
  le64_bytes (i_code_len i) ++ le64_bytes (i_mem_size i) ++ le64_bytes (i_io_cap i) ++
  le64_bytes (i_cap_count i) ++ le64_bytes (i_data_len i) ++ le64_bytes (i_modules i) ++
  flat_map le32_bytes caps ++ code ++ data.

Definition all_bytes (f : list Z) : Prop := Forall (fun x => 0 <= x < 256) f.

(* --- Reading --- *)

Lemma file_len_app : forall a b, file_len (a ++ b) = file_len a + file_len b.
Proof. intros. unfold file_len. rewrite length_app. lia. Qed.

Lemma byte_at_skip : forall a b k, 0 <= k -> byte_at (a ++ b) (file_len a + k) = byte_at b k.
Proof.
  intros. unfold byte_at, file_len.
  replace (Z.to_nat (Z.of_nat (length a) + k)) with (length a + Z.to_nat k)%nat by lia.
  rewrite app_nth2 by lia. f_equal. lia.
Qed.

Lemma byte_at_keep : forall a b k, 0 <= k < file_len a -> byte_at (a ++ b) k = byte_at a k.
Proof.
  intros. unfold byte_at, file_len in *. apply app_nth1. lia.
Qed.

Lemma le32_skip : forall a b k, 0 <= k -> le32 (a ++ b) (file_len a + k) = le32 b k.
Proof.
  intros. unfold le32.
  rewrite byte_at_skip by lia.
  replace (file_len a + k + 1) with (file_len a + (k + 1)) by lia. rewrite byte_at_skip by lia.
  replace (file_len a + (k + 1) + 1) with (file_len a + (k + 2)) by lia.
  replace (file_len a + k + 2) with (file_len a + (k + 2)) by lia. rewrite byte_at_skip by lia.
  replace (file_len a + k + 3) with (file_len a + (k + 3)) by lia. rewrite byte_at_skip by lia.
  reflexivity.
Qed.

Lemma le64_skip : forall a b k, 0 <= k -> le64 (a ++ b) (file_len a + k) = le64 b k.
Proof.
  intros. unfold le64. rewrite le32_skip by lia.
  replace (file_len a + k + 4) with (file_len a + (k + 4)) by lia.
  rewrite le32_skip by lia. reflexivity.
Qed.

Lemma le32_bytes_len : forall v, file_len (le32_bytes v) = 4.
Proof. reflexivity. Qed.

Lemma le64_bytes_len : forall v, file_len (le64_bytes v) = 8.
Proof. reflexivity. Qed.

Lemma le32_read : forall v t, 0 <= v < 4294967296 -> le32 (le32_bytes v ++ t) 0 = v.
Proof.
  intros v t R. unfold le32, le32_bytes, byte_at, imm_of_bytes. cbn [app].
  change (Z.to_nat 0) with 0%nat. change (Z.to_nat (0 + 1)) with 1%nat.
  change (Z.to_nat (0 + 2)) with 2%nat. change (Z.to_nat (0 + 3)) with 3%nat. cbn [nth].
  Z.div_mod_to_equations. lia.
Qed.

Lemma le64_read : forall v t, 0 <= v < 18446744073709551616 -> le64 (le64_bytes v ++ t) 0 = v.
Proof.
  intros v t R. unfold le64, le64_bytes. rewrite <- app_assoc.
  rewrite le32_read by (apply Z.mod_pos_bound; lia).
  change (0 + 4) with (file_len (le32_bytes (v mod 4294967296)) + 0).
  rewrite le32_skip by lia. rewrite le32_read.
  - pose proof (Z.div_mod v 4294967296). pose proof (Z.mod_pos_bound v 4294967296). lia.
  - Z.div_mod_to_equations. lia.
Qed.

Lemma byte_at_range : forall f j, all_bytes f -> 0 <= byte_at f j < 256.
Proof.
  intros f j B. unfold byte_at.
  destruct (Nat.lt_ge_cases (Z.to_nat j) (length f)) as [L|L].
  - apply (proj1 (Forall_forall (fun x => 0 <= x < 256) f) B). apply nth_In. exact L.
  - rewrite nth_overflow by exact L. lia.
Qed.

Lemma le32_range : forall f k, all_bytes f -> 0 <= le32 f k < 4294967296.
Proof.
  intros f k B. unfold le32, imm_of_bytes.
  pose proof (byte_at_range f k B). pose proof (byte_at_range f (k + 1) B).
  pose proof (byte_at_range f (k + 2) B). pose proof (byte_at_range f (k + 3) B). lia.
Qed.

Lemma le64_range : forall f k, all_bytes f -> 0 <= le64 f k < 18446744073709551616.
Proof.
  intros. unfold le64. pose proof (le32_range f k H). pose proof (le32_range f (k + 4) H). lia.
Qed.

(* --- What being accepted means --- *)

Lemma sorted_from_spec : forall f n k, sorted_from f k n = true ->
  forall j, k <= j < k + Z.of_nat n -> cap_at f j < cap_at f (j + 1).
Proof.
  induction n; intros k S j R; [lia|].
  cbn [sorted_from] in S. apply andb_true_iff in S. destruct S as [S0 S1].
  destruct (Z.eq_dec j k) as [->|N].
  - apply Z.ltb_lt. exact S0.
  - apply (IHn (k + 1)); [exact S1 | lia].
Qed.

Lemma sorted_from_intro : forall f n k,
  (forall j, k <= j < k + Z.of_nat n -> cap_at f j < cap_at f (j + 1)) ->
  sorted_from f k n = true.
Proof.
  induction n; intros k H; [reflexivity|].
  cbn [sorted_from]. apply andb_true_iff. split.
  - apply Z.ltb_lt, H. lia.
  - apply IHn. intros j R. apply H. lia.
Qed.

(* Every size is within what the host allowed, and the sections fill the file exactly,
   so nothing in a file goes unread. *)
Theorem parse_accepted : forall l f i, all_bytes f ->
  parse l f = Accepted i ->
  0 <= i_code_len i <= max_code l /\ 0 <= i_mem_size i <= max_mem l /\
  0 <= i_io_cap i <= max_io l /\ 0 <= i_cap_count i <= max_caps l /\
  0 <= i_data_len i <= i_mem_size i /\
  file_len f = data_off i + i_data_len i /\
  (forall k, 0 <= k < i_cap_count i - 1 -> cap_at f k < cap_at f (k + 1)) /\
  0 <= i_modules i < 18446744073709551616 /\ Z.land (i_modules i) (allow_modules l) = i_modules i.
Proof.
  intros l f i B P. unfold parse in P. cbv zeta in P.
  repeat match goal with
  | P : context [if ?c then _ else _] |- _ => destruct c eqn:?; [try discriminate P | try discriminate P]
  end.
  all: try discriminate P.
  inversion P; subst i; clear P.
  repeat match goal with
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : negb _ = false |- _ => apply negb_false_iff in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  end.
  pose proof (le64_range f 8 B). pose proof (le64_range f 16 B).
  pose proof (le64_range f 24 B). pose proof (le64_range f 32 B). pose proof (le64_range f 40 B).
  pose proof (le64_range f 48 B).
  cbn [i_code_len i_mem_size i_io_cap i_cap_count i_data_len i_modules].
  unfold data_off, code_off, header_bytes in *; cbn [i_code_len i_cap_count].
  repeat split; try lia.
  intros k R. apply (sorted_from_spec f (Z.to_nat (le64 f 32 - 1)) 0); [assumption | lia].
Qed.

(* Nothing without the magic and the version is ever loaded. *)
Theorem magic_required : forall l f i, parse l f = Accepted i ->
  le32 f 0 = magic /\ le32 f 4 = version.
Proof.
  intros l f i P. unfold parse in P. cbv zeta in P.
  destruct (file_len f <? header_bytes); [discriminate|].
  destruct (le32 f 0 =? magic) eqn:M; [|discriminate].
  destruct (le32 f 4 =? version) eqn:V; [|discriminate].
  apply Z.eqb_eq in M, V. auto.
Qed.

(* --- Round trip --- *)

Lemma caps_flat_len : forall caps, file_len (flat_map le32_bytes caps) = 4 * Z.of_nat (length caps).
Proof.
  induction caps; [reflexivity|]. cbn [flat_map length].
  rewrite file_len_app, le32_bytes_len, IHcaps. lia.
Qed.

Lemma caps_read : forall caps pre t k,
  Forall (fun c => 0 <= c < 4294967296) caps ->
  file_len pre = header_bytes + 4 * k -> 0 <= k ->
  caps_from (pre ++ flat_map le32_bytes caps ++ t) k (length caps) = caps.
Proof.
  induction caps as [|c cs IH]; intros pre t k R L K; [reflexivity|].
  inversion R; subst. cbn [length caps_from flat_map]. f_equal.
  - unfold cap_at. rewrite <- L.
    replace (file_len pre) with (file_len pre + 0) by lia. rewrite le32_skip by lia.
    rewrite <- app_assoc. apply le32_read. assumption.
  - rewrite <- app_assoc. rewrite app_assoc.
    apply IH; [assumption | | lia].
    rewrite file_len_app, le32_bytes_len, L. lia.
Qed.

Lemma caps_from_prefix : forall f g n k,
  (forall j, k <= j < k + Z.of_nat n -> cap_at f j = cap_at g j) ->
  caps_from f k n = caps_from g k n.
Proof.
  induction n; intros k H; [reflexivity|]. cbn [caps_from]. f_equal.
  - apply H. lia.
  - apply IHn. intros j R. apply H. lia.
Qed.

Definition is_sorted (caps : list Z) : Prop :=
  forall j, (S j < length caps)%nat -> nth j caps 0 < nth (S j) caps 0.

Lemma caps_from_nth : forall n f k j, (j < n)%nat ->
  nth j (caps_from f k n) 0 = cap_at f (k + Z.of_nat j).
Proof.
  induction n; intros f k j L; [lia|]. cbn [caps_from].
  destruct j as [|j]; cbn [nth].
  - f_equal. lia.
  - rewrite IHn by lia. f_equal. lia.
Qed.

Lemma caps_from_len : forall n f k, length (caps_from f k n) = n.
Proof. induction n; intros; cbn; auto. Qed.

(* Any well-formed contents written out parse back to exactly that image. *)
Theorem parse_serialize : forall l n m io d o caps code data,
  let c := Z.of_nat (length caps) in
  let i := mkImage n m io c d o in
  0 <= n <= max_code l -> n < 18446744073709551616 ->
  0 <= m <= max_mem l -> m < 18446744073709551616 ->
  0 <= io <= max_io l -> io < 18446744073709551616 ->
  c <= max_caps l -> c < 18446744073709551616 ->
  d = file_len data -> d <= m -> d < 18446744073709551616 ->
  file_len code = 8 * n ->
  Forall (fun x => 0 <= x < 4294967296) caps -> is_sorted caps ->
  0 <= o < 18446744073709551616 -> Z.land o (allow_modules l) = o ->
  parse l (serialize i caps code data) = Accepted i
  /\ caps_from (serialize i caps code data) 0 (length caps) = caps.
Proof.
  intros l n m io d o caps code data c i Rn Rn' Rm Rm' Ri Ri' Rc Rc' Dl Dm Dd Cl Fc Sc Ro Ho.
  assert (Dn : 0 <= d) by (rewrite Dl; unfold file_len; lia).
  set (t := flat_map le32_bytes caps ++ code ++ data).
  assert (Tlen : file_len t = 4 * c + 8 * n + d).
  { unfold t. rewrite !file_len_app, caps_flat_len, Cl. lia. }
  (* Each field is found by skipping what precedes it. *)
  assert (Read : forall (a : list Z) v rest k,
             0 <= v < 18446744073709551616 -> k = file_len a ->
             le64 (a ++ le64_bytes v ++ rest) k = v).
  { intros. subst k. replace (file_len a) with (file_len a + 0) by lia.
    rewrite le64_skip by lia. apply le64_read. assumption. }
  set (s := serialize i caps code data).
  assert (Es : s = (le32_bytes magic ++ le32_bytes version) ++ le64_bytes n ++ le64_bytes m ++
                   le64_bytes io ++ le64_bytes c ++ le64_bytes d ++ le64_bytes o ++ t).
  { unfold s, serialize, t, i. cbn [i_code_len i_mem_size i_io_cap i_cap_count i_data_len i_modules].
    rewrite <- !app_assoc. reflexivity. }
  assert (Ln : le64 s 8 = n).
  { rewrite Es. apply Read; [lia | reflexivity]. }
  assert (Lm : le64 s 16 = m).
  { rewrite Es. rewrite app_assoc. apply Read; [lia | reflexivity]. }
  assert (Li : le64 s 24 = io).
  { rewrite Es. rewrite app_assoc, (app_assoc _ (le64_bytes m)). apply Read; [lia | reflexivity]. }
  assert (Lc : le64 s 32 = c).
  { rewrite Es. rewrite app_assoc, (app_assoc _ (le64_bytes m)), (app_assoc _ (le64_bytes io)).
    apply Read; [lia | reflexivity]. }
  assert (Ld : le64 s 40 = d).
  { rewrite Es. rewrite app_assoc, (app_assoc _ (le64_bytes m)), (app_assoc _ (le64_bytes io)),
       (app_assoc _ (le64_bytes c)).
    apply Read; [lia | reflexivity]. }
  assert (Lo : le64 s 48 = o).
  { rewrite Es. rewrite app_assoc, (app_assoc _ (le64_bytes m)), (app_assoc _ (le64_bytes io)),
       (app_assoc _ (le64_bytes c)), (app_assoc _ (le64_bytes d)).
    apply Read; [lia | reflexivity]. }
  assert (LM : le32 s 0 = magic).
  { rewrite Es. rewrite <- app_assoc. apply le32_read. unfold magic, version; lia. }
  assert (LV : le32 s 4 = version).
  { rewrite Es. rewrite <- app_assoc. change 4 with (file_len (le32_bytes magic) + 0).
    rewrite le32_skip by lia. apply le32_read. unfold magic, version; lia. }
  assert (Slen : file_len s = 56 + file_len t).
  { rewrite Es. rewrite !file_len_app, !le32_bytes_len, !le64_bytes_len. lia. }
  assert (Ccap : caps_from s 0 (length caps) = caps).
  { rewrite Es.
    replace ((le32_bytes magic ++ le32_bytes version) ++ le64_bytes n ++ le64_bytes m ++
             le64_bytes io ++ le64_bytes c ++ le64_bytes d ++ le64_bytes o ++ t)
      with (((le32_bytes magic ++ le32_bytes version) ++ le64_bytes n ++ le64_bytes m ++
             le64_bytes io ++ le64_bytes c ++ le64_bytes d ++ le64_bytes o) ++ t)
      by (rewrite <- !app_assoc; reflexivity).
    apply caps_read; [assumption | reflexivity | lia]. }
  split; [|exact Ccap].
  unfold parse. cbv zeta. fold s.
  rewrite Ln, Lm, Li, Lc, Ld, Lo, LM, LV, Slen, Tlen.
  change header_bytes with 56.
  destruct (56 + (4 * c + 8 * n + d) <? 56) eqn:E0; [apply Z.ltb_lt in E0; lia|].
  rewrite Z.eqb_refl. rewrite Z.eqb_refl. cbn [negb].
  destruct (max_code l <? n) eqn:E1; [apply Z.ltb_lt in E1; lia|].
  destruct (max_mem l <? m) eqn:E2; [apply Z.ltb_lt in E2; lia|].
  destruct (max_io l <? io) eqn:E3; [apply Z.ltb_lt in E3; lia|].
  destruct (max_caps l <? c) eqn:E4; [apply Z.ltb_lt in E4; lia|].
  destruct (m <? d) eqn:E5; [apply Z.ltb_lt in E5; lia|].
  destruct ((56 + (4 * c + 8 * n + d) - 56) / 4 <? c) eqn:E6.
  { apply Z.ltb_lt in E6. Z.div_mod_to_equations. lia. }
  destruct ((56 + (4 * c + 8 * n + d) - 56 - 4 * c) / 8 <? n) eqn:E7.
  { apply Z.ltb_lt in E7. Z.div_mod_to_equations. lia. }
  replace (d =? 56 + (4 * c + 8 * n + d) - 56 - 4 * c - 8 * n) with true
    by (symmetry; apply Z.eqb_eq; lia).
  cbn [negb].
  replace (caps_sorted s c) with true.
  - cbn [negb]. rewrite Ho, Z.eqb_refl. reflexivity.
  - symmetry. unfold caps_sorted. apply sorted_from_intro. intros j R.
    assert (Nat : (S (Z.to_nat j) < length caps)%nat) by lia.
    pose proof (Sc _ Nat) as Lt.
    rewrite <- Ccap in Lt. rewrite !caps_from_nth in Lt by lia.
    replace (0 + Z.of_nat (Z.to_nat j)) with j in Lt by lia.
    replace (0 + Z.of_nat (S (Z.to_nat j))) with (j + 1) in Lt by lia.
    exact Lt.
Qed.

(* --- One meaning, one file --- *)

Lemma imm_bytes_inv : forall a b c e,
  0 <= a < 256 -> 0 <= b < 256 -> 0 <= c < 256 -> 0 <= e < 256 ->
  le32_bytes (imm_of_bytes a b c e) = [a; b; c; e].
Proof.
  intros. unfold le32_bytes, imm_of_bytes.
  repeat f_equal; Z.div_mod_to_equations; lia.
Qed.

Lemma cons_bytes : forall x f, all_bytes (x :: f) -> 0 <= x < 256 /\ all_bytes f.
Proof. intros x f B. inversion B. auto. Qed.

Lemma le64_bytes_inv : forall (a b c e a' b' c' e' : Z) (v w : Z),
  0 <= a < 256 -> 0 <= b < 256 -> 0 <= c < 256 -> 0 <= e < 256 ->
  0 <= a' < 256 -> 0 <= b' < 256 -> 0 <= c' < 256 -> 0 <= e' < 256 ->
  v = imm_of_bytes a b c e -> w = imm_of_bytes a' b' c' e' ->
  le64_bytes (v + 4294967296 * w) = [a; b; c; e; a'; b'; c'; e'].
Proof.
  intros. subst. unfold le64_bytes.
  assert (R0 : 0 <= imm_of_bytes a b c e < 4294967296) by (unfold imm_of_bytes; lia).
  assert (R1 : 0 <= imm_of_bytes a' b' c' e' < 4294967296) by (unfold imm_of_bytes; lia).
  replace ((imm_of_bytes a b c e + 4294967296 * imm_of_bytes a' b' c' e') mod 4294967296)
    with (imm_of_bytes a b c e) by (Z.div_mod_to_equations; lia).
  replace ((imm_of_bytes a b c e + 4294967296 * imm_of_bytes a' b' c' e') / 4294967296)
    with (imm_of_bytes a' b' c' e') by (Z.div_mod_to_equations; lia).
  rewrite !imm_bytes_inv by assumption. reflexivity.
Qed.

Lemma caps_flat_inv : forall n b t k q,
  length b = (4 * n)%nat -> all_bytes b -> 0 <= k ->
  file_len q = header_bytes + 4 * k ->
  flat_map le32_bytes (caps_from (q ++ b ++ t) k n) = b.
Proof.
  induction n; intros b t k q L B K Q.
  - destruct b; [reflexivity | cbn in L; lia].
  - destruct b as [|x0 [|x1 [|x2 [|x3 b']]]]; try (cbn in L; lia).
    apply cons_bytes in B as [B0 B]. apply cons_bytes in B as [B1 B].
    apply cons_bytes in B as [B2 B]. apply cons_bytes in B as [B3 B].
    cbn [caps_from flat_map].
    assert (C : cap_at (q ++ (x0 :: x1 :: x2 :: x3 :: b') ++ t) k = imm_of_bytes x0 x1 x2 x3).
    { unfold cap_at. rewrite <- Q. replace (file_len q) with (file_len q + 0) by lia.
      rewrite le32_skip by lia. reflexivity. }
    rewrite C, imm_bytes_inv by assumption. cbn [app].
    f_equal; f_equal; f_equal; f_equal.
    replace (q ++ x0 :: x1 :: x2 :: x3 :: b' ++ t) with ((q ++ [x0; x1; x2; x3]) ++ b' ++ t)
      by (rewrite <- app_assoc; reflexivity).
    apply IHn; try assumption.
    + cbn in L. lia.
    + lia.
    + rewrite file_len_app, Q. change (file_len [x0; x1; x2; x3]) with 4. lia.
Qed.

Lemma skipn_exact : forall (a b : list Z) k, length a = k -> skipn k (a ++ b) = b.
Proof. induction a; intros b k L; subst; cbn; auto. Qed.

Lemma firstn_exact : forall (a b : list Z) k, length a = k -> firstn k (a ++ b) = a.
Proof. induction a; intros b k L; subst; cbn; [auto | f_equal; auto]. Qed.

Definition code_of (f : list Z) (i : Image) : list Z :=
  firstn (Z.to_nat (8 * i_code_len i)) (skipn (Z.to_nat (code_off i)) f).

Definition data_of (f : list Z) (i : Image) : list Z :=
  skipn (Z.to_nat (data_off i)) f.

Lemma all_bytes_skipn : forall n f, all_bytes f -> all_bytes (skipn n f).
Proof.
  intros n f B. unfold all_bytes in *. rewrite <- (firstn_skipn n f) in B.
  apply Forall_app in B. tauto.
Qed.

Lemma all_bytes_firstn : forall n f, all_bytes f -> all_bytes (firstn n f).
Proof.
  intros n f B. unfold all_bytes in *. rewrite <- (firstn_skipn n f) in B.
  apply Forall_app in B. tauto.
Qed.

Lemma split4 : forall a t, length a = 4%nat -> all_bytes a -> le32_bytes (le32 (a ++ t) 0) = a.
Proof.
  intros a t L B.
  destruct a as [|x0 [|x1 [|x2 [|x3 [|? ?]]]]]; try (cbn in L; lia).
  apply cons_bytes in B as [B0 B]. apply cons_bytes in B as [B1 B].
  apply cons_bytes in B as [B2 B]. apply cons_bytes in B as [B3 _].
  change (le32 ([x0; x1; x2; x3] ++ t) 0) with (imm_of_bytes x0 x1 x2 x3).
  apply imm_bytes_inv; assumption.
Qed.

Lemma split8 : forall a t, length a = 8%nat -> all_bytes a -> le64_bytes (le64 (a ++ t) 0) = a.
Proof.
  intros a t L B.
  destruct a as [|x0 [|x1 [|x2 [|x3 [|y0 [|y1 [|y2 [|y3 [|? ?]]]]]]]]]; try (cbn in L; lia).
  apply cons_bytes in B as [B0 B]. apply cons_bytes in B as [B1 B].
  apply cons_bytes in B as [B2 B]. apply cons_bytes in B as [B3 B].
  apply cons_bytes in B as [C0 B]. apply cons_bytes in B as [C1 B].
  apply cons_bytes in B as [C2 B]. apply cons_bytes in B as [C3 _].
  change (le64 ([x0; x1; x2; x3; y0; y1; y2; y3] ++ t) 0)
    with (imm_of_bytes x0 x1 x2 x3 + 4294967296 * imm_of_bytes y0 y1 y2 y3).
  eapply le64_bytes_inv; eauto.
Qed.

Lemma split_at : forall (f : list Z) k, f = firstn k f ++ skipn k f.
Proof. intros. symmetry. apply firstn_skipn. Qed.

Lemma peel32 : forall f k, all_bytes f -> (k + 4 <= length f)%nat ->
  skipn k f = le32_bytes (le32 f (Z.of_nat k)) ++ skipn (k + 4) f.
Proof.
  intros f k B L.
  set (r := skipn k f).
  assert (Lk : length (firstn k f) = k) by (rewrite length_firstn; lia).
  assert (Lr : (4 <= length r)%nat) by (unfold r; rewrite length_skipn; lia).
  assert (E : le32 f (Z.of_nat k) = le32 (firstn 4 r ++ skipn 4 r) 0).
  { rewrite firstn_skipn. rewrite (split_at f k) at 1.
    replace (Z.of_nat k) with (file_len (firstn k f) + 0) by (unfold file_len; lia).
    apply le32_skip. lia. }
  rewrite E, split4.
  - replace (skipn (k + 4) f) with (skipn 4 r).
    + symmetry. apply firstn_skipn.
    + unfold r. rewrite skipn_skipn. f_equal. lia.
  - rewrite length_firstn. lia.
  - apply all_bytes_firstn, all_bytes_skipn, B.
Qed.

Lemma peel64 : forall f k, all_bytes f -> (k + 8 <= length f)%nat ->
  skipn k f = le64_bytes (le64 f (Z.of_nat k)) ++ skipn (k + 8) f.
Proof.
  intros f k B L.
  set (r := skipn k f).
  assert (Lk : length (firstn k f) = k) by (rewrite length_firstn; lia).
  assert (Lr : (8 <= length r)%nat) by (unfold r; rewrite length_skipn; lia).
  assert (E : le64 f (Z.of_nat k) = le64 (firstn 8 r ++ skipn 8 r) 0).
  { rewrite firstn_skipn. rewrite (split_at f k) at 1.
    replace (Z.of_nat k) with (file_len (firstn k f) + 0) by (unfold file_len; lia).
    apply le64_skip. lia. }
  rewrite E, split8.
  - replace (skipn (k + 8) f) with (skipn 8 r).
    + symmetry. apply firstn_skipn.
    + unfold r. rewrite skipn_skipn. f_equal. lia.
  - rewrite length_firstn. lia.
  - apply all_bytes_firstn, all_bytes_skipn, B.
Qed.

(* Every accepted file is exactly the serialization of what it was parsed into. So there
   is no padding, no slack and no second spelling, and a hash of a file identifies its
   meaning. *)
Theorem serialize_parse : forall l f i, all_bytes f ->
  parse l f = Accepted i ->
  f = serialize i (caps_from f 0 (Z.to_nat (i_cap_count i))) (code_of f i) (data_of f i).
Proof.
  intros l f i B P.
  destruct (parse_accepted l f i B P) as (Rn & _ & _ & Rc & Rd & Len & _).
  destruct (magic_required l f i P) as [M V].
  assert (Fields : i_code_len i = le64 f 8 /\ i_mem_size i = le64 f 16 /\ i_io_cap i = le64 f 24 /\
                   i_cap_count i = le64 f 32 /\ i_data_len i = le64 f 40 /\ i_modules i = le64 f 48).
  { unfold parse in P. cbv zeta in P.
    repeat match goal with
    | P : context [if ?c then _ else _] |- _ => destruct c; [try discriminate P | try discriminate P]
    end; try discriminate P.
    inversion P; subst i. cbn. repeat split. }
  destruct Fields as (Fn & Fm & Fi & Fc & Fd & Fo).
  unfold data_off, code_off, header_bytes in Len.
  set (nc := Z.to_nat (i_cap_count i)).
  set (nn := Z.to_nat (i_code_len i)).
  assert (Lf : length f = (56 + 4 * nc + 8 * nn + Z.to_nat (i_data_len i))%nat).
  { unfold file_len in Len. unfold nc, nn. lia. }
  assert (S0 : skipn 0 f = le32_bytes (le32 f 0) ++ skipn 4 f) by (apply (peel32 f 0); [exact B | lia]).
  assert (S1 : skipn 4 f = le32_bytes (le32 f 4) ++ skipn 8 f) by (apply (peel32 f 4); [exact B | lia]).
  assert (S2 : skipn 8 f = le64_bytes (le64 f 8) ++ skipn 16 f) by (apply (peel64 f 8); [exact B | lia]).
  assert (S3 : skipn 16 f = le64_bytes (le64 f 16) ++ skipn 24 f) by (apply (peel64 f 16); [exact B | lia]).
  assert (S4 : skipn 24 f = le64_bytes (le64 f 24) ++ skipn 32 f) by (apply (peel64 f 24); [exact B | lia]).
  assert (S5 : skipn 32 f = le64_bytes (le64 f 32) ++ skipn 40 f) by (apply (peel64 f 32); [exact B | lia]).
  assert (S6 : skipn 40 f = le64_bytes (le64 f 40) ++ skipn 48 f) by (apply (peel64 f 40); [exact B | lia]).
  assert (S7 : skipn 48 f = le64_bytes (le64 f 48) ++ skipn 56 f) by (apply (peel64 f 48); [exact B | lia]).
  set (T := skipn 56 f) in *.
  set (cs := firstn (4 * nc) T).
  set (T2 := skipn (4 * nc) T).
  set (cd := firstn (8 * nn) T2).
  set (dt := skipn (8 * nn) T2).
  assert (ET : T = cs ++ cd ++ dt).
  { unfold cd, dt. rewrite firstn_skipn. unfold cs, T2. rewrite firstn_skipn. reflexivity. }
  assert (LT : length T = (4 * nc + 8 * nn + Z.to_nat (i_data_len i))%nat).
  { unfold T. rewrite length_skipn. lia. }
  assert (Lcs : length cs = (4 * nc)%nat) by (unfold cs; rewrite length_firstn; lia).
  assert (LT2 : length T2 = (8 * nn + Z.to_nat (i_data_len i))%nat) by (unfold T2; rewrite length_skipn; lia).
  assert (Lcd : length cd = (8 * nn)%nat) by (unfold cd; rewrite length_firstn; lia).
  assert (Bcs : all_bytes cs) by (apply all_bytes_firstn, all_bytes_skipn, B).
  assert (Ef : f = firstn 56 f ++ T) by apply split_at.
  assert (L56 : length (firstn 56 f) = 56%nat) by (rewrite length_firstn; lia).
  assert (Caps : flat_map le32_bytes (caps_from f 0 nc) = cs).
  { pose proof (caps_flat_inv nc cs (cd ++ dt) 0 (firstn 56 f)) as H.
    rewrite <- ET, <- Ef in H. apply H; try assumption; try lia.
    unfold file_len. rewrite L56. reflexivity. }
  assert (Code : code_of f i = cd).
  { unfold code_of, code_off, header_bytes.
    replace (Z.to_nat (8 * i_code_len i)) with (8 * nn)%nat by (unfold nn; lia).
    replace (Z.to_nat (56 + 4 * i_cap_count i)) with (56 + 4 * nc)%nat by (unfold nc; lia).
    replace (skipn (56 + 4 * nc) f) with T2.
    - unfold cd. reflexivity.
    - unfold T2, T. rewrite skipn_skipn. f_equal. lia. }
  assert (Data : data_of f i = dt).
  { unfold data_of, data_off, code_off, header_bytes.
    replace (Z.to_nat (56 + 4 * i_cap_count i + 8 * i_code_len i)) with (56 + 4 * nc + 8 * nn)%nat by (unfold nc, nn; lia).
    unfold dt, T2, T. rewrite !skipn_skipn. f_equal. lia. }
  unfold serialize. rewrite Caps, Code, Data, <- ET, <- Fn, <- Fm, <- Fi, <- Fc, <- Fd, <- Fo in *.
  rewrite <- M, <- V.
  transitivity (skipn 0 f); [reflexivity|].
  rewrite S0, S1, S2, S3, S4, S5, S6, S7, Fn, Fm, Fi, Fc, Fd, Fo. reflexivity.
Qed.

(* --- Capabilities --- *)

(* A file holds only what the host allowed, and only what it asked for. *)
Theorem grant_within_allowed : forall allow f i c,
  grant_ok allow f i = true -> granted (loaded_prog f i) c = true -> allowed allow c = true.
Proof.
  intros allow f i c G H. cbn in H. unfold requested in H.
  apply existsb_exists in H as [x [Hx Eq]]. apply Z.eqb_eq in Eq. subst x.
  unfold grant_ok in G. rewrite forallb_forall in G. apply G, Hx.
Qed.

Theorem grant_only_requested : forall f i c,
  requested f i c = false -> granted (loaded_prog f i) c = false.
Proof. auto. Qed.

(* Refused means some capability the file requested is one the host does not allow. *)
Theorem grant_refused : forall allow f i,
  grant_ok allow f i = false -> exists c, requested f i c = true /\ allowed allow c = false.
Proof.
  intros allow f i G. unfold grant_ok in G.
  assert (E : exists c, In c (caps_from f 0 (Z.to_nat (i_cap_count i))) /\ allowed allow c = false).
  { destruct (existsb (fun c => negb (allowed allow c)) (caps_from f 0 (Z.to_nat (i_cap_count i)))) eqn:X.
    - apply existsb_exists in X as [c [Hc N]]. exists c. split; [exact Hc | now apply negb_true_iff].
    - exfalso. assert (A : forallb (allowed allow) (caps_from f 0 (Z.to_nat (i_cap_count i))) = true).
      { apply forallb_forall. intros x Hx. destruct (allowed allow x) eqn:Ax; [reflexivity|].
        assert (Y : existsb (fun c => negb (allowed allow c)) (caps_from f 0 (Z.to_nat (i_cap_count i))) = true).
        { apply existsb_exists. exists x. split; [exact Hx | rewrite Ax; reflexivity]. }
        congruence. }
      congruence. }
  destruct E as [c [Hc Hn]]. exists c. split; [|exact Hn].
  unfold requested. apply existsb_exists. exists c. split; [exact Hc | apply Z.eqb_refl].
Qed.

Lemma caps_from_range : forall f n k c, all_bytes f ->
  In c (caps_from f k n) -> 0 <= c < 4294967296.
Proof.
  induction n; intros k c B H; [destruct H|].
  cbn [caps_from In] in H. destruct H as [<-|H].
  - apply le32_range, B.
  - eapply IHn; eauto.
Qed.

(* A capability number is what fits in 4 bytes, so a table lookup never sees a negative. *)
Theorem requested_range : forall f i c, all_bytes f ->
  requested f i c = true -> 0 <= c < 4294967296.
Proof.
  intros f i c B R. unfold requested in R. apply existsb_exists in R as [x [Hx E]].
  apply Z.eqb_eq in E. subst x. eapply caps_from_range; eauto.
Qed.

(* --- What a file becomes --- *)

Theorem loaded_state_wf : forall f i fuel, all_bytes f -> fuel >= 0 ->
  state_wf (loaded_state f i fuel).
Proof.
  intros f i fu B Hf. unfold loaded_state, state_wf. cbn.
  repeat split; try lia; try discriminate.
  all: try (unfold word_mod; lia).
  - unfold load_mem. destruct (_ && _); [apply byte_at_range; exact B | lia].
  - unfold load_mem. destruct (_ && _); [apply byte_at_range; exact B | lia].
Qed.

(* Fetching instruction k of the loaded program reads the k-th 8 bytes of the code
   section, and memory starts as the data section then zeros. *)
Theorem loaded_code_exact : forall f i x,
  code_byte (loaded_prog f i) x = byte_at f (code_off i + x).
Proof. reflexivity. Qed.

Theorem loaded_mem_exact : forall f i fuel x,
  mem (loaded_state f i fuel) x =
    if (0 <=? x) && (x <? i_data_len i) then byte_at f (data_off i + x) else 0.
Proof. reflexivity. Qed.

(* A program holds exactly the modules its file asked for, which the host allowed. *)
Theorem loaded_modules : forall l f i, all_bytes f -> parse l f = Accepted i ->
  Z.land (modules (loaded_prog f i)) (allow_modules l) = modules (loaded_prog f i).
Proof.
  intros l f i B P. destruct (parse_accepted l f i B P) as (_ & _ & _ & _ & _ & _ & _ & _ & H). exact H.
Qed.

Theorem loaded_sizes : forall f i,
  code_len (loaded_prog f i) = i_code_len i /\ mem_size (loaded_prog f i) = i_mem_size i /\
  io_cap (loaded_prog f i) = i_io_cap i.
Proof. auto. Qed.
