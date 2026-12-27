(* Stage 2 of docs/design/homomorphic.md: the range certificate and its checker on NTL, and the lowering of an ALU op to a
   circuit gate.

   Two things are proved here, matching the stage-2 row of the plan.

   lower_alu_correct: an NTL integer ALU op lowers to one circuit gate whose plaintext meaning is exactly the op's value
   (alu_eval). Addition lowers to the computed-bound GAdd gate; subtraction and the bitwise ops lower to the general
   declared-bound GBin gate, whose output range the certificate supplies (their result's range is not a plain function of the
   operands' ranges). The theorem holds for every ALU op; the stage-2 deliverable names add, sub, and, or, xor.

   cert_check_sound: the range certificate is PER-POINT. Rather than one global bound per register, a bound ENVIRONMENT evolves op
   by op (cert_env): each write records the destination's inferred output bound into the environment, leaving the others. The
   checker cert_check accepts a straight-line block of the integer, compare and public-memory operations (every supported op;
   host, div/rem and float ops are refused). Soundness is that an accepted block, run on the machine's own NTL semantics
   (nops_eval), keeps every register within the inferred bound AT EACH POINT (cert_envs folds cert_env through the block): the
   inferred environment over-approximates the real register values, for every input. Making the bound point-local makes register
   reuse across incompatible bounds sound -- the SSA / per-point model. This is the NTL-level companion of fheCircuit's
   eval_in_bounds, and the fact a later lowering proof (stage 4) uses to know the circuit it emits is well formed.

   The bitwise word facts the checker rests on (w2n (x && y) <= w2n x, w2n (x || y) <= w2n x + w2n y, same for xor) are proved
   first; they are the "more word lemmas" the design anticipated for the bitwise gates. *)

Theory fheLower
Ancestors
  fheCircuit ntl machine words arithmetic list
Libs
  wordsLib blastLib

(* ---- Word facts for the bitwise ALU ops ---- *)

(* AND never sets a bit its left operand lacks, so its value is below the left operand's; by symmetry, below the right's too.
   Hence MIN of the two operand bounds is a sound range for an AND, though the checker below uses the uniform sum bound. *)
Theorem w2n_and_le1:
  !x y:word64. w2n (x && y) <= w2n x
Proof
  rpt strip_tac \\ simp [GSYM WORD_LS] \\ blastLib.BBLAST_TAC
QED

Theorem w2n_and_le2:
  !x y:word64. w2n (x && y) <= w2n y
Proof
  rpt strip_tac \\ simp [GSYM WORD_LS] \\ blastLib.BBLAST_TAC
QED

(* OR's value is at most the sum of the operands' values: x || y = (x && ~y) + y with the two addends bit-disjoint, so the
   machine add does not wrap and its w2n is the natural sum, which the AND bound caps by w2n x + w2n y. *)
Theorem w2n_or_le:
  !x y:word64. w2n (x || y) <= w2n x + w2n y
Proof
  rpt strip_tac
  \\ ‘(x && ~y) && y = 0w:word64’ by blastLib.BBLAST_TAC
  \\ ‘(x:word64) || y = (x && ~y) + y’ by
       (‘(x && ~y) + y = (x && ~y) || y’ by (irule WORD_ADD_OR \\ asm_rewrite_tac [])
        \\ ‘(x && ~y) || y = x || y’ by blastLib.BBLAST_TAC
        \\ fs [])
  \\ pop_assum SUBST1_TAC
  \\ ‘w2n ((x && ~y) + y) <= w2n (x && ~y) + w2n y’ by
       (‘(x && ~y) + y = n2w (w2n (x && ~y) + w2n y)’ by metis_tac [word_add_n2w, n2w_w2n]
        \\ pop_assum SUBST1_TAC \\ simp [w2n_n2w] \\ irule MOD_LESS_EQ \\ simp [])
  \\ ‘w2n (x && ~y) <= w2n x’ by (simp [GSYM WORD_LS] \\ blastLib.BBLAST_TAC)
  \\ decide_tac
QED

(* XOR sets only bits OR sets, so its value is at most OR's, hence at most the sum. *)
Theorem w2n_xor_le:
  !x y:word64. w2n (x ?? y) <= w2n x + w2n y
Proof
  rpt strip_tac
  \\ ‘(x:word64) ?? y <=+ x || y’ by blastLib.BBLAST_TAC
  \\ ‘w2n (x ?? y) <= w2n (x || y)’ by fs [WORD_LS]
  \\ ‘w2n ((x:word64) || y) <= w2n x + w2n y’ by metis_tac [w2n_or_le]
  \\ decide_tac
QED

(* ---- Lowering one ALU op to a gate ---- *)

(* Addition's range is the sum of its operands' ranges, which GAdd computes; every other ALU op lowers to the general
   declared-bound gate GBin carrying the op and the certificate's output bound ob. *)
Definition lower_alu_def:
  lower_alu f (a:num) (b:num) (ob:num) =
    case f of
    | Add => GAdd a b
    | _   => GBin (\x y. alu_eval f x y) a b ob
End

(* The lowered gate's plaintext meaning is exactly the ALU op applied to the operand handles' values. Stated for every f;
   add, sub, and, or, xor are the stage-2 ops. *)
Theorem lower_alu_correct:
  !f a b ob inp env.
    gate_val inp env (lower_alu f a b ob) =
    alu_eval f (FST (EL a env)) (FST (EL b env))
Proof
  Cases_on ‘f’ \\ simp [lower_alu_def, gate_val_def, alu_eval_def]
QED

(* ---- The conditional select lowers to the encrypted-select gate ---- *)

(* if-conversion replaces a branch on a secret by the sel instruction (machine: Sel, NTL: NSel), which this lowering sends to
   one GSelect gate: condition handle c, then-handle a, else-handle b, exactly GSelect's operand order. *)
Definition lower_sel_def:
  lower_sel (c:num) (a:num) (b:num) = GSelect c a b
End

(* The value NSel writes, in closed form: condition register nonzero picks the then register, else the else register -- the same
   whole-word nonzero test the GSelect gate uses. *)
Theorem nsel_eval:
  !fo host p a b c d s w.
    nop_eval fo host p (NSel a b c d) s w =
    (INL (set_r s a (if s.regs b <> 0w then s.regs c else s.regs d)), w)
Proof
  simp [nop_eval_def]
QED

(* The payoff: with the three operand handles holding the condition, then, and else register values, the lowered GSelect gate's
   plaintext value is exactly the value sel writes. This closes if-conversion -> encrypted select at the plaintext level. *)
Theorem lower_sel_correct:
  !hc ha hb inp env cond tval eval.
    FST (EL hc env) = cond /\ FST (EL ha env) = tval /\ FST (EL hb env) = eval ==>
    gate_val inp env (lower_sel hc ha hb) =
    (if cond <> 0w then tval else eval)
Proof
  rw [lower_sel_def, gate_val_def]
QED

(* ---- The range certificate and its checker on NTL ---- *)

(* A certificate gives each register an exclusive bound: the register's value, as w2n, is proved to stay below it. *)
Definition regs_ok_def:
  regs_ok cert (r:num -> word64) = !k. w2n (r k) < cert k
End

(* The register update a write performs keeps the certificate if the written value is within the destination's bound. *)
Theorem regs_ok_set_r:
  !cert s a v. regs_ok cert s.regs /\ w2n v < cert a ==> regs_ok cert (set_r s a v).regs
Proof
  rw [set_r_def] \\ fs [regs_ok_def, set_reg_def, combinTheory.APPLY_UPDATE_THM]
  \\ rw [] \\ fs []
QED

(* Updating register a to a value within a (possibly new) bound ob keeps the environment: the updated environment binds a to ob
   and is unchanged elsewhere, so every register still sits below its bound. This is the per-point companion of regs_ok_set_r,
   which held the environment fixed; here the destination's bound may change at this point. *)
Theorem regs_ok_upd:
  !env a ob s v. regs_ok env s.regs /\ w2n v < ob ==> regs_ok ((a =+ ob) env) (set_r s a v).regs
Proof
  rw [set_r_def] \\ fs [regs_ok_def, set_reg_def, combinTheory.APPLY_UPDATE_THM]
  \\ rw [] \\ fs []
QED

(* The per-point bound transform: the environment AFTER an op, inferring the destination's output bound from the PRE-point
   environment. add/and/or/xor: the sum of operand bounds; sub and a load: the full word; a compare (Ltu/Eq/Slt): 2, since it
   yields 0 or 1 regardless of operands; a move: the source's bound; a load-immediate: the immediate's value plus one. A store
   writes no register, and an unsupported op is refused by cert_nop_ok, so both leave the environment unchanged. *)
Definition cert_env_def:
  cert_env env op =
    case op of
    | NLi a imm => (a =+ (w2n (sw2sw imm : word64) + 1)) env
    | NMov a b => (a =+ env b) env
    | NAlu f a b c =>
        (case f of
         | Add => (a =+ (env b + env c)) env
         | And => (a =+ (env b + env c)) env
         | Or  => (a =+ (env b + env c)) env
         | Xor => (a =+ (env b + env c)) env
         | Sub => (a =+ dimword (:64)) env
         | Ltu => (a =+ 2) env
         | Eq  => (a =+ 2) env
         | Slt => (a =+ 2) env
         | _   => env)
    | NLoad wd a b imm => (a =+ dimword (:64)) env
    | _ => env
End

(* The per-operation support check. The integer ALU ops this stage covers, the secret COMPARES (Ltu/Eq/Slt, required by the full
   secret-control-flow surface), a load/store at a public address, a load-immediate and a move are accepted; every other NTL
   operation is refused (host, div/rem, floats, and ALU ops whose range is a later stage). The bound each accepted op produces is
   inferred by cert_env, so this check carries no bound arithmetic -- it only decides which ops are in the fragment. *)
Definition cert_nop_ok_def:
  cert_nop_ok op =
    case op of
    | NLi a imm => T
    | NMov a b => T
    | NAlu f a b c =>
        (case f of
         | Add => T
         | Sub => T
         | And => T
         | Or  => T
         | Xor => T
         | Ltu => T
         | Eq  => T
         | Slt => T
         | _   => F)
    | NLoad wd a b imm => T
    | NStore wd a b imm => T
    | _ => F
End

(* Per-operation soundness, one lemma per accepted op shape. Keeping them separate makes a failure name the exact op in the
   build log (rather than a generic cert_nop_sound failure), and keeps each discharge small. cert_nop_sound just dispatches. *)

Theorem cert_nop_sound_NLi:
  !fo host p a imm s w env. regs_ok env s.regs ==>
    ?s' w'. nop_eval fo host p (NLi a imm) s w = (INL s', w') /\
            regs_ok (cert_env env (NLi a imm)) s'.regs
Proof
  rpt strip_tac \\ simp [nop_eval_def, LET_THM, cert_env_def]
  \\ irule regs_ok_upd \\ conj_tac >| [decide_tac, fs [regs_ok_def]]
QED

Theorem cert_nop_sound_NMov:
  !fo host p a b s w env. regs_ok env s.regs ==>
    ?s' w'. nop_eval fo host p (NMov a b) s w = (INL s', w') /\
            regs_ok (cert_env env (NMov a b)) s'.regs
Proof
  rpt strip_tac \\ simp [nop_eval_def, LET_THM, cert_env_def]
  \\ irule regs_ok_upd \\ fs [regs_ok_def]
QED

Theorem cert_nop_sound_NLoad:
  !fo host p wd a b imm s w env. regs_ok env s.regs ==>
    ?s' w'. nop_eval fo host p (NLoad wd a b imm) s w = (INL s', w') /\
            regs_ok (cert_env env (NLoad wd a b imm)) s'.regs
Proof
  rpt strip_tac \\ simp [nop_eval_def, LET_THM, cert_env_def]
  \\ irule regs_ok_upd \\ conj_tac
  >| [ONCE_REWRITE_TAC [GSYM (EVAL “dimword (:64)”)] \\ simp [w2n_lt], fs [regs_ok_def]]
QED

Theorem cert_nop_sound_NStore:
  !fo host p wd a b imm s w env. regs_ok env s.regs ==>
    ?s' w'. nop_eval fo host p (NStore wd a b imm) s w = (INL s', w') /\
            regs_ok (cert_env env (NStore wd a b imm)) s'.regs
Proof
  rpt strip_tac \\ simp [nop_eval_def, LET_THM, cert_env_def] \\ fs [regs_ok_def]
QED

Theorem cert_nop_sound_Add:
  !fo host p a b c s w env. regs_ok env s.regs ==>
    ?s' w'. nop_eval fo host p (NAlu Add a b c) s w = (INL s', w') /\
            regs_ok (cert_env env (NAlu Add a b c)) s'.regs
Proof
  rpt strip_tac
  \\ ‘w2n (s.regs b) < env b ∧ w2n (s.regs c) < env c’ by fs [regs_ok_def]
  \\ simp [nop_eval_def, LET_THM, alu_eval_def, cert_env_def]
  \\ irule regs_ok_upd \\ conj_tac
  >| [(‘w2n (s.regs b + s.regs c) <= w2n (s.regs b) + w2n (s.regs c)’ by metis_tac [w2n_add_le]
       \\ decide_tac),
      fs [regs_ok_def]]
QED

Theorem cert_nop_sound_Sub:
  !fo host p a b c s w env. regs_ok env s.regs ==>
    ?s' w'. nop_eval fo host p (NAlu Sub a b c) s w = (INL s', w') /\
            regs_ok (cert_env env (NAlu Sub a b c)) s'.regs
Proof
  rpt strip_tac \\ simp [nop_eval_def, LET_THM, alu_eval_def, cert_env_def]
  \\ irule regs_ok_upd \\ conj_tac
  >| [ONCE_REWRITE_TAC [GSYM (EVAL “dimword (:64)”)] \\ simp [w2n_lt], fs [regs_ok_def]]
QED

Theorem cert_nop_sound_And:
  !fo host p a b c s w env. regs_ok env s.regs ==>
    ?s' w'. nop_eval fo host p (NAlu And a b c) s w = (INL s', w') /\
            regs_ok (cert_env env (NAlu And a b c)) s'.regs
Proof
  rpt strip_tac
  \\ ‘w2n (s.regs b) < env b’ by fs [regs_ok_def]
  \\ simp [nop_eval_def, LET_THM, alu_eval_def, cert_env_def]
  \\ irule regs_ok_upd \\ conj_tac
  >| [(‘w2n (s.regs b && s.regs c) <= w2n (s.regs b)’ by metis_tac [w2n_and_le1] \\ decide_tac),
      fs [regs_ok_def]]
QED

Theorem cert_nop_sound_Or:
  !fo host p a b c s w env. regs_ok env s.regs ==>
    ?s' w'. nop_eval fo host p (NAlu Or a b c) s w = (INL s', w') /\
            regs_ok (cert_env env (NAlu Or a b c)) s'.regs
Proof
  rpt strip_tac
  \\ ‘w2n (s.regs b) < env b ∧ w2n (s.regs c) < env c’ by fs [regs_ok_def]
  \\ simp [nop_eval_def, LET_THM, alu_eval_def, cert_env_def]
  \\ irule regs_ok_upd \\ conj_tac
  >| [(‘w2n (s.regs b || s.regs c) <= w2n (s.regs b) + w2n (s.regs c)’ by metis_tac [w2n_or_le]
       \\ decide_tac),
      fs [regs_ok_def]]
QED

Theorem cert_nop_sound_Xor:
  !fo host p a b c s w env. regs_ok env s.regs ==>
    ?s' w'. nop_eval fo host p (NAlu Xor a b c) s w = (INL s', w') /\
            regs_ok (cert_env env (NAlu Xor a b c)) s'.regs
Proof
  rpt strip_tac
  \\ ‘w2n (s.regs b) < env b ∧ w2n (s.regs c) < env c’ by fs [regs_ok_def]
  \\ simp [nop_eval_def, LET_THM, alu_eval_def, cert_env_def]
  \\ irule regs_ok_upd \\ conj_tac
  >| [(‘w2n (s.regs b ?? s.regs c) <= w2n (s.regs b) + w2n (s.regs c)’ by metis_tac [w2n_xor_le]
       \\ decide_tac),
      fs [regs_ok_def]]
QED

Theorem cert_nop_sound_Ltu:
  !fo host p a b c s w env. regs_ok env s.regs ==>
    ?s' w'. nop_eval fo host p (NAlu Ltu a b c) s w = (INL s', w') /\
            regs_ok (cert_env env (NAlu Ltu a b c)) s'.regs
Proof
  rpt strip_tac \\ simp [nop_eval_def, LET_THM, alu_eval_def, cert_env_def]
  \\ irule regs_ok_upd \\ conj_tac >| [(IF_CASES_TAC \\ EVAL_TAC), fs [regs_ok_def]]
QED

Theorem cert_nop_sound_Eq:
  !fo host p a b c s w env. regs_ok env s.regs ==>
    ?s' w'. nop_eval fo host p (NAlu Eq a b c) s w = (INL s', w') /\
            regs_ok (cert_env env (NAlu Eq a b c)) s'.regs
Proof
  rpt strip_tac \\ simp [nop_eval_def, LET_THM, alu_eval_def, cert_env_def]
  \\ irule regs_ok_upd \\ conj_tac >| [(IF_CASES_TAC \\ EVAL_TAC), fs [regs_ok_def]]
QED

Theorem cert_nop_sound_Slt:
  !fo host p a b c s w env. regs_ok env s.regs ==>
    ?s' w'. nop_eval fo host p (NAlu Slt a b c) s w = (INL s', w') /\
            regs_ok (cert_env env (NAlu Slt a b c)) s'.regs
Proof
  rpt strip_tac \\ simp [nop_eval_def, LET_THM, alu_eval_def, cert_env_def]
  \\ irule regs_ok_upd \\ conj_tac >| [(IF_CASES_TAC \\ EVAL_TAC), fs [regs_ok_def]]
QED

(* One accepted operation preserves the per-point environment and never stops the machine: running it from a state within the
   pre-environment lands in a state within the post-environment cert_env computes. Dispatches to the per-op lemmas above. *)
Theorem cert_nop_sound:
  !fo host p op s w env.
    cert_nop_ok op /\ regs_ok env s.regs ==>
    ?s' w'. nop_eval fo host p op s w = (INL s', w') /\ regs_ok (cert_env env op) s'.regs
Proof
  rpt strip_tac \\ Cases_on ‘op’ \\ fs [cert_nop_ok_def]
  >~ [‘NLi a imm’] >- metis_tac [cert_nop_sound_NLi]
  >~ [‘NMov a b’] >- metis_tac [cert_nop_sound_NMov]
  >~ [‘NLoad wd a b imm’] >- metis_tac [cert_nop_sound_NLoad]
  >~ [‘NStore wd a b imm’] >- metis_tac [cert_nop_sound_NStore]
  \\ rename1 ‘NAlu f d b c’
  \\ Cases_on ‘f’ \\ fs [cert_nop_ok_def]
  \\ metis_tac [cert_nop_sound_Add, cert_nop_sound_Sub, cert_nop_sound_And,
                cert_nop_sound_Or, cert_nop_sound_Xor, cert_nop_sound_Ltu,
                cert_nop_sound_Eq, cert_nop_sound_Slt]
QED

(* The checker over a straight-line block: every operation must be a supported op (the bounds themselves are inferred, not
   supplied, so the check carries no environment). *)
Definition cert_check_def:
  cert_check ops = EVERY cert_nop_ok ops
End

(* The environment after a whole block: fold the per-point transform through it. *)
Definition cert_envs_def:
  cert_envs env [] = env /\
  cert_envs env (op::ops) = cert_envs (cert_env env op) ops
End

(* Soundness: an accepted block, run under the machine's own NTL semantics, keeps every register within the inferred environment
   at the end (cert_envs) and never stops. The inferred ranges therefore over-approximate the real register values, for every
   input. *)
Theorem cert_check_sound:
  !ops env fo host p s w.
    cert_check ops /\ regs_ok env s.regs ==>
    ?s' w'. nops_eval fo host p ops s w = (INL s', w') /\ regs_ok (cert_envs env ops) s'.regs
Proof
  Induct
  >- (rpt strip_tac \\ fs [nops_eval_def, cert_envs_def])
  \\ rpt strip_tac \\ fs [cert_check_def]
  \\ qspecl_then [‘fo’, ‘host’, ‘p’, ‘h’, ‘s’, ‘w’, ‘env’] mp_tac cert_nop_sound
  \\ impl_tac >- fs []
  \\ strip_tac
  \\ simp [nops_eval_def, cert_envs_def]
QED
