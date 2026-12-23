(* Stage 2 of docs/design/homomorphic.md: the range certificate and its checker on NTL, and the lowering of an ALU op to a
   circuit gate.

   Two things are proved here, matching the stage-2 row of the plan.

   lower_alu_correct: an NTL integer ALU op lowers to one circuit gate whose plaintext meaning is exactly the op's value
   (alu_eval). Addition lowers to the computed-bound GAdd gate; subtraction and the bitwise ops lower to the general
   declared-bound GBin gate, whose output range the certificate supplies (their result's range is not a plain function of the
   operands' ranges). The theorem holds for every ALU op; the stage-2 deliverable names add, sub, and, or, xor.

   cert_check_sound: a range certificate assigns each register an exclusive bound. The checker cert_check accepts a straight-line
   block of the integer and public-memory operations when the bounds propagate soundly. Soundness is that an accepted block,
   run on the machine's own NTL semantics (nops_eval), keeps every register within its declared bound: the certificate's ranges
   over-approximate the real register values, for every input. This is the NTL-level companion of fheCircuit's eval_in_bounds,
   and the fact a later lowering proof (stage 4) uses to know the circuit it emits is well formed.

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

(* The per-operation check. Only the integer ALU ops this stage covers, a load/store at a public address, a load-immediate and
   a move are accepted; every other NTL operation is refused (its range effect is a later stage). A load's destination, and a
   subtraction's (which can wrap to any value), take the full word; add/and/or/xor narrow by the sum of operand bounds. *)
Definition cert_nop_ok_def:
  cert_nop_ok cert op =
    case op of
    | NLi a imm => w2n (sw2sw imm : word64) < cert a
    | NMov a b => cert b <= cert a
    | NAlu f a b c =>
        (case f of
         | Add => cert b + cert c <= cert a
         | Sub => dimword (:64) <= cert a
         | And => cert b + cert c <= cert a
         | Or  => cert b + cert c <= cert a
         | Xor => cert b + cert c <= cert a
         | _   => F)
    | NLoad wd a b imm => dimword (:64) <= cert a
    | NStore wd a b imm => T
    | _ => F
End

(* One accepted operation preserves the certificate and never stops the machine. *)
Theorem cert_nop_sound:
  !cert fo host p op s w.
    cert_nop_ok cert op /\ regs_ok cert s.regs ==>
    ?s' w'. nop_eval fo host p op s w = (INL s', w') /\ regs_ok cert s'.regs
Proof
  rpt strip_tac
  \\ Cases_on ‘op’ \\ fs [cert_nop_ok_def]
  >~ [‘NLi a imm’]
  >- (simp [nop_eval_def, LET_THM] \\ irule regs_ok_set_r \\ fs [])
  >~ [‘NMov a b’]
  >- (simp [nop_eval_def, LET_THM]
      \\ ‘w2n (s.regs b) < cert a’ by
           (‘w2n (s.regs b) < cert b’ by fs [regs_ok_def] \\ decide_tac)
      \\ irule regs_ok_set_r \\ fs [])
  >~ [‘NLoad wd a b imm’]
  >- (simp [nop_eval_def, LET_THM]
      \\ ‘w2n (load_le s.mem (ea s b imm) (width_bytes wd)) < cert a’ by
           (‘dimword (:64) <= cert a’ by fs [cert_nop_ok_def]
            \\ ‘w2n (load_le s.mem (ea s b imm) (width_bytes wd)) < dimword (:64)’ by simp [w2n_lt]
            \\ decide_tac)
      \\ irule regs_ok_set_r \\ fs [])
  >~ [‘NStore wd a b imm’]
  >- (simp [nop_eval_def, LET_THM] \\ fs [regs_ok_def])
  \\ rename1 ‘NAlu f d b c’
  \\ Cases_on ‘f’ \\ fs [cert_nop_ok_def]
  >| [
    (* Add *)
    (simp [nop_eval_def, LET_THM, alu_eval_def]
     \\ ‘w2n (s.regs b + s.regs c) < cert d’ by
          (‘w2n (s.regs b + s.regs c) <= w2n (s.regs b) + w2n (s.regs c)’ by metis_tac [w2n_add_le]
           \\ ‘w2n (s.regs b) < cert b’ by fs [regs_ok_def]
           \\ ‘w2n (s.regs c) < cert c’ by fs [regs_ok_def] \\ decide_tac)
     \\ irule regs_ok_set_r \\ fs []),
    (* Sub *)
    (simp [nop_eval_def, LET_THM, alu_eval_def]
     \\ ‘w2n (s.regs b - s.regs c) < cert d’ by
          (‘dimword (:64) <= cert d’ by fs [cert_nop_ok_def]
           \\ ‘w2n (s.regs b - s.regs c) < dimword (:64)’ by simp [w2n_lt] \\ decide_tac)
     \\ irule regs_ok_set_r \\ fs []),
    (* And *)
    (simp [nop_eval_def, LET_THM, alu_eval_def]
     \\ ‘w2n (s.regs b && s.regs c) < cert d’ by
          (‘w2n (s.regs b && s.regs c) <= w2n (s.regs b)’ by metis_tac [w2n_and_le1]
           \\ ‘w2n (s.regs b) < cert b’ by fs [regs_ok_def] \\ decide_tac)
     \\ irule regs_ok_set_r \\ fs []),
    (* Or *)
    (simp [nop_eval_def, LET_THM, alu_eval_def]
     \\ ‘w2n (s.regs b || s.regs c) < cert d’ by
          (‘w2n (s.regs b || s.regs c) <= w2n (s.regs b) + w2n (s.regs c)’ by metis_tac [w2n_or_le]
           \\ ‘w2n (s.regs b) < cert b’ by fs [regs_ok_def]
           \\ ‘w2n (s.regs c) < cert c’ by fs [regs_ok_def] \\ decide_tac)
     \\ irule regs_ok_set_r \\ fs []),
    (* Xor *)
    (simp [nop_eval_def, LET_THM, alu_eval_def]
     \\ ‘w2n (s.regs b ?? s.regs c) < cert d’ by
          (‘w2n (s.regs b ?? s.regs c) <= w2n (s.regs b) + w2n (s.regs c)’ by metis_tac [w2n_xor_le]
           \\ ‘w2n (s.regs b) < cert b’ by fs [regs_ok_def]
           \\ ‘w2n (s.regs c) < cert c’ by fs [regs_ok_def] \\ decide_tac)
     \\ irule regs_ok_set_r \\ fs [])
  ]
QED

(* The checker over a straight-line block. *)
Definition cert_check_def:
  cert_check cert [] = T /\
  cert_check cert (op::ops) = (cert_nop_ok cert op /\ cert_check cert ops)
End

(* Soundness: an accepted block, run under the machine's own NTL semantics, keeps every register within the certificate and
   never stops. The certificate's ranges therefore over-approximate the real register values, for every input. *)
Theorem cert_check_sound:
  !ops cert fo host p s w.
    cert_check cert ops /\ regs_ok cert s.regs ==>
    ?s' w'. nops_eval fo host p ops s w = (INL s', w') /\ regs_ok cert s'.regs
Proof
  Induct
  >- (rpt strip_tac \\ fs [nops_eval_def])
  \\ rpt strip_tac \\ fs [cert_check_def]
  \\ qspecl_then [‘cert’, ‘fo’, ‘host’, ‘p’, ‘h’, ‘s’, ‘w’] mp_tac cert_nop_sound
  \\ impl_tac >- fs []
  \\ strip_tac
  \\ qpat_assum ‘nop_eval _ _ _ _ _ _ = _’ (fn th => simp [nops_eval_def, th])
  \\ metis_tac []
QED
