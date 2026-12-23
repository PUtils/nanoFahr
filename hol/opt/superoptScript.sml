(* A bounded superoptimizer for the nanoFahr instruction set, over the machine in machineScript.sml.

   Given a target behaviour and a length bound K, we search short straight-line sequences over a finite instruction alphabet and return a
   cheapest one that computes the same thing. The result is a theorem: the returned sequence is equivalent to the target on all inputs, and
   no sequence over the alphabet of length <= K that is also equivalent is cheaper under the cost model. That is the claim
   "locally optimal up to length K under cost model M".

   The cost model is a parameter `cost : instr -> num`, never "fewest instructions": today machine$cost is a flat 1, so cheapest coincides
   with shortest, but the search and its theorem stay correct when real per-opcode costs arrive.

   See opt/TRUST.md and opt/README.md for the precise claim and its trust basis. The search that *finds* a sequence and the inputs that
   distinguish its rivals is untrusted guidance; everything below is checked by the HOL kernel, with no cheat, oracle or axiom (the end of
   the file fails the build if any theorem here rests on one). *)
Theory superopt
Ancestors
  machine theorems words integer_word list rich_list arithmetic combin
Libs
  wordsLib blastLib

(* ---- The pure register fragment ---- *)

(* The instructions whose effect is exactly "write one register, advance the pc by one": no memory, no control transfer, no host, no
   float functions, and no trap. These are the ones a bounded straight-line search can be exhaustive over. *)
Definition fragment_def:
  fragment (Li _ _) = T /\
  fragment (Mov _ _) = T /\
  fragment (Ext _ _ _) = T /\
  fragment (Alu _ _ _ _) = T /\
  fragment (Sel _ _ _ _) = T /\
  fragment _ = F
End

(* The register file after one fragment instruction, written with the machine's own alu_eval / ext_eval / set_reg, so it is exactly what
   exec does to the registers (see the bridge below). Non-fragment instructions keep the registers; no claim here is ever about them. *)
Definition beval_def[compute]:
  beval (Li a imm) r = set_reg r a (sw2sw imm) /\
  beval (Mov a b) r = set_reg r a (r b) /\
  beval (Ext f a b) r = set_reg r a (ext_eval f (r b)) /\
  beval (Alu f a b c) r = set_reg r a (alu_eval f (r b) (r c)) /\
  beval (Sel a b c d) r = set_reg r a (if r b <> 0w then r c else r d) /\
  beval _ r = r
End

(* Run a straight-line block on a register file. *)
Definition brun_def[compute]:
  brun [] r = r /\
  brun (i::is) r = brun is (beval i r)
End

(* ---- Faithfulness: beval is what the real machine does ---- *)

(* One fragment instruction, run by exec, updates the registers by beval, advances the pc by one, and changes neither memory nor world,
   for every float choice fo and every host. This is the bridge that makes brun a statement about the actual machine, not a private model. *)
Theorem exec_fragment:
  fragment i ==>
    FST (exec fo host p s w i) = goto p (beval i s.regs) s.mem s (s.pc + 1) /\
    SND (exec fo host p s w i) = w
Proof
  Cases_on `i` >> gvs[fragment_def] >> simp[exec_def, beval_def]
QED

(* One real machine step over a fragment instruction updates the registers by beval and leaves memory and world alone. *)
Theorem step_fragment:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\
  fetch p s.pc = SOME i /\ fragment i ==>
    (FST (step fo host p s w)).regs = beval i s.regs /\
    (FST (step fo host p s w)).mem = s.mem /\
    SND (step fo host p s w) = w
Proof
  strip_tac >>
  sg `step fo host p s w = exec fo host p (s with fuel := s.fuel - step_cost p s.pc) w i`
    THENL [ rw[step_def], ALL_TAC ] >>
  asm_rewrite_tac[] >>
  mp_tac (Q.INST [`s` |-> `s with fuel := s.fuel - step_cost p s.pc`] exec_fragment) >>
  simp[]
QED

(* ---- Equivalence, cost, enumeration, optimality ---- *)

(* Observational equivalence on a chosen set of output registers, universal over all inputs: every register may hold any word. *)
Definition bequiv_def:
  bequiv outs a b <=> !r. MAP (brun a r) outs = MAP (brun b r) outs
End

Theorem bequiv_refl:
  bequiv outs a a
Proof
  rw[bequiv_def]
QED

Theorem bequiv_sym:
  bequiv outs a b ==> bequiv outs b a
Proof
  rw[bequiv_def]
QED

Theorem bequiv_trans:
  bequiv outs a b /\ bequiv outs b c ==> bequiv outs a c
Proof
  rw[bequiv_def] >> metis_tac[]
QED

(* The cost of a block is the sum of its instruction costs, for any cost model. *)
Definition block_cost_def[compute]:
  block_cost cost b = SUM (MAP cost b)
End

(* All sequences over the alphabet A of length at most n, as a finite list computable by EVAL. *)
Definition enum_def[compute]:
  enum A 0 = [[]:instr list] /\
  enum A (SUC n) = [] :: FLAT (MAP (\i. MAP (CONS i) (enum A n)) A)
End

(* Everything enumerated has length at most n and draws only on A — the search space is exactly bounded sequences over the alphabet. *)
Theorem enum_length:
  !n s. MEM s (enum A n) ==> LENGTH s <= n
Proof
  Induct >> rw[enum_def] >> gvs[MEM_FLAT, MEM_MAP] >> res_tac >> simp[]
QED

Theorem enum_alphabet:
  !n s. MEM s (enum A n) ==> EVERY (\i. MEM i A) s
Proof
  Induct >> rw[enum_def] >> gvs[MEM_FLAT, MEM_MAP] >> res_tac >> simp[]
QED

(* The optimality predicate. `found` is drawn from the alphabet, implements `tgt` on all inputs, and no sequence over A of length <= K that
   also implements `tgt` is cheaper under `cost`: locally optimal up to length K under cost model `cost`, over alphabet A. *)
Definition locally_optimal_def:
  locally_optimal A K outs cost tgt found <=>
    MEM found (enum A K) /\
    bequiv outs found tgt /\
    !c. MEM c (enum A K) /\ bequiv outs c tgt ==> block_cost cost found <= block_cost cost c
End

(* ---- The tool: a reusable certificate tactic ----

   `locally_optimal_tac equiv_thm wits` proves a concrete `locally_optimal A K outs cost tgt found` goal:
     - `MEM found (enum A K)`   by EVAL;
     - `bequiv outs found tgt`  by the supplied equivalence theorem (one universal word identity, discharged by blast at the use site);
     - the optimality quantifier: EVAL expands `enum A K` to its finite list, and for each candidate c either `block_cost` settles it (c is
       no cheaper than found) or, when c is cheaper, one of the witness register-files in `wits` makes brun c and brun tgt disagree, so c
       cannot be equivalent. The witnesses are search output (untrusted); EVAL re-checks each, so the theorem is kernel-sound regardless. *)
fun locally_optimal_tac equiv_thm wits =
  simp[locally_optimal_def] >> rpt conj_tac >| [
    EVAL_TAC,
    simp[equiv_thm],
    (rpt strip_tac
     >> qpat_x_assum `MEM c _` mp_tac >> CONV_TAC (LAND_CONV EVAL) >> strip_tac >> gvs[]
     >> TRY (EVAL_TAC >> NO_TAC)
     >> FIRST (map (fn w =>
          qpat_x_assum `bequiv _ _ _` mp_tac >> rewrite_tac[bequiv_def]
          >> disch_then (fn th => mp_tac (Q.SPEC w th)) >> EVAL_TAC) wits)) ];

(* ---- Worked example 1: a one-instruction block beats a two-instruction one ----

   Target (naive): r0 := r1 << 1, written as "load 1, shift".  Found (by search): r0 := r1 + r1.
   Under the flat cost model the found block costs 1 and the target 2, and `r1 + r1 = r1 << 1` holds for every r1. *)

Definition ex1_tgt_def[compute]:
  ex1_tgt = [Li 2 1w; Alu Shl 0 1 2]
End

Definition ex1_found_def[compute]:
  ex1_found = [Alu Add 0 1 1]
End

(* Plausible one-instruction rivals, plus the pieces of the naive target. *)
Definition ex1_alpha_def[compute]:
  ex1_alpha = [Alu Add 0 1 1; Alu Mul 0 1 1; Mov 0 1; Li 0 1w; Li 2 1w; Alu Shl 0 1 2]
End

Theorem ex1_equiv:
  bequiv [0] ex1_found ex1_tgt
Proof
  rw[bequiv_def, ex1_found_def, ex1_tgt_def, brun_def, beval_def, set_reg_def,
     alu_eval_def, combinTheory.APPLY_UPDATE_THM] >>
  `w2n (sw2sw (1w:word32) : word64) MOD 64 = 1` by EVAL_TAC >>
  pop_assum (fn th => rewrite_tac [th]) >> blastLib.BBLAST_TAC
QED

Theorem ex1_optimal:
  locally_optimal ex1_alpha 2 [0] cost ex1_tgt ex1_found
Proof
  locally_optimal_tac ex1_equiv [`(1 =+ 1w) (K (0w:word64))`]
QED

(* ---- Worked example 2: a two-instruction block, several cheaper rivals exhaustively rejected ----

   Target (naive): r0 := r1 << 2 (= r1 * 4).  Found (by search): r0 := r1 + r1, then double again.  Both cost 2; no single alphabet
   instruction computes r1 * 4 on all inputs, so no length-<=1 sequence is equivalent, and the certificate rejects every one of them. *)

Definition ex2_tgt_def[compute]:
  ex2_tgt = [Li 3 2w; Alu Shl 0 1 3]
End

Definition ex2_found_def[compute]:
  ex2_found = [Alu Add 0 1 1; Alu Add 0 0 0]
End

Definition ex2_alpha_def[compute]:
  ex2_alpha = [Alu Add 0 1 1; Alu Add 0 0 0; Alu Mul 0 1 1; Mov 0 1; Li 3 2w; Alu Shl 0 1 3]
End

Theorem ex2_equiv:
  bequiv [0] ex2_found ex2_tgt
Proof
  rw[bequiv_def, ex2_found_def, ex2_tgt_def, brun_def, beval_def, set_reg_def,
     alu_eval_def, combinTheory.APPLY_UPDATE_THM] >>
  `w2n (sw2sw (2w:word32) : word64) MOD 64 = 2` by EVAL_TAC >>
  pop_assum (fn th => rewrite_tac [th]) >> blastLib.BBLAST_TAC
QED

Theorem ex2_optimal:
  locally_optimal ex2_alpha 2 [0] cost ex2_tgt ex2_found
Proof
  locally_optimal_tac ex2_equiv [`(1 =+ 1w) (K (0w:word64))`]
QED

(* ---- No cheat, no oracle, no axiom ---- *)

val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("exec_fragment", exec_fragment), ("step_fragment", step_fragment),
           ("bequiv_refl", bequiv_refl), ("bequiv_sym", bequiv_sym), ("bequiv_trans", bequiv_trans),
           ("enum_length", enum_length), ("enum_alphabet", enum_alphabet),
           ("ex1_equiv", ex1_equiv), ("ex1_optimal", ex1_optimal),
           ("ex2_equiv", ex2_equiv), ("ex2_optimal", ex2_optimal)];
