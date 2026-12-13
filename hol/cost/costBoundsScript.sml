(* Proven cost bounds for programs (roadmap §2 Costs, "cost-bounded").

   A static, fuel-independent upper bound on the total fuel a run spends:
   spent fo host n p s w <= B, for every number of steps n, host, world w and
   all register/memory inputs. The trivial bound spent <= s.fuel (fuel only
   decreases) is not interesting; what is proved here is a bound derived from
   the program's structure, which therefore holds however much fuel is given.

   Such a bound exists only for programs that terminate by their structure, and
   the engine below is exactly the amortised/potential method: supply a
   potential Phi together with an inductive invariant Inv, show that each real
   step's cost is paid for by a drop in Phi, and conclude spent <= Phi of the
   entry state. This is the natural generalisation of `termination` (which is
   the case Phi = fuel, drop >= 1).

   Everything stays symbolic in `step_cost`/`cost`: no instruction is assumed to
   cost 1 and `opcode_cost` is not touched, so every bound specialises
   automatically when real per-opcode costs arrive. *)
Theory costBounds
Ancestors
  machine theorems arithmetic
Libs
  wordsLib blastLib

(* Eliminate a paired let `let (x,y) = z in f x y` into FST/SND form. *)
Theorem let_pair_elim[local]:
  (let (x,y) = z in f x y) = f (FST z) (SND z)
Proof
  Cases_on `z` >> simp[]
QED

(* ---- The engine: a potential bound with an inductive invariant ---- *)

(* If an invariant Inv is preserved by every running step and, within Inv, each
   step's cost is covered by the fall in the potential Phi, then the whole run
   starting in any Inv state spends at most Phi of that state. *)
Theorem cost_bounded_by_potential_inv:
  !fo host p Inv Phi.
    (!s w. Inv s /\ s.stat = Running /\ step_cost p s.pc <= s.fuel ==>
           Inv (FST (step fo host p s w)) /\
           step_cost p s.pc + Phi (FST (step fo host p s w)) <= Phi s) ==>
    !n s w. Inv s ==> spent fo host n p s w <= Phi s
Proof
  rpt gen_tac >> strip_tac >>
  Induct
  >- (rpt gen_tac >> simp[spent_def]) >>
  rpt gen_tac >> strip_tac >>
  once_rewrite_tac[spent_def] >>
  IF_CASES_TAC >- simp[] >>
  IF_CASES_TAC >- simp[] >>
  simp[let_pair_elim] >>
  `Inv (FST (step fo host p s w))` by
    (qpat_assum `!a b. _ /\ _ ==> _` (qspecl_then [`s`,`w`] mp_tac) >> fs[]) >>
  `step_cost p s.pc + Phi (FST (step fo host p s w)) <= Phi s` by
    (qpat_assum `!a b. _ /\ _ ==> _` (qspecl_then [`s`,`w`] mp_tac) >> fs[]) >>
  `spent fo host n p (FST (step fo host p s w)) (SND (step fo host p s w))
      <= Phi (FST (step fo host p s w))` by (first_x_assum irule >> fs[]) >>
  qpat_x_assum `spent fo host n p _ _ <= Phi _` mp_tac >>
  qpat_x_assum `step_cost p s.pc + Phi _ <= Phi s` mp_tac >>
  decide_tac
QED

(* The plain potential bound: no invariant, i.e. Phi is a global potential whose
   fall pays for each step's cost. A convenience for straight-line reasoning
   (its special case is the block-cost bound shared with the superoptimiser). *)
Theorem cost_bounded_by_potential:
  !fo host p Phi.
    (!s w. s.stat = Running /\ step_cost p s.pc <= s.fuel ==>
           step_cost p s.pc + Phi (FST (step fo host p s w)) <= Phi s) ==>
    !n s w. spent fo host n p s w <= Phi s
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  qspecl_then [`fo`,`host`,`p`,`\s. T`,`Phi`] mp_tac cost_bounded_by_potential_inv >>
  impl_tac >- (rw[] >> first_x_assum irule >> fs[]) >>
  disch_then (qspecl_then [`n`,`s`,`w`] mp_tac) >> simp[]
QED

(* ---- Worked example: a straight-line block ----

   Any program whose first four slots hold this block runs for a cost bounded by
   the sum of the four instruction costs, for every input, host and world. The
   bound is stated in `step_cost`, so under the flat cost it is 4 and under real
   costs it is the sum of the real costs of these four opcodes. *)
Theorem straightline_example:
  p.code_len = 4 /\
  fetch p 0 = SOME (Li 1 5w) /\
  fetch p 1 = SOME (Alu Add 2 1 1) /\
  fetch p 2 = SOME (Alu Mul 3 2 2) /\
  fetch p 3 = SOME (Halt 3) /\
  s.pc = 0 /\ s.stat = Running ==>
  !n w. spent fo host n p s w <=
        step_cost p 0 + step_cost p 1 + step_cost p 2 + step_cost p 3
Proof
  strip_tac >> rpt gen_tac >>
  qspecl_then
    [`fo`,`host`,`p`,
     `\t:state. t.stat = Running ==> t.pc < 4`,
     `\t:state. if t.stat <> Running then 0n
                else if t.pc = 0 then
                  step_cost p 0 + step_cost p 1 + step_cost p 2 + step_cost p 3
                else if t.pc = 1 then step_cost p 1 + step_cost p 2 + step_cost p 3
                else if t.pc = 2 then step_cost p 2 + step_cost p 3
                else step_cost p 3`]
    mp_tac cost_bounded_by_potential_inv >>
  impl_tac
  >- (qx_genl_tac [`t`,`wv`] >> strip_tac >> fs[] >>
      `t.pc = 0 \/ t.pc = 1 \/ t.pc = 2 \/ t.pc = 3` by decide_tac >>
      gvs[step_def, exec_def, goto_def, set_reg_def]) >>
  disch_then (qspecl_then [`n`,`s`,`w`] mp_tac) >>
  impl_tac >- fs[] >>
  fs[]
QED

(* ---- Worked example: a bounded countdown loop ----

   A loop that counts register 1 down to zero, one unit per turn, and halts.
   The slots hold:
     0: Li 2 1      load the decrement into register 2
     1: Bnz 1 3     if register 1 is non-zero jump to 3, else fall through
     2: Halt 0      stop
     3: Alu Sub 1 1 2   register 1 := register 1 - 1
     4: Jmp 1       back to the test
   The run spends the entry cost plus the loop body's cost once per unit of the
   initial register-1 value, plus the final test-and-halt. The bound is a
   formula over the entry register `s.regs 1` -- statically computable once that
   value is known, and independent of how much fuel is supplied. The potential
   carries the exact remaining cost at each program point; the invariant pins
   register 2 to the decrement 1 on every slot the loop can re-enter. *)

(* sw2sw of the literal 1 is the 64-bit 1. *)
Theorem sw2sw_1[local]:
  sw2sw (1w:word32) = (1w:word64)
Proof
  blastLib.BBLAST_TAC
QED

(* A non-zero word's numeric value drops by exactly one when 1 is subtracted. *)
Theorem w2n_sub1[local]:
  (x:word64) <> 0w ==> w2n (x - 1w) = w2n x - 1
Proof
  strip_tac >> imp_res_tac wordsTheory.SUC_WORD_PRED >> decide_tac
QED

(* Peel one copy of B off a strictly positive multiple r * B. *)
Theorem mul_pred[local]:
  0 < (r:num) ==> r * B = B + (r - 1) * B
Proof
  Cases_on `r` >> fs[arithmeticTheory.MULT]
QED

Theorem countdown_example:
  p.code_len = 5 /\
  fetch p 0 = SOME (Li 2 1w) /\ fetch p 1 = SOME (Bnz 1 3) /\
  fetch p 2 = SOME (Halt 0) /\ fetch p 3 = SOME (Alu Sub 1 1 2) /\
  fetch p 4 = SOME (Jmp 1) /\ s.pc = 0 /\ s.stat = Running ==>
  !n w. spent fo host n p s w <=
        step_cost p 0 +
        w2n (s.regs 1) * (step_cost p 1 + step_cost p 3 + step_cost p 4) +
        (step_cost p 1 + step_cost p 2)
Proof
  strip_tac >> rpt gen_tac >>
  qspecl_then
    [`fo`,`host`,`p`,
     `\t:state. t.stat = Running ==>
        (t.pc < 5 /\ (t.pc = 3 ==> t.regs 1 <> 0w) /\
         ((t.pc = 1 \/ t.pc = 2 \/ t.pc = 3 \/ t.pc = 4) ==> t.regs 2 = 1w))`,
     `\t:state.
        if t.stat <> Running then 0n
        else if t.pc = 0 then step_cost p 0 + w2n (t.regs 1) * (step_cost p 1 + step_cost p 3 + step_cost p 4) + (step_cost p 1 + step_cost p 2)
        else if t.pc = 1 then w2n (t.regs 1) * (step_cost p 1 + step_cost p 3 + step_cost p 4) + (step_cost p 1 + step_cost p 2)
        else if t.pc = 2 then step_cost p 2
        else if t.pc = 3 then step_cost p 3 + step_cost p 4 + (w2n (t.regs 1) - 1) * (step_cost p 1 + step_cost p 3 + step_cost p 4) + (step_cost p 1 + step_cost p 2)
        else if t.pc = 4 then step_cost p 4 + w2n (t.regs 1) * (step_cost p 1 + step_cost p 3 + step_cost p 4) + (step_cost p 1 + step_cost p 2)
        else 0`]
    mp_tac cost_bounded_by_potential_inv >>
  impl_tac
  >- (qx_genl_tac [`t`,`wv`] >> strip_tac >> fs[] >>
      `t.pc < 5` by fs[] >>
      `t.pc = 0 \/ t.pc = 1 \/ t.pc = 2 \/ t.pc = 3 \/ t.pc = 4`
        by (qpat_x_assum `t.pc < 5` mp_tac >> decide_tac) >>
      qabbrev_tac `NS = FST (step fo host p t wv)` >>
      pop_assum strip_assume_tac
      >| [ (* pc=0 : Li 2 1 -> pc 1, register 1 unchanged, register 2 := 1 *)
           `NS.stat = Running /\ NS.pc = 1 /\ NS.regs 1 = t.regs 1 /\ NS.regs 2 = 1w` by
             gvs[Abbr`NS`, step_def, exec_def, goto_def, set_reg_def, combinTheory.APPLY_UPDATE_THM, sw2sw_1] >>
           gvs[],
           (* pc=1 : Bnz 1 3 -- taken (register 1 non-zero) peels a body, else exits *)
           `t.regs 2 = 1w` by fs[] >>
           Cases_on `t.regs 1 = 0w`
           >- (`NS.stat = Running /\ NS.pc = 2 /\ NS.regs 1 = t.regs 1 /\ NS.regs 2 = t.regs 2` by
                 gvs[Abbr`NS`, step_def, exec_def, goto_def, set_reg_def] >>
               gvs[])
           >> (`NS.stat = Running /\ NS.pc = 3 /\ NS.regs 1 = t.regs 1 /\ NS.regs 2 = t.regs 2` by
                 gvs[Abbr`NS`, step_def, exec_def, goto_def, set_reg_def] >>
               (* peel one loop body off the entry count: w2n r1 > 0 here *)
               `w2n (t.regs 1) * (step_cost p 1 + step_cost p 3 + step_cost p 4) =
                  (step_cost p 1 + step_cost p 3 + step_cost p 4) +
                  (w2n (t.regs 1) - 1) * (step_cost p 1 + step_cost p 3 + step_cost p 4)`
                 by (irule mul_pred >> Cases_on `t.regs 1` >> fs[]) >>
               gvs[]),
           (* pc=2 : Halt *)
           `NS.stat = Halted (t.regs 0)` by
             gvs[Abbr`NS`, step_def, exec_def, goto_def, set_reg_def] >>
           gvs[],
           (* pc=3 : Sub 1 1 2 -> pc 4, register 1 := register 1 - 1 *)
           `t.regs 1 <> 0w` by fs[] >> `t.regs 2 = 1w` by fs[] >>
           `NS.stat = Running /\ NS.pc = 4 /\ NS.regs 1 = t.regs 1 - 1w /\ NS.regs 2 = 1w` by
             gvs[Abbr`NS`, step_def, exec_def, goto_def, set_reg_def, combinTheory.APPLY_UPDATE_THM, alu_eval_def] >>
           `w2n (t.regs 1 - 1w) = w2n (t.regs 1) - 1` by (irule w2n_sub1 >> fs[]) >>
           gvs[],
           (* pc=4 : Jmp 1 -> pc 1, registers unchanged *)
           `NS.stat = Running /\ NS.pc = 1 /\ NS.regs = t.regs` by
             gvs[Abbr`NS`, step_def, exec_def, goto_def, set_reg_def] >>
           `t.regs 2 = 1w` by fs[] >>
           gvs[] ]) >>
  disch_then (qspecl_then [`n`,`s`,`w`] mp_tac) >> impl_tac >- fs[] >> fs[]
QED

(* No cheat and no oracle: DISK_THM only marks a theorem read back from a stored
   theory, which is how every ancestor arrives. *)
val _ = List.app (fn (nm, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then ()
             else raise Fail (nm ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("cost_bounded_by_potential_inv", cost_bounded_by_potential_inv),
           ("cost_bounded_by_potential", cost_bounded_by_potential),
           ("straightline_example", straightline_example),
           ("countdown_example", countdown_example)];
