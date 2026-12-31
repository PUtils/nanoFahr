(* NTL to NTL optimisation, the observational-equivalence layer (docs/design/translator.md, "Optimisations, NTL to NTL").

   An NTL pass is a function from a block map to a block map. For it to be sound its result must run exactly as its input: the same final
   state and world, for every program, state, host and world. This theory gives the two reusable pieces every such pass rests on, and one
   worked pass proved once.

   - nrun_cong: if two block maps step alike from every state, they run alike for every fuel. So a pass need only argue one step.
   - A pure-register peephole. The straight-line register operations (NLi, NMov, NExt, NAlu, NSel) change nothing but the registers and
     never stop, so a contiguous run of them may be replaced by any other that leaves the same register file. prun is that register
     effect; peep_block is the per-block side condition; peep_run is the pass's theorem. Fuel, bounds checks, zero checks, traps, loads,
     stores, host calls and every exit are untouched, so nothing a program can observe changes. This is the "registers in machine
     registers" / peephole family, and the bridge by which a register superoptimiser (hol/opt/superoptScript.sml) may feed the
     translator: a cheaper sequence with the same register file is a legal rewrite here.

   The higher-payoff passes (one charge per block, loop fuel, redundant bounds checks) are not observational equivalences on their own:
   they change where a run stops when the fuel runs out or an access faults, and are realised with a fallback at the backend. Their
   soundness reduces to nrun_cong together with a fuel-coverage side condition; this theory is their base. *)
Theory ntlOpt
Ancestors
  arithmetic machine theorems ntl ntlMerge
Libs
  wordsLib

(* ---- Stepping alike is running alike ---- *)

Theorem nrun_cong:
  (!s w. nstep fo host p B1 s w = nstep fo host p B2 s w) ==>
  !n s w. nrun fo host p B1 n s w = nrun fo host p B2 n s w
Proof
  strip_tac >> Induct >> simp[nrun_def] >> rpt gen_tac >>
  `nstep fo host p B1 s w = nstep fo host p B2 s w` by simp[] >>
  simp[] >> Cases_on `nstep fo host p B2 s w` >> simp[]
QED

(* ---- The pure register operations ---- *)

(* The operations whose only effect is to write one register: no fuel charge, no memory, no control, no host, no trap. *)
Definition pure_nop_def:
  pure_nop (NLi _ _) = T /\
  pure_nop (NMov _ _) = T /\
  pure_nop (NExt _ _ _) = T /\
  pure_nop (NAlu _ _ _ _) = T /\
  pure_nop (NSel _ _ _ _) = T /\
  pure_nop _ = F
End

(* The register file after one pure operation, exactly as nop_eval writes it (see pure_eval below). *)
Definition peff_def:
  peff (NLi a imm) r = set_reg r a (sw2sw imm) /\
  peff (NMov a b) r = set_reg r a (r b) /\
  peff (NExt f a b) r = set_reg r a (ext_eval f (r b)) /\
  peff (NAlu f a b c) r = set_reg r a (alu_eval f (r b) (r c)) /\
  peff (NSel a b c d) r = set_reg r a (if r b <> 0w then r c else r d) /\
  peff _ r = r
End

(* The register file after a straight-line run of pure operations. *)
Definition prun_def:
  prun [] r = r /\
  prun (op :: ops) r = prun ops (peff op r)
End

(* One pure operation goes on, changing only the registers, for any fuel, host and world. *)
Theorem pure_eval:
  pure_nop op ==> nop_eval fo host p op s w = (INL (s with regs := peff op s.regs), w)
Proof
  Cases_on `op` >> simp[pure_nop_def] >> simp[nop_eval_def, peff_def, set_r_def]
QED

(* A straight-line run of pure operations writes exactly prun and never stops. *)
Theorem pure_ops_eval:
  !ops s w. EVERY pure_nop ops ==>
    nops_eval fo host p ops s w = (INL (s with regs := prun ops s.regs), w)
Proof
  Induct >> simp[nops_eval_def, prun_def]
  >- simp[state_component_equality] >>
  rpt strip_tac >> simp[pure_eval] >> simp[prun_def]
QED

(* Replacing one contiguous pure segment by another with the same register file leaves the whole operation list running alike. *)
Theorem seg_equiv:
  EVERY pure_nop P /\ EVERY pure_nop P' /\ prun P = prun P' ==>
  !A C s w. nops_eval fo host p (A ++ P ++ C) s w = nops_eval fo host p (A ++ P' ++ C) s w
Proof
  strip_tac >> rpt gen_tac >> simp[nops_eval_append] >>
  Cases_on `nops_eval fo host p A s w` >> Cases_on `q` >> simp[] >>
  simp[pure_ops_eval] >> `prun P r'.regs = prun P' r'.regs` by simp[] >> simp[]
QED

(* ---- The pass ---- *)

(* b' is b, or b with one contiguous pure segment of its operations replaced by one with the same register file. *)
Definition peep_block_def:
  peep_block b b' <=>
    b' = b \/
    ?A P P' C x.
      b = SOME (A ++ P ++ C, x) /\ b' = SOME (A ++ P' ++ C, x) /\
      EVERY pure_nop P /\ EVERY pure_nop P' /\ prun P = prun P'
End

Theorem peep_step:
  (!pc. peep_block (B pc) (B' pc)) ==>
  !s w. nstep fo host p B' s w = nstep fo host p B s w
Proof
  strip_tac >> rpt gen_tac >> simp[nstep_def] >>
  IF_CASES_TAC >> simp[] >>
  first_x_assum (qspec_then `s.pc` assume_tac) >> gvs[peep_block_def] >>
  `nops_eval fo host p (A ++ P' ++ C) s w = nops_eval fo host p (A ++ P ++ C) s w`
    by (irule seg_equiv >> simp[]) >>
  simp[]
QED

(* The pass's theorem: a block map rewritten segment by segment runs exactly as the original, state and world alike, for every
   program, fuel, state, host and world. No fuel, trap or access behaviour changes. *)
Theorem peep_run:
  (!pc. peep_block (B pc) (B' pc)) ==>
  !n s w. nrun fo host p B' n s w = nrun fo host p B n s w
Proof
  strip_tac >> irule nrun_cong >> metis_tac[peep_step]
QED

(* ---- A worked rewrite: a constant overwritten before it is read is a dead store ---- *)

(* Loading a with one immediate and then another is the same register file as loading the second alone: the first load is dead. The
   source of a load is a constant, so this holds for every register a with no side condition (a move's source is a register and would
   need a <> its source). *)
Theorem dead_li_prun:
  prun [NLi a imm1; NLi a imm2] = prun [NLi a imm2]
Proof
  simp[FUN_EQ_THM, prun_def, peff_def, set_reg_def, combinTheory.UPDATE_EQ]
QED

(* So a block whose operations begin with that dead load may drop it, by peep_block with A = []. *)
Theorem dead_li_peep:
  peep_block (SOME (NLi a imm1 :: NLi a imm2 :: rest, x)) (SOME (NLi a imm2 :: rest, x))
Proof
  simp[peep_block_def] >>
  qexistsl_tac [`[]:nop list`, `[NLi a imm1; NLi a imm2]`, `[NLi a imm2]`, `rest`] >>
  simp[pure_nop_def, dead_li_prun]
QED

(* ---- No cheat, no oracle, no axiom ---- *)

val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("nrun_cong", nrun_cong), ("pure_eval", pure_eval), ("pure_ops_eval", pure_ops_eval),
           ("seg_equiv", seg_equiv), ("peep_step", peep_step), ("peep_run", peep_run),
           ("dead_li_prun", dead_li_prun), ("dead_li_peep", dead_li_peep)];
