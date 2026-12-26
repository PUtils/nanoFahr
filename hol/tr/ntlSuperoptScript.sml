(* Wiring the bounded superoptimizer (hol/opt/superoptScript.sml) into the translator (docs/design/translator.md,
   "Optimisations, NTL to NTL"). This is the feed path: an untrusted external search finds a cheaper straight-line
   pure-register sequence for a contiguous run of an NTL block, and the kernel re-checks, once, that it leaves the
   same register file -- so by ntlOpt$peep_run the whole block map runs exactly as before, with no per-rewrite proof.

   Three pieces, then real worked rewrites:

   - nb / prun_brun: the bridge. The pure NTL operations (NLi/NMov/NExt/NAlu/NSel) and the superoptimizer's
     register instructions (Li/Mov/Ext/Alu/Sel) have, by construction, the SAME register effect (peff = beval,
     op for op). nb maps one to the other and prun_brun proves prun ops = brun (MAP nb ops) on every input. So the
     superoptimizer's search space and its semantics ARE the NTL pure fragment; a sequence it returns is an NTL
     rewrite.

   - superopt_peep: the applicator. Any two pure segments with the same register file (prun P = prun P') give a
     peep_block, hence a peep_run block-map equivalence. This is what a certified search feeds.

   - bequiv_all_prun: what "same register file" means in the superoptimizer's own vocabulary. peep_block needs the
     FULL register file preserved (prun P = prun P'); the superoptimizer's bequiv is over a chosen output set. The
     two coincide exactly when the output set is every register the segment writes -- the feedable rewrites are the
     full-register-file-preserving ones. A rewrite that clobbers a scratch register (e.g. the x+x=x<<1 strength
     reduction, superopt$ex1, which leaves reg 2 holding 1) is sound only under a liveness that this layer does not
     have, and is NOT fed here. We say so, and the worked rewrite below is full-register-file preserving.

   The shipped translate/merge pipeline (ntlScript, ntlMergeScript) is UNCHANGED: this theory adds a pass that is
   composed only when turned on, so the proved pipeline is stable with it off. See docs/design/translator.md and
   opt/TRUST.md (the search is untrusted guidance; the kernel re-checks every rewrite). *)
Theory ntlSuperopt
Ancestors
  arithmetic machine theorems ntl ntlOpt superopt
Libs
  wordsLib blastLib

(* ---- The bridge: the NTL pure fragment IS the superoptimizer's fragment ---- *)

(* Map a pure NTL operation to the superoptimizer's instruction with the same register effect. Non-pure operations
   are sent to Halt only to keep nb total; prun_brun never looks at them (it is guarded by EVERY pure_nop). *)
Definition nb_def:
  nb (NLi a imm) = Li a imm /\
  nb (NMov a b) = Mov a b /\
  nb (NExt f a b) = Ext f a b /\
  nb (NAlu f a b c) = Alu f a b c /\
  nb (NSel a b c d) = Sel a b c d /\
  nb _ = Halt 0
End

Theorem peff_beval:
  pure_nop op ==> peff op r = beval (nb op) r
Proof
  Cases_on `op` >> simp[pure_nop_def] >> simp[peff_def, beval_def, nb_def]
QED

(* On every input, a pure NTL run and the superoptimizer's run of its image are the same register file. So the
   superoptimizer reasons about exactly the NTL pure segment, and bequiv over all registers below is prun equality. *)
Theorem prun_brun:
  !ops r. EVERY pure_nop ops ==> prun ops r = brun (MAP nb ops) r
Proof
  Induct >> simp[prun_def, brun_def] >> rpt strip_tac >>
  `peff h r = beval (nb h) r` by metis_tac[peff_beval] >> simp[]
QED

(* ---- The applicator: same register file feeds peep_run ---- *)

(* A certified rewrite of one contiguous pure segment is a peep_block: this is the shape a search produces, named
   for the pass. (It is ntlOpt$peep_block with the equal-register-file side already in hand.) *)
Theorem superopt_peep:
  EVERY pure_nop P /\ EVERY pure_nop P' /\ prun P = prun P' ==>
  peep_block (SOME (A ++ P ++ C, x)) (SOME (A ++ P' ++ C, x))
Proof
  strip_tac >> once_rewrite_tac[peep_block_def] >> disj2_tac >>
  MAP_EVERY qexists_tac [`A`,`P`,`P'`,`C`,`x`] >> asm_rewrite_tac[]
QED

(* And the whole-block-map theorem the pass ships: rewrite each block's pure segment and the run is unchanged,
   state and world alike, for every program, fuel, state, host and world -- discharged once by peep_run. *)
Theorem superopt_run:
  (!pc. peep_block (B pc) (B' pc)) ==>
  !n s w. nrun fo host p B' n s w = nrun fo host p B n s w
Proof
  metis_tac[peep_run]
QED

(* ---- When a superoptimizer bequiv is a legal feed ---- *)

(* The output set that makes bequiv full-register-file equality: every register. A pure segment only ever writes
   registers < 16, so agreement on 0..15 plus the untouched tail is prun equality. We state the clean sufficient
   form: bequiv over a set that includes every register the two segments can write. For the register-complete set
   all_regs (0..15) and segments that write only those, bequiv is prun equality. *)
Definition all_regs_def:
  all_regs = GENLIST I 16
End

(* The well-formedness a translator-emitted pure op satisfies: every register field is a real register (< 16). *)
Definition nop_reg_ok_def:
  nop_reg_ok (NLi a _) = (a < 16) /\
  nop_reg_ok (NMov a b) = (a < 16 /\ b < 16) /\
  nop_reg_ok (NExt _ a b) = (a < 16 /\ b < 16) /\
  nop_reg_ok (NAlu _ a b c) = (a < 16 /\ b < 16 /\ c < 16) /\
  nop_reg_ok (NSel a b c d) = (a < 16 /\ b < 16 /\ c < 16 /\ d < 16) /\
  nop_reg_ok _ = T
End

(* A pure operation writes only register indexes < 16 (is_reg); so does a run. Hence two runs that agree on all of
   0..15 and leave every other index as the input agree everywhere. This is the bridge from the superoptimizer's
   observational bequiv (conjunct 2 of locally_optimal) to the prun equality peep_block demands, for the
   register-complete output set. *)
Theorem writes_lt_16:
  !ops r n. EVERY pure_nop ops /\ EVERY nop_reg_ok ops /\ 16 <= n ==> prun ops r n = r n
Proof
  Induct >> simp[prun_def] >> rpt strip_tac >>
  `prun ops (peff h r) n = peff h r n` by (first_x_assum irule >> simp[]) >>
  simp[] >> Cases_on `h` >>
  gvs[pure_nop_def, nop_reg_ok_def, peff_def, set_reg_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> gvs[]
QED

Theorem bequiv_all_prun:
  EVERY pure_nop P /\ EVERY pure_nop P' /\ EVERY nop_reg_ok P /\ EVERY nop_reg_ok P' /\
  bequiv all_regs (MAP nb P) (MAP nb P') ==>
  prun P = prun P'
Proof
  rpt strip_tac >> simp[FUN_EQ_THM] >> qx_gen_tac `r` >> qx_gen_tac `n` >>
  Cases_on `16 <= n` >- metis_tac[writes_lt_16] >>
  `n < 16` by simp[] >>
  gvs[prun_brun, bequiv_def, all_regs_def, listTheory.MAP_GENLIST,
      combinTheory.I_o_ID, listTheory.GENLIST_FUN_EQ] >>
  `n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/
   n = 8 \/ n = 9 \/ n = 10 \/ n = 11 \/ n = 12 \/ n = 13 \/ n = 14 \/ n = 15` by DECIDE_TAC >>
  gvs[]
QED

(* ---- Worked rewrite 1 (REAL): constant fold in matmul's entry straight-line region ----

   matmul's program begins with a straight-line pure-register region (measured: an 11-operation run of
   NLi/NAlu with no memory, control, charge-stop or trap inside it -- it is one contiguous pure run exactly
   when the per-instruction fuel charges are hoisted, which is what a block body does). The region sets up
   constants and an accumulator:

     r15:=1  r14:=8  r13:=100  r12:=800  r11:=25  r0:=0  r1:=0  r4:=0  r2:=0  r5:=r1+r2  r5:=r5+r11

   Because r1, r2 and r11 are pinned inside the region, r5 = 0 + 0 + 25 = 25 on every input: the two adds are
   a constant, and the external search returns the same ten-operation region with r5 loaded directly. No
   other register changes, so the whole register file is preserved and the rewrite feeds peep_run. 11 -> 10
   operations under the flat cost model (block_cost = length). *)

Definition mm_tgt_def:
  mm_tgt = [NLi 15 1w; NLi 14 8w; NLi 13 100w; NLi 12 800w; NLi 11 25w;
            NLi 0 0w; NLi 1 0w; NLi 4 0w; NLi 2 0w; NAlu Add 5 1 2; NAlu Add 5 5 11]
End

Definition mm_found_def:
  mm_found = [NLi 15 1w; NLi 14 8w; NLi 13 100w; NLi 12 800w; NLi 11 25w;
              NLi 0 0w; NLi 1 0w; NLi 4 0w; NLi 2 0w; NLi 5 25w]
End

Theorem mm_pure:
  EVERY pure_nop mm_tgt /\ EVERY pure_nop mm_found
Proof
  simp[mm_tgt_def, mm_found_def, pure_nop_def]
QED

(* Same register file on every input: the kernel re-checks the search's claim. *)
Theorem mm_prun:
  prun mm_tgt = prun mm_found
Proof
  rw[FUN_EQ_THM, mm_tgt_def, mm_found_def, prun_def, peff_def, set_reg_def, alu_eval_def,
     combinTheory.APPLY_UPDATE_THM] >> blastLib.BBLAST_TAC
QED

(* Strictly cheaper: ten operations against eleven, under any cost model that charges each operation its machine
   cost (flat 1 today, so this is instruction count). *)
Theorem mm_cheaper:
  LENGTH mm_found < LENGTH mm_tgt
Proof
  simp[mm_tgt_def, mm_found_def]
QED

(* The rewrite as a peep_block: drop it into any block whose operations contain this region (A before, C after). *)
Theorem mm_peep:
  peep_block (SOME (A ++ mm_tgt ++ C, x)) (SOME (A ++ mm_found ++ C, x))
Proof
  irule superopt_peep >> simp[mm_pure, mm_prun]
QED

(* ---- Worked rewrite 2 (REAL): fold-and-dead-store in sieve and hash's entry region ----

   sieve and hash both begin with the same three-operation pure run that builds a mask:

     r12 := 1   r6 := 65535   r6 := r6 + r12

   The add's result is pinned (65535 + 1 = 65536) and fits a 32-bit immediate, so the external search folds it to a
   direct load, which makes the first load of r6 a dead store (overwritten before it is read again). Both drop out:
   the register file is preserved and the region shrinks from three operations to two. Exercises the other two
   rewrite families the search uses -- constant folding of a pinned op and dead-store elimination. *)

Definition sv_tgt_def:
  sv_tgt = [NLi 12 1w; NLi 6 65535w; NAlu Add 6 6 12]
End

Definition sv_found_def:
  sv_found = [NLi 12 1w; NLi 6 65536w]
End

Theorem sv_pure:
  EVERY pure_nop sv_tgt /\ EVERY pure_nop sv_found
Proof
  simp[sv_tgt_def, sv_found_def, pure_nop_def]
QED

Theorem sv_prun:
  prun sv_tgt = prun sv_found
Proof
  rw[FUN_EQ_THM, sv_tgt_def, sv_found_def, prun_def, peff_def, set_reg_def, alu_eval_def,
     combinTheory.APPLY_UPDATE_THM] >> blastLib.BBLAST_TAC
QED

Theorem sv_cheaper:
  LENGTH sv_found < LENGTH sv_tgt
Proof
  simp[sv_tgt_def, sv_found_def]
QED

Theorem sv_peep:
  peep_block (SOME (A ++ sv_tgt ++ C, x)) (SOME (A ++ sv_found ++ C, x))
Proof
  irule superopt_peep >> simp[sv_pure, sv_prun]
QED

(* ---- No cheat, no oracle, no axiom ---- *)

val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("peff_beval", peff_beval), ("prun_brun", prun_brun),
           ("superopt_peep", superopt_peep), ("superopt_run", superopt_run),
           ("writes_lt_16", writes_lt_16), ("bequiv_all_prun", bequiv_all_prun),
           ("mm_pure", mm_pure), ("mm_prun", mm_prun), ("mm_cheaper", mm_cheaper), ("mm_peep", mm_peep),
           ("sv_pure", sv_pure), ("sv_prun", sv_prun), ("sv_cheaper", sv_cheaper), ("sv_peep", sv_peep)];
