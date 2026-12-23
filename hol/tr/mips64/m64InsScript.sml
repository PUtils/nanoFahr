(* Backend MIPS64 (docs/design/translator-mips64.md): the code of an instruction that runs straight through, and what it does to the
   VM's state.

   body ins is the code of li, mov, ext, the alu operations the backend does natively, sel and a load: it computes the value the
   instruction writes, body_val, into the instruction's register, dst. body_correct: from a state in m64_regs and m64_mem, the code
   runs as xs and ends with the register set and everything else the VM sees as it was. A load's bounds are checked before its body
   runs (m64Block); stores are store_correct (m64Data). *)
Theory m64Ins
Ancestors
  machine ntl m64Step m64Ops m64Data
Libs
  wordsLib blastLib

(* The registers an instruction names are VM registers. *)
Definition rok_def:
  rok ins <=>
    case ins of
    | Li a imm => a < 16
    | Mov a b => a < 16 /\ b < 16
    | Ext f a b => a < 16 /\ b < 16
    | Alu f a b c => a < 16 /\ b < 16 /\ c < 16
    | Sel a b c d => a < 16 /\ b < 16 /\ c < 16 /\ d < 16
    | Load wd a b imm => a < 16 /\ b < 16
    | Store wd a b imm => a < 16 /\ b < 16
    | Bnz a t => a < 16
    | Jal a t => a < 16
    | Jr a => a < 16
    | _ => T
End

Definition body_def:
  body ins =
    case ins of
    | Li a imm => SOME (li_code (vreg a) imm)
    | Mov a b => SOME (mov_code (vreg a) (vreg b))
    | Ext f a b => SOME (ext_code f (vreg a) (vreg b))
    | Alu f a b c => alu_code f (vreg a) (vreg b) (vreg c)
    | Sel a b c d => SOME (sel_code (vreg a) (vreg b) (vreg c) (vreg d))
    | Load wd a b imm => SOME (load_code a b imm (width_bytes wd))
    | _ => NONE
End

Definition dst_def:
  dst ins =
    case ins of
    | Li a imm => a
    | Mov a b => a
    | Ext f a b => a
    | Alu f a b c => a
    | Sel a b c d => a
    | Load wd a b imm => a
    | _ => 0
End

Definition body_val_def:
  body_val ins (s : state) =
    case ins of
    | Li a imm => sw2sw imm
    | Mov a b => s.regs b
    | Ext f a b => ext_eval f (s.regs b)
    | Alu f a b c => alu_eval f (s.regs b) (s.regs c)
    | Sel a b c d => if s.regs b <> 0w then s.regs c else s.regs d
    | Load wd a b imm => load_le s.mem (ea s b imm) (width_bytes wd)
    | _ => 0w
End

(* An operation that gives v in a VM register keeps the relations, with that register set. *)
Theorem gives_rel:
  a < 16 /\ gives is ms (vreg a) v /\ m64_regs s ms /\ m64_mem p s ms ==>
  ?ms'. xs is ms = SOME ms' /\ m64_regs (s with regs := set_reg s.regs a v) ms' /\ m64_mem p s ms' /\ ms'.MEM = ms.MEM /\
        !r. ~scratch r /\ (!j. j < 16 ==> r <> vreg j) ==> ms'.gpr r = ms.gpr r
Proof
  strip_tac >> fs [gives_def] >> drule vreg_not >> strip_tac >>
  `s'.gpr 5w = ms.gpr 5w` by (qpat_x_assum `!r. r <> vreg a /\ _ ==> _` (qspec_then `5w` mp_tac) >> simp [scratch_def]) >>
  rpt conj_tac >>
  FIRST [
    simp [m64_regs_def, set_reg_def, combinTheory.APPLY_UPDATE_THM] >> rpt strip_tac >> Cases_on `a = j` >- fs [] >>
      `vreg j <> vreg a` by simp [vreg_11] >> `~scratch (vreg j)` by metis_tac [vreg_not] >>
      qpat_x_assum `!r. r <> vreg a /\ _ ==> _` (qspec_then `vreg j` mp_tac) >> simp [] >> fs [m64_regs_def] >> NO_TAC,
    fs [m64_mem_def] >> NO_TAC,
    fs [] >> NO_TAC,
    rpt strip_tac >> qpat_x_assum `!r. r <> vreg a /\ _ ==> _` irule >> metis_tac []]
QED

Theorem body_correct:
  rok ins /\ body ins = SOME is /\ m64_regs s ms /\ m64_mem p s ms /\
  (!wd a b imm. ins = Load wd a b imm ==> in_bounds p (ea s b imm) (width_bytes wd)) ==>
  ?ms'. xs is ms = SOME ms' /\ m64_regs (s with regs := set_reg s.regs (dst ins) (body_val ins s)) ms' /\
        m64_mem p s ms' /\ ms'.MEM = ms.MEM /\ !r. ~scratch r /\ (!j. j < 16 ==> r <> vreg j) ==> ms'.gpr r = ms.gpr r
Proof
  strip_tac >> irule gives_rel >> simp [] >>
  Cases_on `ins` >> gvs [body_def, rok_def, dst_def, body_val_def] >>
  `!j. j < 16 ==> s.regs j = ms.gpr (vreg j)` by fs [m64_regs_def] >> pop_assum (fn th => fs [th]) >>
  FIRST [MATCH_ACCEPT_TAC li_correct, MATCH_ACCEPT_TAC mov_correct, MATCH_ACCEPT_TAC ext_correct,
         irule alu_correct >> first_assum ACCEPT_TAC,
         irule sel_correct >> imp_res_tac vreg_not >> fs [scratch_def],
         `0 < width_bytes w /\ width_bytes w <= 8` by (Cases_on `w` >> simp [width_bytes_def]) >>
           irule load_correct >> metis_tac []]
QED

Theorem body_dst:
  body ins = SOME is ==> rok ins ==> dst ins < 16
Proof
  Cases_on `ins` >> simp [body_def, rok_def, dst_def]
QED
