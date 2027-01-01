(* Facts on direct edges (docs/design/optimizer.md, pass 3).

   A fact is about the registers: one has a known value, one is below another unsigned, or one is the result of comparing two. A list
   of facts holds of a register file when each does. Each instruction carries facts from before it to after it (tf), and a bnz adds
   to its taken edge what the comparison it tests says (taken). A bounds check is settled by facts that put the address and the
   access below the memory's size (settles), and a settled check passes, so the code may leave it out.

   Nothing here trusts where the facts come from. A backend keeps a second copy of a block, entered only with the facts of that block
   holding: a direct edge goes to the copy when its own facts imply the copy's (implies), which is a test the backend makes as it
   writes the code, and to the checked block otherwise. Everything is stated against the VM's operations, with no backend in it. *)
Theory ntlFacts
Ancestors
  arithmetic list words machine ntl
Libs
  wordsLib blastLib BasicProvers

Datatype:
  fact = KEq num word64 | KLt num num | KCmp num num num
End

Definition kholds_def:
  kholds (r : num -> word64) (KEq a v) = (r a = v) /\
  kholds r (KLt x y) = (r x <+ r y) /\
  kholds r (KCmp a x y) = (r a = if r x <+ r y then 1w else 0w)
End

Definition fholds_def:
  fholds fs r <=> EVERY (kholds r) fs
End

Definition mentions_def:
  mentions a (KEq b v) = (a = b) /\
  mentions a (KLt x y) = (a = x \/ a = y) /\
  mentions a (KCmp b x y) = (a = b \/ a = x \/ a = y)
End

Definition kill_def:
  kill a fs = FILTER (\f. ~mentions a f) fs
End

(* The facts after instruction i, from those before it. *)
Definition tf_def:
  tf (i : num) ins fs =
    case ins of
    | Li a imm => KEq a (sw2sw imm) :: kill a fs
    | Mov a b => kill a fs
    | Ext f a b => kill a fs
    | Alu f a b c => if f = Ltu /\ a <> b /\ a <> c then KCmp a b c :: kill a fs else kill a fs
    | Sel a b c d => kill a fs
    | Divu a b c => kill a fs
    | Remu a b c => kill a fs
    | Divs a b c => kill a fs
    | Rems a b c => kill a fs
    | FBin f a b c => kill a fs
    | FCmp f a b c => kill a fs
    | FUn f a b => kill a fs
    | Load wd a b imm => kill a fs
    | Jal a t => KEq a (n2w (i + 1)) :: kill a fs
    | Host cap => kill 0 fs
    | HostIo cap => kill 1 (kill 0 fs)
    | _ => fs
End

(* The taken edge of a bnz on a: what a comparison into a says when a is not 0. *)
Definition taken_def:
  taken a fs = FLAT (MAP (\f. case f of KCmp b x y => if b = a then [KLt x y] else [] | _ => []) fs) ++ fs
End

Definition implies_def:
  implies fs gs <=> EVERY (\g. MEM g fs) gs
End

(* A check of nb bytes at register b plus imm, settled: b's value is known, or below a known value, and the offset is not negative. *)
Definition settles_def:
  settles p fs b (imm : word32) nb <=>
    p.mem_size < dimword (:64) /\ ~word_msb imm /\
    EXISTS (\f. case f of
                | KEq a v => a = b /\ w2n v + w2n imm + nb <= p.mem_size
                | KLt x y => x = b /\ EXISTS (\g. case g of KEq c n => c = y /\ w2n n + w2n imm + nb <= p.mem_size + 1 | _ => F) fs
                | _ => F) fs
End

Definition settled_def:
  settled p fs ins <=>
    case ins of
    | Load wd a b imm => settles p fs b imm (width_bytes wd)
    | Store wd a b imm => settles p fs b imm (width_bytes wd)
    | _ => F
End

(* ---- Soundness ---- *)

Theorem kill_holds:
  fholds fs r ==> fholds (kill a fs) ((a =+ v) r)
Proof
  rw [fholds_def, kill_def, EVERY_FILTER] >> irule EVERY_MONOTONIC >> qexists_tac `kholds r` >> rw [] >>
  Cases_on `x` >> fs [kholds_def, mentions_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem kill_set_r:
  fholds fs s.regs ==> fholds (kill a fs) (set_r s a v).regs
Proof
  rw [set_r_def, set_reg_def, kill_holds]
QED

Theorem implies_sound:
  fholds fs r /\ implies fs gs ==> fholds gs r
Proof
  rw [fholds_def, implies_def, EVERY_MEM]
QED

Theorem taken_flat[local]:
  !fs. EVERY (kholds r) fs /\ r a <> 0w ==>
       EVERY (kholds r) (FLAT (MAP (\f. case f of KCmp b x y => if b = a then [KLt x y] else [] | _ => []) fs))
Proof
  Induct >> simp [EVERY_APPEND] >> Cases >> rw [kholds_def, EVERY_APPEND] >> gvs [] >> every_case_tac >> gvs []
QED

Theorem taken_sound:
  fholds fs r /\ r a <> 0w ==> fholds (taken a fs) r
Proof
  simp_tac std_ss [fholds_def, taken_def, EVERY_APPEND] >> metis_tac [taken_flat]
QED

Theorem fholds_cons[local]:
  fholds (f :: fs) r <=> kholds r f /\ fholds fs r
Proof
  simp [fholds_def]
QED

Theorem kill_set_r2[local]:
  fholds fs r ==> fholds (kill 1 (kill 0 fs)) (set_reg (set_reg r 0 v) 1 u)
Proof
  rw [set_reg_def] >> irule kill_holds >> irule kill_holds >> fs []
QED

Theorem tf_sound:
  fholds fs s.regs /\ nops_eval fo host p (FST (tr_instr i ins)) s w = (INL s1, w1) ==> fholds (tf i ins fs) s1.regs
Proof
  Cases_on `ins` >> simp [tr_instr_def, tf_def, nops_eval_def, nop_eval_def, LET_THM] >> rpt strip_tac >>
  gvs [AllCaseEqs ()] >> rpt (pairarg_tac >> gvs [AllCaseEqs ()]) >>
  rw [fholds_cons] >> gvs [kill_set_r, kill_set_r2] >>
  rw [kholds_def, set_r_def, set_reg_def, combinTheory.APPLY_UPDATE_THM, alu_eval_def] >> gvs []
QED

Theorem sw2sw_pos[local]:
  ~word_msb (imm : word32) ==> (sw2sw imm : word64) = w2w imm
Proof
  BBLAST_TAC
QED

(* One fact that settles a check: the address register's value is below the memory's size by the access and the offset. *)
Theorem keq_le[local]:
  !fs r b v imm nb ms.
  (!g. MEM g fs ==> kholds r g) ==> MEM (KEq b v) fs ==> w2n v + w2n (imm : word32) + nb <= ms ==>
  w2n (r b) + w2n imm + nb <= ms
Proof
  rpt strip_tac >> `kholds r (KEq b v)` by metis_tac [] >> fs [kholds_def]
QED

Theorem klt_le[local]:
  !fs r b y n imm nb ms.
  (!g. MEM g fs ==> kholds r g) ==> MEM (KLt b y) fs ==> MEM (KEq y n) fs ==> w2n n + w2n (imm : word32) + nb <= ms + 1 ==>
  w2n (r b) + w2n imm + nb <= ms
Proof
  rpt strip_tac >> `kholds r (KLt b y) /\ kholds r (KEq y n)` by metis_tac [] >>
  fs [kholds_def, wordsTheory.WORD_LO] >> decide_tac
QED

Theorem ex_keq[local]:
  !fs. EXISTS (\g. case g of KEq c n => P c n | _ => F) fs <=> ?c n. MEM (KEq c n) fs /\ P c n
Proof
  Induct >> simp [] >> Cases >> simp [] >> metis_tac []
QED

Theorem settles_one[local]:
  !fs f r b imm nb ms.
    (!g. MEM g fs ==> kholds r g) /\ MEM f fs /\
    (case f of
     | KEq a v => a = b /\ w2n v + w2n (imm : word32) + nb <= ms
     | KLt x y => x = b /\ EXISTS (\g. case g of KEq c n => c = y /\ w2n n + w2n imm + nb <= ms + 1 | _ => F) fs
     | _ => F) ==>
    w2n (r b) + w2n imm + nb <= ms
Proof
  rpt gen_tac >> Cases_on `f` >> simp [ex_keq] >> rpt strip_tac >> gvs [] >>
  imp_res_tac keq_le >> imp_res_tac klt_le >> fs []
QED

Theorem settles_sound:
  fholds fs s.regs /\ settles p fs b imm nb ==> in_bounds p (ea s b imm) nb
Proof
  simp_tac std_ss [settles_def] >> strip_tac >>
  `w2n (s.regs b) + w2n imm + nb <= p.mem_size`
    by (qpat_x_assum `EXISTS _ fs` (qx_choose_then `f` strip_assume_tac o REWRITE_RULE [Once EXISTS_MEM]) >>
        match_mp_tac (Q.SPECL [`fs`, `f`] settles_one) >> fs [fholds_def, EVERY_MEM]) >>
  asm_simp_tac (srw_ss()) [ea_def, in_bounds_def, sw2sw_pos] >>
  `w2n (w2w imm : word64) = w2n imm` by simp [wordsTheory.w2n_w2w] >>
  `w2n (s.regs b + w2w imm) = w2n (s.regs b) + w2n imm`
    by (rewrite_tac [wordsTheory.word_add_def, wordsTheory.w2n_n2w] >> asm_rewrite_tac [] >>
        irule arithmeticTheory.LESS_MOD >> fs [] >> decide_tac) >>
  fs [] >> decide_tac
QED

(* A settled check passes, so the operations with it and without it run alike. *)
Theorem settled_check:
  fholds fs s.regs /\ settled p fs ins /\ ins = Load wd a b imm \/ fholds fs s.regs /\ settled p fs ins /\ ins = Store wd a b imm ==>
  nop_eval fo host p (NCheck b imm (width_bytes wd) i) s w = (INL s, w)
Proof
  rw [] >> fs [settled_def] >> drule_all settles_sound >> simp [nop_eval_def]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("kill_holds", kill_holds), ("kill_set_r", kill_set_r), ("implies_sound", implies_sound),
           ("taken_sound", taken_sound), ("tf_sound", tf_sound), ("settles_sound", settles_sound),
           ("settled_check", settled_check)];
