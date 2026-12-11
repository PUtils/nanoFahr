(* Stage 7 of docs/design/homomorphic.md, the frc front-end: functional correctness of the oblivious index-scan lowering.

   fheObIndexScript proved the SECRECY of the scan (its address and control trace are a function of the public range alone). This
   theory proves it computes the right thing, stated against the operational reference: after the scan over the public slot range,
   the secret result register holds the datum the VM would load directly at the slot named by the secret index.

   The scan is an oblivious loop whose body loads the current PUBLIC slot, compares the PUBLIC slot counter to the secret index, and
   selects the loaded datum into the running result on a match. The body stores nothing, so memory is invariant across the scan; the
   load address advances in lockstep with the slot counter. The convention pinned here matches fheObIndex: pb is the public scan
   address, pj the public slot counter, rn the public bound, and rv/rhit/ridx/rx the secret datum/hit-flag/index/result. *)

Theory fheObIndexCorrect
Ancestors
  fheObIndex ntl machine words list arithmetic combin
Libs
  wordsLib

(* ---- Register distinctness for the scan ---- *)

Definition idx_distinct_def:
  idx_distinct pb pj rv rhit ridx rx rone rc rn =
    ALL_DISTINCT [pb; pj; rv; rhit; ridx; rx; rone; rc; rn]
End

(* ---- The per-round register transform ---- *)

(* The body's updates, threaded in operational order with the reads left symbolic so the op list evaluates to this term by
   reflexivity (as in fheObLoop's body_tr): load the current public slot into rv, set the hit flag (slot counter = secret index),
   select the loaded datum into rx on a hit, then advance the public slot counter and scan address. *)
Definition idx_tr_def:
  idx_tr wd pb off rv rhit pj ridx rx rone m r =
    let r1 = set_reg r rv (load_le m (w2n (r pb + sw2sw off)) (width_bytes wd)) in
    let r2 = set_reg r1 rhit (if r1 pj = r1 ridx then 1w else 0w) in
    let r3 = set_reg r2 rx (if r2 rhit <> 0w then r2 rv else r2 rx) in
    let r4 = set_reg r3 rone 1w in
    let r5 = set_reg r4 pj (r4 pj + r4 rone) in
            set_reg r5 pb (r5 pb + r5 rone)
End

(* One whole round: the header set rc to 1 (the taken branch), then the body transform. *)
Definition idx_round_tr_def:
  idx_round_tr wd pb off rv rhit pj ridx rx rone rc m r =
    idx_tr wd pb off rv rhit pj ridx rx rone m (set_reg r rc 1w)
End

(* k rounds. *)
Definition idx_rounds_def:
  idx_rounds wd pb off rv rhit pj ridx rx rone rc m 0 r = r /\
  idx_rounds wd pb off rv rhit pj ridx rx rone rc m (SUC k) r =
    idx_rounds wd pb off rv rhit pj ridx rx rone rc m k
      (idx_round_tr wd pb off rv rhit pj ridx rx rone rc m r)
End

(* ---- One body: the slot's bounds check passes, then idx_tr applies ---- *)

Theorem idx_body_eval:
  in_bounds p (w2n (s.regs pb + sw2sw off)) (width_bytes wd) ==>
  nops_eval fo host p (index_body wd pb off rv rhit pj ridx rx rone pcid) s w =
    (INL (s with regs := idx_tr wd pb off rv rhit pj ridx rx rone s.mem s.regs), w)
Proof
  strip_tac
  \\ full_simp_tac (srw_ss ())
       [index_body_def, nops_eval_def, nop_eval_def, ea_def, set_r_def,
        alu_eval_def, idx_tr_def, state_component_equality, boolTheory.LET_THM]
QED

(* ---- One round of the scan: header then body, two steps, counter advanced ---- *)

Theorem idx_round:
  idx_distinct pb pj rv rhit ridx rx rone rc rn /\
  h <> b /\ h < p.code_len /\ b < p.code_len /\
  in_bounds p (w2n (s.regs pb + sw2sw off)) (width_bytes wd) /\
  s.pc = h /\ s.stat = Running /\ s.regs pj <+ s.regs rn ==>
  nrun fo host p (index_blocks wd pb off rv rhit pj ridx rx rone rc rn h b e pcid) 2 s w =
    (s with <| pc := h ;
               regs := idx_round_tr wd pb off rv rhit pj ridx rx rone rc s.mem s.regs |>, w)
Proof
  strip_tac
  \\ ‘(2:num) = SUC (SUC 0)’ by simp []
  \\ pop_assum (fn th => rewrite_tac [th])
  \\ simp [nrun_def, nstep_def, index_blocks_def]
  \\ simp [nops_eval_def, nop_eval_def, set_r_def, alu_eval_def]
  \\ ‘(if s.regs pj <+ s.regs rn then 1w else 0w) = 1w’ by fs [] \\ simp []
  \\ simp [nexit_eval_def, jump_def, set_reg_def, APPLY_UPDATE_THM]
  \\ ‘pb <> rc’ by (qpat_x_assum ‘idx_distinct _ _ _ _ _ _ _ _ _’ mp_tac
                    \\ simp_tac (srw_ss ()) [idx_distinct_def, listTheory.ALL_DISTINCT, listTheory.MEM])
  \\ ‘((rc =+ 1w) s.regs) pb = s.regs pb’ by simp [APPLY_UPDATE_THM]
  \\ full_simp_tac (srw_ss ())
       [idx_body_eval, idx_round_tr_def, set_reg_def, state_component_equality]
QED

(* ---- A round advances the two public counters by one and leaves the bound unchanged ---- *)

Theorem idx_round_tr_pub:
  idx_distinct pb pj rv rhit ridx rx rone rc rn ==>
  idx_round_tr wd pb off rv rhit pj ridx rx rone rc m r pb = r pb + 1w /\
  idx_round_tr wd pb off rv rhit pj ridx rx rone rc m r pj = r pj + 1w /\
  idx_round_tr wd pb off rv rhit pj ridx rx rone rc m r rn = r rn
Proof
  strip_tac
  \\ qpat_x_assum ‘idx_distinct _ _ _ _ _ _ _ _ _’
       (strip_assume_tac o SIMP_RULE (srw_ss ()) [idx_distinct_def, listTheory.ALL_DISTINCT, listTheory.MEM])
  \\ asm_simp_tac bool_ss
       [idx_round_tr_def, idx_tr_def, set_reg_def, combinTheory.APPLY_UPDATE_THM, boolTheory.LET_THM]
QED

(* ---- Step composition for nrun (as in fheObLoopCorrect) ---- *)

Theorem nrun_add:
  !m n s w.
    nrun fo host p blk (m + n) s w =
      nrun fo host p blk n (FST (nrun fo host p blk m s w)) (SND (nrun fo host p blk m s w))
Proof
  Induct \\ simp [nrun_def, arithmeticTheory.ADD_CLAUSES]
  \\ rpt gen_tac \\ Cases_on ‘nstep fo host p blk s w’ \\ simp [nrun_def]
QED

(* ---- The scan runs exactly k rounds over the public range ---- *)

Theorem idx_correct:
  idx_distinct pb pj rv rhit ridx rx rone rc rn /\
  h <> b /\ h < p.code_len /\ b < p.code_len /\ e < p.code_len ==>
  !k s.
    s.pc = h /\ s.stat = Running /\
    w2n (s.regs pj) + k = w2n (s.regs rn) /\
    (!i. i < k ==> in_bounds p (w2n (s.regs pb + n2w i + sw2sw off)) (width_bytes wd)) ==>
    nrun fo host p (index_blocks wd pb off rv rhit pj ridx rx rone rc rn h b e pcid) (2 * k + 1) s w =
      (s with <| pc := e ;
                 regs := set_reg (idx_rounds wd pb off rv rhit pj ridx rx rone rc s.mem k s.regs) rc 0w |>, w)
Proof
  strip_tac \\ Induct
  >- (* k = 0: the counter has reached the bound; the header branches to the exit *)
   (rpt strip_tac
    \\ ‘s.regs pj = s.regs rn’ by metis_tac [wordsTheory.w2n_11, arithmeticTheory.ADD_0]
    \\ ‘(2:num) * 0 + 1 = SUC 0’ by simp []
    \\ pop_assum (fn th => rewrite_tac [th])
    \\ asm_simp_tac (srw_ss ())
         [nrun_def, nstep_def, index_blocks_def, nops_eval_def, nop_eval_def, set_r_def,
          alu_eval_def, wordsTheory.WORD_LO, nexit_eval_def, jump_def, set_reg_def,
          APPLY_UPDATE_THM, idx_rounds_def, state_component_equality, boolTheory.LET_THM])
  \\ (* k+1: one round, then k more by the induction hypothesis *)
  rpt strip_tac
  \\ ‘s.regs pj <+ s.regs rn’ by (simp [wordsTheory.WORD_LO] \\ fs [])
  \\ ‘2 * SUC k + 1 = 2 + (2 * k + 1)’ by simp []
  \\ pop_assum (fn th => rewrite_tac [th]) \\ simp [Once nrun_add]
  \\ ‘in_bounds p (w2n (s.regs pb + sw2sw off)) (width_bytes wd)’ by
       (first_x_assum (qspec_then ‘0’ mp_tac) \\ simp [])
  \\ ‘nrun fo host p (index_blocks wd pb off rv rhit pj ridx rx rone rc rn h b e pcid) 2 s w =
        (s with <|pc := h; regs := idx_round_tr wd pb off rv rhit pj ridx rx rone rc s.mem s.regs|>, w)’
       by (irule idx_round \\ fs [])
  \\ pop_assum (fn th => simp [th])
  \\ qmatch_goalsub_abbrev_tac ‘nrun _ _ _ _ _ sB _’
  \\ ‘idx_round_tr wd pb off rv rhit pj ridx rx rone rc s.mem s.regs pb = s.regs pb + 1w /\
      idx_round_tr wd pb off rv rhit pj ridx rx rone rc s.mem s.regs pj = s.regs pj + 1w /\
      idx_round_tr wd pb off rv rhit pj ridx rx rone rc s.mem s.regs rn = s.regs rn’
       by metis_tac [idx_round_tr_pub]
  \\ ‘sB.pc = h’ by (unabbrev_all_tac \\ simp [])
  \\ ‘sB.stat = Running’ by (unabbrev_all_tac \\ simp [])
  \\ ‘w2n (sB.regs pj) + k = w2n (sB.regs rn)’ by
       (unabbrev_all_tac \\ simp []
        \\ ‘w2n (s.regs pj + 1w) = w2n (s.regs pj) + 1’ by
             (‘w2n (s.regs pj) + 1 < dimword (:64)’ by
                (‘w2n (s.regs rn) < dimword (:64)’ by simp [wordsTheory.w2n_lt] \\ fs [])
              \\ simp [wordsTheory.word_add_def, wordsTheory.w2n_n2w])
        \\ fs [])
  \\ ‘!i. i < k ==> in_bounds p (w2n (sB.regs pb + n2w i + sw2sw off)) (width_bytes wd)’ by
       (rpt strip_tac
        \\ ‘sB.regs pb = s.regs pb + 1w’ by (unabbrev_all_tac \\ simp [])
        \\ pop_assum (fn th => rewrite_tac [th])
        \\ ‘s.regs pb + 1w + n2w i = s.regs pb + n2w (i + 1)’ by
             simp_tac std_ss [GSYM wordsTheory.word_add_n2w, arithmeticTheory.ADD1,
                   AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]
        \\ pop_assum (fn th => rewrite_tac [th])
        \\ first_x_assum (qspec_then ‘i + 1’ mp_tac)
        \\ impl_tac >- simp [] \\ strip_tac \\ asm_rewrite_tac [])
  \\ first_x_assum (qspec_then ‘sB’ mp_tac) \\ simp []
  \\ disch_then kall_tac \\ unabbrev_all_tac \\ simp [idx_rounds_def, state_component_equality]
QED
