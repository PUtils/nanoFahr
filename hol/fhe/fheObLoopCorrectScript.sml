(* Stage 7 of docs/design/homomorphic.md, the frc front-end: functional correctness of the oblivious-loop lowering.

   fheObLoopScript proved the SECRECY of the lowering (the control and memory trace are input-independent). This theory proves it
   computes the right thing: the oblivious loop, run to its public bound, performs exactly one application of the body per slot in the
   range, in order -- so the masked bounded run equals the fold of the body over the range. The convention is pinned here: the body is
   a straight-line secret region (fheIfConv `gstmt`s), the public counter `ri` advances by one each iteration, and the loop exits when
   `ri` reaches the public bound `rn`. (The done-flag freeze is expressed inside the body as `GIf`-guarded commits, so the body's own
   `denote` already carries the mask; this theory establishes the iteration structure the mask rides on.)

   The key results:

   denote_pub: a secret region leaves every public register unchanged -- so the public counter the loop depends on is moved only by the
   loop's own increment, never by the body.

   nrun_add: a run of m+n steps is the n-step run from where the m-step run ends (step composition).

   loop_round: from the header with the counter below the bound, two steps -- header (public compare, branch to body) then body
   (the secret updates, then the counter increment, then the back-edge) -- return to the header with the counter advanced by one and the
   registers updated by the body.

   loop_correct: by induction on the number of iterations k (the counter starts k below the bound, no wrap), a (2k+1)-step run from the
   header ends at the exit pc with the registers equal to the k-fold body iteration -- the loop ran exactly the slots in the range and
   nothing more. This is the functional specification the secrecy proof's `loop_non_interference` runs alongside. *)

Theory fheObLoopCorrect
Ancestors
  fheObLoop fheIfConv ntl machine words list arithmetic combin
Libs
  wordsLib

(* ---- A secret region leaves public registers unchanged ---- *)

Theorem denote_pub:
  !body r x. region_secret sec body /\ ~sec x ==> denote body r x = r x
Proof
  Induct \\ simp [denote_def] \\ rpt strip_tac
  \\ ‘region_secret sec body’ by (fs [region_secret_def, listTheory.MEM] \\ metis_tac [])
  \\ Cases_on ‘h’ \\ fs [denote_def]
  \\ qmatch_goalsub_abbrev_tac ‘set_reg r dn vv x’
  \\ ‘sec dn’ by (fs [Abbr ‘dn’, region_secret_def, regs_of_def, listTheory.MEM] \\ metis_tac [])
  \\ ‘x <> dn’ by (strip_tac \\ fs [])
  \\ fs [set_reg_def, APPLY_UPDATE_THM]
QED

(* ---- Step composition for nrun ---- *)

Theorem nrun_add:
  !m n s w.
    nrun fo host p blk (m + n) s w =
      nrun fo host p blk n (FST (nrun fo host p blk m s w)) (SND (nrun fo host p blk m s w))
Proof
  Induct \\ simp [nrun_def, arithmeticTheory.ADD_CLAUSES]
  \\ rpt gen_tac \\ Cases_on ‘nstep fo host p blk s w’ \\ simp [nrun_def]
QED

(* Running a prefix then a suffix of operations. *)
Theorem nops_eval_append:
  !l1 s w.
    nops_eval fo host p (l1 ++ l2) s w =
      case nops_eval fo host p l1 s w of
        (INL s', w') => nops_eval fo host p l2 s' w'
      | (INR s', w') => (INR s', w')
Proof
  Induct \\ rw [nops_eval_def] \\ BasicProvers.EVERY_CASE_TAC \\ fs []
QED

(* ---- The per-iteration register transform ---- *)

(* The body's secret updates (denote body), then the public counter advance by one. *)
Definition body_tr_def:
  body_tr body ri rone r =
    (let r1 = set_reg (denote body r) rone 1w in set_reg r1 ri (r1 ri + r1 rone))
End

(* One whole round: the header set rc to 1 (the taken branch), then the body transform. *)
Definition round_tr_def:
  round_tr body ri rc rone r = body_tr body ri rone (set_reg r rc 1w)
End

(* k rounds. *)
Definition rounds_def:
  rounds body ri rc rone 0 r = r /\
  rounds body ri rc rone (SUC k) r = rounds body ri rc rone k (round_tr body ri rc rone r)
End

(* The body's op list evaluates to the body transform. *)
Theorem body_ops_eval:
  nops_eval fo host p (compile body ++ [NSetReg rone 1w; NAlu Add ri ri rone]) s w =
    (INL (s with regs := body_tr body ri rone s.regs), w)
Proof
  simp [nops_eval_append, compile_correct, nops_eval_def, nop_eval_def, set_r_def,
        alu_eval_def, body_tr_def, state_component_equality]
QED

(* A round leaves any public register other than the counter/compare/increment unchanged. *)
Theorem round_tr_pub:
  region_secret sec body /\ ~sec x /\ x <> ri /\ x <> rc /\ x <> rone ==>
  round_tr body ri rc rone r x = r x
Proof
  rw [round_tr_def, body_tr_def]
  \\ ‘denote body (set_reg r rc 1w) x = set_reg r rc 1w x’ by metis_tac [denote_pub]
  \\ fs [set_reg_def, APPLY_UPDATE_THM, boolTheory.LET_THM]
QED

(* A round advances the counter by one. *)
Theorem round_tr_ri:
  region_secret sec body /\ ~sec ri /\ ri <> rc /\ ri <> rone ==>
  round_tr body ri rc rone r ri = r ri + 1w
Proof
  rw [round_tr_def, body_tr_def]
  \\ ‘denote body (set_reg r rc 1w) ri = set_reg r rc 1w ri’ by metis_tac [denote_pub]
  \\ fs [set_reg_def, APPLY_UPDATE_THM, boolTheory.LET_THM]
QED

(* ---- One round of the loop: header then body, two steps, counter advanced ---- *)

Theorem loop_round:
  h <> b /\ h < p.code_len /\ b < p.code_len /\
  loop_public sec ri rn rc rone /\ region_secret sec body /\
  s.pc = h /\ s.stat = Running /\ s.regs ri <+ s.regs rn ==>
  nrun fo host p (loop_blocks body ri rn rc rone h b e) 2 s w =
    (s with <| pc := h ; regs := round_tr body ri rc rone s.regs |>, w)
Proof
  strip_tac
  \\ ‘(2:num) = SUC (SUC 0)’ by simp [] \\ asm_rewrite_tac []
  \\ simp [nrun_def, nstep_def, loop_blocks_def]
  \\ simp [nops_eval_def, nop_eval_def, set_r_def, alu_eval_def]
  \\ ‘(if s.regs ri <+ s.regs rn then 1w else 0w) = 1w’ by fs [] \\ simp []
  \\ simp [nexit_eval_def, jump_def, set_reg_def, APPLY_UPDATE_THM]
  \\ simp [nstep_def, loop_blocks_def, body_ops_eval]
  \\ simp [nexit_eval_def, jump_def, round_tr_def, state_component_equality]
  \\ fs [loop_public_def, set_reg_def]
QED

(* ---- The loop runs exactly k rounds over the range ---- *)

Theorem loop_correct:
  h <> b /\ h < p.code_len /\ b < p.code_len /\ e < p.code_len /\
  loop_public sec ri rn rc rone /\ region_secret sec body /\
  ri <> rc /\ ri <> rone /\ rn <> rc /\ rn <> rone /\ rn <> ri ==>
  !k s.
    s.pc = h /\ s.stat = Running /\ w2n (s.regs ri) + k = w2n (s.regs rn) ==>
    nrun fo host p (loop_blocks body ri rn rc rone h b e) (2 * k + 1) s w =
      (s with <| pc := e ; regs := set_reg (rounds body ri rc rone k s.regs) rc 0w |>, w)
Proof
  strip_tac \\ Induct
  >- (* k = 0: counter has reached the bound; header branches to the exit *)
   (rpt strip_tac
    \\ ‘s.regs ri = s.regs rn’ by metis_tac [wordsTheory.w2n_11, arithmeticTheory.ADD_0]
    \\ ‘(2:num) * 0 + 1 = SUC 0’ by simp []
    \\ pop_assum (fn th => rewrite_tac [th])
    \\ asm_simp_tac (srw_ss ())
         [nrun_def, nstep_def, loop_blocks_def, nops_eval_def, nop_eval_def, set_r_def,
          alu_eval_def, wordsTheory.WORD_LO, nexit_eval_def, jump_def, set_reg_def,
          APPLY_UPDATE_THM, rounds_def, state_component_equality, boolTheory.LET_THM])
  \\ (* k+1: one round, then k more by the induction hypothesis *)
  rpt strip_tac
  \\ ‘s.regs ri <+ s.regs rn’ by (simp [wordsTheory.WORD_LO] \\ fs [])
  \\ ‘2 * SUC k + 1 = 2 + (2 * k + 1)’ by simp []
  \\ pop_assum (fn th => rewrite_tac [th]) \\ simp [Once nrun_add]
  \\ ‘nrun fo host p (loop_blocks body ri rn rc rone h b e) 2 s w =
        (s with <| pc := h ; regs := round_tr body ri rc rone s.regs |>, w)’
       by (irule loop_round \\ fs [] \\ qexists_tac ‘sec’ \\ fs [])
  \\ pop_assum (fn th => simp [th])
  \\ qmatch_goalsub_abbrev_tac ‘nrun _ _ _ _ _ sB _’
  \\ ‘round_tr body ri rc rone s.regs ri = s.regs ri + 1w’
       by (irule round_tr_ri \\ fs [loop_public_def] \\ qexists_tac ‘sec’ \\ fs [loop_public_def])
  \\ ‘round_tr body ri rc rone s.regs rn = s.regs rn’
       by (irule round_tr_pub \\ fs [loop_public_def] \\ qexists_tac ‘sec’ \\ fs [loop_public_def])
  \\ ‘sB.pc = h /\ sB.stat = Running /\ w2n (sB.regs ri) + k = w2n (sB.regs rn)’
       by (unabbrev_all_tac \\ simp []
           \\ ‘w2n (s.regs ri + 1w) = w2n (s.regs ri) + 1’
                by (‘w2n (s.regs ri) + 1 < dimword (:64)’
                      by (‘w2n (s.regs rn) < dimword (:64)’ by simp [wordsTheory.w2n_lt] \\ fs [])
                    \\ simp [wordsTheory.word_add_def, wordsTheory.w2n_n2w])
           \\ fs [])
  \\ first_x_assum (qspec_then ‘sB’ mp_tac)
  \\ simp []
  \\ disch_then kall_tac
  \\ unabbrev_all_tac
  \\ simp [rounds_def, state_component_equality]
QED
