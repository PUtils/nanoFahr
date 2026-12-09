(* Stage 7 of docs/design/homomorphic.md, the frc front-end: oblivious loops.

   A loop whose exit condition is secret cannot branch on that condition without leaking it through the control trace. frc lowers it to
   a loop that runs to a PUBLIC bound N -- the bound frc's range/`decreases` analysis proves finite (the loop-bound row of the design) --
   with a secret "done" flag. The counter and the bound are public, so the loop test and the back-edge branch read only public
   registers; the body's effect on the secret state is masked by the done flag (each secret update becomes an if-converted select, as in
   fheIfConvScript: once done, freeze). The public trace -- how many iterations, which pc at each step -- is then a function of N alone,
   the same for every input, while the secret data stays in the secret registers.

   This theory builds that lowering as an NTL program and proves its secrecy, reusing the fheIfConv region machinery for the masked
   body:

     loop_blocks body ri rn rc rone h b e
       h (header): rc := (ri <+ rn)        -- a PUBLIC compare of the counter against the bound
                   XBranch rc b e           -- branch on the public result: body if below the bound, else exit
       b (body):   compile body             -- the masked secret updates (all into secret registers), per fheIfConv
                   rone := 1; ri := ri + rone  -- advance the PUBLIC counter
                   XGoto h                  -- back-edge

   loop_wl_prog: when the counter ri, the bound rn, the compare scratch rc and the increment scratch rone are public, and the body
   writes only secret registers, the whole program is well-labelled (wl_prog). Every control decision (the header compare, the
   back-edge branch) reads only public registers; every secret write has no public-flow obligation.

   loop_non_interference: therefore secrecy_non_interference applies -- two states that differ only in the secret registers and memory
   run the loop to states still differing only there, and make the same memory-access trace. The secret exit condition, carried in the
   done flag inside the body, reaches neither the number of iterations nor the addresses touched.

   What this theory proves is the SECRECY of the lowering. The functional correctness of the mask -- that running the body to the
   public bound N with the done-flag freeze computes the same final secret state as the reference loop that exits early on the secret
   condition -- is the remaining obligation for this pass (a run induction over the public bound against a reference semantics, in the
   style of fheIfConv's compile_correct); it is stated in the design's loop-bound row and left to the correctness proof. No part of it
   is assumed here. *)

Theory fheObLoop
Ancestors
  fheIfConv fheObliviousMem ntl machine words list arithmetic
Libs
  wordsLib

(* ---- The lowering: the loop as an NTL program over three pcs ---- *)

Definition loop_blocks_def:
  loop_blocks body ri rn rc rone h b e =
    (\pc.
       if pc = h then
         SOME ([NAlu Ltu rc ri rn], XBranch rc b e h)
       else if pc = b then
         SOME (compile body ++ [NSetReg rone 1w; NAlu Add ri ri rone], XGoto h b)
       else NONE)
End

(* ---- The public registers the loop's control uses ---- *)

(* The counter, the bound, the compare result and the increment constant are all public: no secret drives the control. *)
Definition loop_public_def:
  loop_public sec ri rn rc rone =
    (~sec ri /\ ~sec rn /\ ~sec rc /\ ~sec rone)
End

(* ---- Well-labelledness ---- *)

Theorem loop_wl_prog:
  h <> b /\ loop_public sec ri rn rc rone /\ region_secret sec body ==>
  wl_prog sec (loop_blocks body ri rn rc rone h b e)
Proof
  rw [wl_prog_def, loop_blocks_def] \\ Cases_on ‘pc = h’ \\ gvs []
  >- (* header block *)
    (rw [wl_block_def, wl_exit_def, wl_nop_def] \\ fs [loop_public_def])
  \\ (* body block *)
  Cases_on ‘pc = b’ \\ gvs []
  \\ rw [wl_block_def, wl_exit_def, EVERY_APPEND, wl_nop_def] \\ fs [loop_public_def]
  \\ irule compile_wl \\ fs []
QED

(* ---- The payoff: secrecy non-interference for the oblivious loop ---- *)

Theorem loop_non_interference:
  h <> b /\ loop_public sec ri rn rc rone /\ region_secret sec body ==>
  !n s1 w1 s2 w2.
    low sec s1 s2 ==>
    mem_trace fo host p (loop_blocks body ri rn rc rone h b e) n s1 w1 =
      mem_trace fo host p (loop_blocks body ri rn rc rone h b e) n s2 w2 /\
    low sec (FST (nrun fo host p (loop_blocks body ri rn rc rone h b e) n s1 w1))
            (FST (nrun fo host p (loop_blocks body ri rn rc rone h b e) n s2 w2))
Proof
  strip_tac \\ rpt gen_tac \\ strip_tac
  \\ irule secrecy_non_interference
  \\ fs [loop_wl_prog]
QED
