(* Stage 7 of docs/design/homomorphic.md, the frc front-end: range-bounded secret indexing.

   An array access at a secret index cannot address memory at that index without leaking it through the address trace. frc lowers it to
   a SCAN over the public slot range the index's proved range can reach (the range cert, cert_check in fheLowerScript, supplies the
   bound) -- the whole-range scan touches the same public addresses for every input, and the secret index only drives a data select:

     for j in lo..hi (PUBLIC scan):
        v   := load a[j]         -- a PUBLIC address: the scan pointer, not the secret index
        hit := (j == idx)        -- SECRET: the secret index compared to the public slot
        x   := sel(hit, v, x)    -- keep this slot's value when it is the one, else the running result; all SECRET

   This is an oblivious loop (fheObLoop) whose body is a public-addressed load plus a straight-line secret merge. The scan pointer, the
   slot counter and the bound are public, so the bounds check, the load address and the loop control read only public registers; the
   loaded datum, the hit flag and the running result are secret. The address pattern -- which slots, in which order -- is a function of
   the public range alone, the same for every input, while the secret index reaches only the data selects.

   index_blocks is the read form. The write form a[idx] := x is the mirror (load old, nv := sel(hit, x, old), store nv at the public
   address) and has the same labelling; it is described in the design and left to the write lowering.

   index_wl_prog / index_non_interference: when the scan pointer, slot counter, bound, compare and increment registers are public and
   the loaded datum, hit flag, secret index and result are secret, the program is well-labelled, so secrecy_non_interference applies --
   two states differing only in secret registers and memory run the scan to states still differing only there and touch the same
   addresses in the same order. The secret index reaches neither the addresses nor the control.

   As with fheObLoop this theory proves the SECRECY of the lowering. Functional correctness -- that the scan-and-select computes a[idx]
   (read) or the array with slot idx set to x (write), given the proved range contains idx -- is the remaining obligation, to be proved
   with the loop mask's correctness once the conventions are pinned. Nothing here assumes it. *)

Theory fheObIndex
Ancestors
  fheIfConv fheObliviousMem ntl machine words list arithmetic
Libs
  wordsLib

(* ---- The read-indexing body: one slot of the scan ---- *)

(* pb  : the PUBLIC scan address register (advances by one each slot)
   pj  : the PUBLIC slot counter (compared to the secret index)
   rv  : the SECRET register the slot's datum is loaded into
   rhit: the SECRET hit flag (pj == idx)
   ridx: the SECRET index
   rx  : the SECRET running result
   rone: a PUBLIC register holding the increment 1 *)
Definition index_body_def:
  index_body wd (pb:num) (off:word32) rv rhit (pj:num) ridx rx rone pcid =
    [ NCheck pb off (width_bytes wd) pcid;      (* bounds check on the PUBLIC scan address *)
      NLoad wd rv pb off;                       (* v := load a[pb] into the SECRET rv *)
      NAlu Eq rhit pj ridx;                     (* hit := (pj == idx), SECRET *)
      NSel rx rhit rv rx;                       (* x := if hit then v else x, SECRET *)
      NSetReg rone 1w;
      NAlu Add pj pj rone;                      (* advance the PUBLIC slot counter *)
      NAlu Add pb pb rone ]                     (* advance the PUBLIC scan address *)
End

Definition index_blocks_def:
  index_blocks wd pb off rv rhit pj ridx rx rone rc rn h b e pcid =
    (\pc.
       if pc = h then
         SOME ([NAlu Ltu rc pj rn], XBranch rc b e h)
       else if pc = b then
         SOME (index_body wd pb off rv rhit pj ridx rx rone pcid, XGoto h b)
       else NONE)
End

(* ---- The public and secret registers ---- *)

Definition index_public_def:
  index_public sec pb pj rn rc rone =
    (~sec pb /\ ~sec pj /\ ~sec rn /\ ~sec rc /\ ~sec rone)
End

Definition index_secret_def:
  index_secret sec rv rhit ridx rx =
    (sec rv /\ sec rhit /\ sec ridx /\ sec rx)
End

(* ---- Well-labelledness ---- *)

Theorem index_wl_prog:
  h <> b /\ index_public sec pb pj rn rc rone /\ index_secret sec rv rhit ridx rx ==>
  wl_prog sec (index_blocks wd pb off rv rhit pj ridx rx rone rc rn h b e pcid)
Proof
  rw [wl_prog_def, index_blocks_def] \\ Cases_on ‘pc = h’ \\ gvs []
  >- (* header block *)
    (rw [wl_block_def, wl_exit_def, wl_nop_def] \\ fs [index_public_def])
  \\ (* body block *)
  Cases_on ‘pc = b’ \\ gvs []
  \\ rw [wl_block_def, wl_exit_def, index_body_def, wl_nop_def]
  \\ fs [index_public_def, index_secret_def]
QED

(* ---- The payoff: secrecy non-interference for the oblivious index scan ---- *)

Theorem index_non_interference:
  h <> b /\ index_public sec pb pj rn rc rone /\ index_secret sec rv rhit ridx rx ==>
  !n s1 w1 s2 w2.
    low sec s1 s2 ==>
    mem_trace fo host p (index_blocks wd pb off rv rhit pj ridx rx rone rc rn h b e pcid) n s1 w1 =
      mem_trace fo host p (index_blocks wd pb off rv rhit pj ridx rx rone rc rn h b e pcid) n s2 w2 /\
    low sec (FST (nrun fo host p (index_blocks wd pb off rv rhit pj ridx rx rone rc rn h b e pcid) n s1 w1))
            (FST (nrun fo host p (index_blocks wd pb off rv rhit pj ridx rx rone rc rn h b e pcid) n s2 w2))
Proof
  strip_tac \\ rpt gen_tac \\ strip_tac
  \\ irule secrecy_non_interference
  \\ fs [index_wl_prog]
QED
