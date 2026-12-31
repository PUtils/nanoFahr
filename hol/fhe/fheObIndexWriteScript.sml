(* Stage 7 of docs/design/homomorphic.md, the frc front-end: range-bounded secret-indexed WRITE.

   fheObIndex proved the secrecy of the read scan a[idx]. This theory is the mirror for the write a[idx] := x. A store at a secret index
   would leak it through the address trace, so frc lowers it, like the read, to a SCAN over the public slot range the index's proved
   range can reach -- but each slot now reads its old datum, selects the new value on a hit, and stores the result back at the public
   scan address:

     for j in lo..hi (PUBLIC scan):
        old := load a[j]            -- a PUBLIC address: the scan pointer, not the secret index
        hit := (j == idx)           -- SECRET: the secret index compared to the public slot
        nv  := sel(hit, x, old)     -- the new value on a hit, else the slot's old datum; all SECRET
        store a[j] := nv            -- at the PUBLIC scan address

   Every slot is read and written once, at the public scan pointer, in range order -- the address pattern is a function of the public
   range alone, the same for every input, while the secret index reaches only the data select. The store's address register is public
   and its datum may be secret (wl_nop: NStore requires only the address public), so the body is well-labelled exactly as the read body
   is, with one extra secret register (the new value nv).

   index_write_wl_prog / index_write_non_interference: when the scan pointer, slot counter, bound, compare and increment registers are
   public and the old datum, hit flag, secret index, source value and new value are secret, the program is well-labelled, so
   secrecy_non_interference applies -- two states differing only in secret registers and memory run the scan to states still differing
   only there and touch the same addresses (reads and writes) in the same order. The secret index reaches neither the addresses nor the
   control.

   As with fheObIndex this theory proves the SECRECY of the lowering. Functional correctness -- that the scan leaves slot idx holding x
   and every other slot unchanged, given the proved range contains idx -- is the remaining obligation; unlike the read, the write mutates
   memory each round, so it is proved separately (fheObIndexWriteCorrect) with the per-round memory transform. Nothing here assumes it. *)

Theory fheObIndexWrite
Ancestors
  fheIfConv fheObliviousMem ntl machine words list arithmetic
Libs
  wordsLib

(* ---- The write-indexing body: one slot of the scan ---- *)

(* pb  : the PUBLIC scan address register (advances by one each slot)
   pj  : the PUBLIC slot counter (compared to the secret index)
   rold: the SECRET register the slot's old datum is loaded into
   rhit: the SECRET hit flag (pj == idx)
   ridx: the SECRET index
   rx  : the SECRET source value to write at the matching slot
   rnv : the SECRET new value stored back (x on a hit, else the old datum)
   rone: a PUBLIC register holding the increment 1 *)
Definition index_write_body_def:
  index_write_body wd (pb:num) (off:word32) rold rhit (pj:num) ridx rx rnv rone pcid =
    [ NCheck pb off (width_bytes wd) pcid;      (* bounds check on the PUBLIC scan address *)
      NLoad wd rold pb off;                     (* old := load a[pb] into the SECRET rold *)
      NAlu Eq rhit pj ridx;                     (* hit := (pj == idx), SECRET *)
      NSel rnv rhit rx rold;                    (* nv := if hit then x else old, SECRET *)
      NStore wd rnv pb off;                     (* a[pb] := nv at the PUBLIC scan address *)
      NSetReg rone 1w;
      NAlu Add pj pj rone;                      (* advance the PUBLIC slot counter *)
      NAlu Add pb pb rone ]                     (* advance the PUBLIC scan address *)
End

Definition index_write_blocks_def:
  index_write_blocks wd pb off rold rhit pj ridx rx rnv rone rc rn h b e pcid =
    (\pc.
       if pc = h then
         SOME ([NAlu Ltu rc pj rn], XBranch rc b e h)
       else if pc = b then
         SOME (index_write_body wd pb off rold rhit pj ridx rx rnv rone pcid, XGoto h b)
       else NONE)
End

(* ---- The public and secret registers ---- *)

Definition index_write_public_def:
  index_write_public sec pb pj rn rc rone =
    (~sec pb /\ ~sec pj /\ ~sec rn /\ ~sec rc /\ ~sec rone)
End

Definition index_write_secret_def:
  index_write_secret sec rold rhit ridx rx rnv =
    (sec rold /\ sec rhit /\ sec ridx /\ sec rx /\ sec rnv)
End

(* ---- Well-labelledness ---- *)

Theorem index_write_wl_prog:
  h <> b /\ index_write_public sec pb pj rn rc rone /\ index_write_secret sec rold rhit ridx rx rnv ==>
  wl_prog sec (index_write_blocks wd pb off rold rhit pj ridx rx rnv rone rc rn h b e pcid)
Proof
  rw [wl_prog_def, index_write_blocks_def] \\ Cases_on ‘pc = h’ \\ gvs []
  >- (* header block *)
    (rw [wl_block_def, wl_exit_def, wl_nop_def] \\ fs [index_write_public_def])
  \\ (* body block *)
  Cases_on ‘pc = b’ \\ gvs []
  \\ rw [wl_block_def, wl_exit_def, index_write_body_def, wl_nop_def]
  \\ fs [index_write_public_def, index_write_secret_def]
QED

(* ---- The payoff: secrecy non-interference for the oblivious index-write scan ---- *)

Theorem index_write_non_interference:
  h <> b /\ index_write_public sec pb pj rn rc rone /\ index_write_secret sec rold rhit ridx rx rnv ==>
  !n s1 w1 s2 w2.
    low sec s1 s2 ==>
    mem_trace fo host p (index_write_blocks wd pb off rold rhit pj ridx rx rnv rone rc rn h b e pcid) n s1 w1 =
      mem_trace fo host p (index_write_blocks wd pb off rold rhit pj ridx rx rnv rone rc rn h b e pcid) n s2 w2 /\
    low sec (FST (nrun fo host p (index_write_blocks wd pb off rold rhit pj ridx rx rnv rone rc rn h b e pcid) n s1 w1))
            (FST (nrun fo host p (index_write_blocks wd pb off rold rhit pj ridx rx rnv rone rc rn h b e pcid) n s2 w2))
Proof
  strip_tac \\ rpt gen_tac \\ strip_tac
  \\ irule secrecy_non_interference
  \\ fs [index_write_wl_prog]
QED
