(* Stage 7 of docs/design/homomorphic.md, the frc front-end: the compiler passes that turn a protected region into a well-labelled,
   oblivious NTL program the proved secrecy checker (wl_prog, fheObliviousMemScript) accepts, so secrecy_non_interference applies to
   real frc output.

   This theory delivers the first scope of decision 3 (secret constants in public code) and decision 6 (if-conversion to the sel
   instruction), end to end:

   A protected straight-line region is a list of three-address statements over registers:
     GConst d v       d := v            a secret immediate (decision 3: a secret constant in otherwise public code)
     GOp f d b c      d := alu f b c    an ALU op on secret data
     GIf  d cnd t e   d := if cnd <> 0w then t else e
                                        the if-converted form of a branch whose condition is secret (decision 6): the two arms become
                                        the then/else operands of one data select, no control depends on the secret.

   compile lowers each statement to exactly one NTL operation -- GConst to NSetReg, GOp to NAlu, GIf to NSel -- the sel instruction the
   ISA gained for this purpose. NSel is the operand-for-operand match of the FHE GSelect gate (fheLower's lower_sel_correct), so the
   if-converted code lowers to one encrypted select.

   What is proved:

   compile_correct: the compiled op list, run on the machine's own NTL semantics (nops_eval), updates exactly the registers denote says
   and nothing else -- it never stops (no fuel charge, bounds check, zero check or host in the region). This is the semantics tie: in
   particular a GIf writes if-cnd-then-else, so if-conversion computes what the branch would.

   compile_wl: when every register the region touches is labelled secret, every emitted operation is well-labelled (wl_nop). A write to a
   secret register has no public-flow obligation, so the region is well-labelled by construction.

   region_wl_prog: the region as a single NTL block (with a plain goto exit) is a well-labelled program (wl_prog).

   region_non_interference: therefore the already-proved secrecy_non_interference applies -- two states that differ only in secret
   registers and memory run the region to states still differing only there, and make the same memory-access trace. The secrets reach
   neither the control performed nor the addresses touched.

   The secrecy labelling sec : num -> bool this consumes is frc's certificate for the region (decision 5, the `secret` qualifier): the
   set of registers holding secret values, emitted alongside the bytecode. The surface syntax (`crypt { ... }`, `secret u64`) is the
   project's call and sits above this; what is fixed here is the certificate the checker verifies and the lowering it verifies against.

   Not yet here (later scopes of stage 7, see the design's Decisions and loop-bound rows): oblivious loops to a proved `decreases`
   bound with a secret done-flag, and range-bounded secret indexing (a scan over the public address range the index's proved range can
   reach). Both reduce to a straight-line secret region guarded by public control, which this fragment already admits. *)

Theory fheIfConv
Ancestors
  fheObliviousMem ntl machine words list arithmetic
Libs
  wordsLib

(* ---- The protected-region source (three-address, operands in registers) ---- *)

Datatype:
  gstmt = GConst num word64              (* d := v           : a secret immediate *)
        | GOp alu num num num            (* d := alu f b c   : an ALU op on secret data *)
        | GIf num num num num            (* d := if cnd <> 0w then t else e : the if-converted secret branch *)
End

(* ---- The if-conversion / secret-constant pass: one statement, one NTL operation ---- *)

Definition cstmt_def:
  cstmt (GConst d v)   = NSetReg d v /\
  cstmt (GOp f d b c)  = NAlu f d b c /\
  cstmt (GIf d cnd t e) = NSel d cnd t e
End

Definition compile_def:
  compile rgn = MAP cstmt rgn
End

(* The registers a statement reads or writes; the pass labels all of them secret in the certificate. *)
Definition regs_of_def:
  regs_of (GConst d v)   = {d} /\
  regs_of (GOp f d b c)  = {d; b; c} /\
  regs_of (GIf d cnd t e) = {d; cnd; t; e}
End

Definition region_secret_def:
  region_secret sec rgn = (!st. MEM st rgn ==> !r. r IN regs_of st ==> sec r)
End

(* ---- Semantics: the pure register update the region performs ---- *)

Definition denote_def:
  denote [] r = r /\
  denote (GConst d v :: p) r = denote p (set_reg r d v) /\
  denote (GOp f d b c :: p) r = denote p (set_reg r d (alu_eval f (r b) (r c))) /\
  denote (GIf d cnd t e :: p) r = denote p (set_reg r d (if r cnd <> 0w then r t else r e))
End

(* The compiled region runs without stopping and updates exactly the registers denote says, leaving pc, fuel, status, memory and the
   world untouched. The GIf case gives the if-conversion semantics: the destination gets the then- or else-register per the condition,
   which is what the branch it replaces would compute. *)
Theorem compile_correct:
  !rgn (s:state) (w:'w).
    nops_eval fo host p (compile rgn) s w =
      (INL (s with regs := denote rgn s.regs), w)
Proof
  Induct
  >- simp [compile_def, nops_eval_def, denote_def, state_component_equality]
  \\ Cases \\ gen_tac \\ gen_tac
  \\ simp [compile_def, cstmt_def, nops_eval_def, nop_eval_def, set_r_def, denote_def]
  \\ simp [GSYM compile_def]
QED

(* The destination of the compiled region, in the common single-assignment use: denote composes the set_reg updates in order. A small
   corollary making the result state explicit. *)
Theorem compile_run_state:
  nops_eval fo host p (compile rgn) s w = (INL (s with regs := denote rgn s.regs), w)
Proof
  simp [compile_correct]
QED

(* ---- Well-labelledness: a region of secret registers compiles to well-labelled operations ---- *)

Theorem cstmt_wl:
  (!r. r IN regs_of st ==> sec r) ==> wl_nop sec (cstmt st)
Proof
  Cases_on ‘st’ \\ rw [cstmt_def, regs_of_def, wl_nop_def]
QED

Theorem compile_wl:
  region_secret sec rgn ==> EVERY (wl_nop sec) (compile rgn)
Proof
  simp [compile_def, EVERY_MEM, MEM_MAP] \\ rpt strip_tac \\ gvs []
  \\ irule cstmt_wl \\ rpt strip_tac
  \\ fs [region_secret_def] \\ res_tac
QED

(* ---- The region as a well-labelled NTL program ---- *)

(* The region placed as the single block at pc, falling through to join. *)
Definition region_blocks_def:
  region_blocks rgn pc join =
    (\i. if i = pc then SOME (compile rgn, XGoto join pc) else NONE)
End

Theorem region_wl_prog:
  region_secret sec rgn ==> wl_prog sec (region_blocks rgn pc join)
Proof
  rw [wl_prog_def, region_blocks_def]
  \\ rw [wl_block_def, wl_exit_def]
  \\ irule compile_wl \\ fs []
QED

(* ---- The payoff: secrecy non-interference for a frc-emitted region ---- *)

(* Because the region is a well-labelled program, the proved secrecy_non_interference applies verbatim: two states low-equivalent
   (equal on public control and public registers, free in the secret registers and in memory) run the region to low-equivalent states
   and make the same memory-access trace. The secret data -- the constants, the secret ALU results, the if-converted choice -- reaches
   neither the control the machine performs nor the addresses it touches. *)
Theorem region_non_interference:
  region_secret sec rgn ==>
  !n s1 w1 s2 w2.
    low sec s1 s2 ==>
    mem_trace fo host p (region_blocks rgn pc join) n s1 w1 =
      mem_trace fo host p (region_blocks rgn pc join) n s2 w2 /\
    low sec (FST (nrun fo host p (region_blocks rgn pc join) n s1 w1))
            (FST (nrun fo host p (region_blocks rgn pc join) n s2 w2))
Proof
  strip_tac \\ rpt gen_tac \\ strip_tac
  \\ irule secrecy_non_interference
  \\ fs [region_wl_prog]
QED
