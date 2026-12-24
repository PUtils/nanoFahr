(* The from-C theorems for the compiled nanoFahr C API (api.pnk).

   Each exported entry, when re-entered from C at its address in the compiled
   image, is assumed to realise its VM operation as a single call that respects
   the C-ABI: that assumption is cake_enter_ok (hol/tr/a64/a64CakeScript.sml),
   modelled on the backend's vm_call_ok. These theorems are CONDITIONAL on it —
   cake_enter_ok appears as an explicit hypothesis in every one, never as an
   axiom — and expose its conclusion per entry with that entry's concrete VM
   effect and its address derived from the compiled symbol table api_syms.

   The eff of each entry is the SAME machine-semantics function the backend and
   the Pancake proofs use (machine$step / machine$run): nf_pk_step = one step;
   nf_pk_run_slow and nf_pk_run = run to termination (the slow loop and the fast
   table-driven loop compute the identical run). The Pancake proofs
   (vm_step_correct, vm_run_implements_run, vm_prep_correct, vm_fast_correct) are
   EVIDENCE that the compiled source computes these effs; they do NOT discharge
   these theorems. The formal bridge from the re-entered compiled bytes to the
   source semantics is gap (A) in docs/design/hol4-call-from-c.md, discharged at
   milestone 7, not here.

   lay_ok is the caller's layout obligation (a64Run): the control block, the
   register save area, the instance memory, the stack and the function region
   (base, ws) are pairwise apart, so a call that writes its region — nf_pk_run's
   dispatch table, built by vm_prep — cannot corrupt the VM state the block holds.

   step and run are written machine$-qualified: apiCompile's CakeML ancestry also
   binds the name `step`, and the bare name no longer parses as application here.

   nf_pk_sys_run (over a system of instances, sys_rep) rests on a second,
   separately-stated hypothesis cake_sys_enter_ok; it is added alongside. *)

Theory capi
Ancestors a64Cake apiCompile machine
Libs wordsLib

(* ---- Entry addresses, derived from the compiled symbol table ---- *)

(* api_syms : (mlstring # num # num) list, each (name, byte position, length).
   The export sits at `position` bytes into the compiled image; an entry's
   machine address is the image base plus that position. Derived, not
   hardcoded: a recompile that moves an export moves its address with it. *)
Definition api_entry_def:
  api_entry nm = THE (ALOOKUP (MAP (\ (n,p,l). (n,p)) api_syms) nm)
End

(* ---- The per-entry from-C theorems (cb entries) ---- *)

(* nf_pk_step: a C call of the step export does one VM step on the control
   block, returning per the C-ABI. Conditional on cake_enter_ok at the step
   export address with eff = step.
   Evidence (not a discharge; gap A): vm_step_correct (hol/vm/vmStepAllScript.sml)
   — the compiled vm_step body computes one `step`. *)
Theorem nf_pk_step_from_c:
  cake_enter_ok ext sc cx p base ws cml_inv
    (code_base + n2w (api_entry (strlit "nf_pk_step"))) (machine$step fo host p) ==>
  !ms s (w : 'w).
    cb sc cx p s ms.MEM /\ s.stat = Running /\ cml_inv ms.MEM /\ a64_ok ms /\ lay_ok cx p base ws /\
    ms.PC = code_base + n2w (api_entry (strlit "nf_pk_step")) /\
    ms.REG 0w = cx.cx_k /\ ms.SP_EL0 = cx.cx_sp /\ aligned 2 (ms.REG 30w) /\ low (ms.REG 30w) ==>
    ?ms'. RTC (sys ext) (ms, w) (ms', SND (machine$step fo host p s w)) /\ a64_ok ms' /\ ms'.PC = ms.REG 30w /\
          ms'.SP_EL0 = ms.SP_EL0 /\ (!j. 19 <= j /\ j < 30 ==> ms'.REG (n2w j) = ms.REG (n2w j)) /\
          cb sc cx p (FST (machine$step fo host p s w)) ms'.MEM /\ cml_inv ms'.MEM /\
          !z. in_rng cx.cx_sp 96 z \/ in_rng base (4 * LENGTH ws) z ==> ms'.MEM z = ms.MEM z
Proof
  simp[cake_enter_ok_def] >> rpt strip_tac >>
  first_x_assum $ qspecl_then [`ms`, `s`, `w`] mp_tac >> simp[]
QED

(* nf_pk_run_slow: a C call of the slow-run export runs the VM to termination
   (run (SUC s.fuel)). Conditional on cake_enter_ok at that export with
   eff = run to termination.
   Evidence (not a discharge; gap A): vm_run_implements_run
   (hol/vm/vmStepAllScript.sml) — the compiled vm_run body computes
   run ieee_ops ffi_hosts (SUC s.fuel) p s. *)
Theorem nf_pk_run_slow_from_c:
  cake_enter_ok ext sc cx p base ws cml_inv
    (code_base + n2w (api_entry (strlit "nf_pk_run_slow")))
    (\s w. machine$run fo host (SUC s.fuel) p s w) ==>
  !ms s (w : 'w).
    cb sc cx p s ms.MEM /\ s.stat = Running /\ cml_inv ms.MEM /\ a64_ok ms /\ lay_ok cx p base ws /\
    ms.PC = code_base + n2w (api_entry (strlit "nf_pk_run_slow")) /\
    ms.REG 0w = cx.cx_k /\ ms.SP_EL0 = cx.cx_sp /\ aligned 2 (ms.REG 30w) /\ low (ms.REG 30w) ==>
    ?ms'. RTC (sys ext) (ms, w) (ms', SND (machine$run fo host (SUC s.fuel) p s w)) /\ a64_ok ms' /\
          ms'.PC = ms.REG 30w /\ ms'.SP_EL0 = ms.SP_EL0 /\
          (!j. 19 <= j /\ j < 30 ==> ms'.REG (n2w j) = ms.REG (n2w j)) /\
          cb sc cx p (FST (machine$run fo host (SUC s.fuel) p s w)) ms'.MEM /\ cml_inv ms'.MEM /\
          !z. in_rng cx.cx_sp 96 z \/ in_rng base (4 * LENGTH ws) z ==> ms'.MEM z = ms.MEM z
Proof
  simp[cake_enter_ok_def] >> rpt strip_tac >>
  first_x_assum $ qspecl_then [`ms`, `s`, `w`] mp_tac >> simp[]
QED

(* nf_pk_run: the fast table-driven run export, nf_pk_run(k, pt). Its body is
   `vm_prep(k, pt); vm_fast(k, pt)`: prep writes the dispatch table at pt, fast
   runs from it. Same VM effect as the slow run (run to termination); the fast
   path is an optimisation that computes the identical `run`. It takes a second
   argument, the table pointer pt, in x1, and the table it rewrites is the
   allowed-change region: the caller instantiates cake_enter_ok's base := pt and
   ws := the table words (16 bytes an instruction), so base + 4 * LENGTH ws is
   that table, and lay_ok keeps it apart from the VM state.
   Evidence (not a discharge; gap A): vm_prep_correct (hol/vm/fastPrepRunScript.sml)
   establishes `tbl pt`, and vm_fast_correct (hol/vm/fastVmScript.sml) — fast from
   that table — computes run fo ffi_hosts (SUC s.fuel) p s, the identical run. *)
Theorem nf_pk_run_from_c:
  cake_enter_ok ext sc cx p base ws cml_inv
    (code_base + n2w (api_entry (strlit "nf_pk_run")))
    (\s w. machine$run fo host (SUC s.fuel) p s w) ==>
  !ms s (w : 'w).
    cb sc cx p s ms.MEM /\ s.stat = Running /\ cml_inv ms.MEM /\ a64_ok ms /\ lay_ok cx p base ws /\
    ms.PC = code_base + n2w (api_entry (strlit "nf_pk_run")) /\
    ms.REG 0w = cx.cx_k /\ ms.REG 1w = pt /\ ms.SP_EL0 = cx.cx_sp /\ aligned 2 (ms.REG 30w) /\ low (ms.REG 30w) ==>
    ?ms'. RTC (sys ext) (ms, w) (ms', SND (machine$run fo host (SUC s.fuel) p s w)) /\ a64_ok ms' /\
          ms'.PC = ms.REG 30w /\ ms'.SP_EL0 = ms.SP_EL0 /\
          (!j. 19 <= j /\ j < 30 ==> ms'.REG (n2w j) = ms.REG (n2w j)) /\
          cb sc cx p (FST (machine$run fo host (SUC s.fuel) p s w)) ms'.MEM /\ cml_inv ms'.MEM /\
          !z. in_rng cx.cx_sp 96 z \/ in_rng base (4 * LENGTH ws) z ==> ms'.MEM z = ms.MEM z
Proof
  simp[cake_enter_ok_def] >> rpt strip_tac >>
  first_x_assum $ qspecl_then [`ms`, `s`, `w`] mp_tac >> simp[]
QED

(* ---- The system entry: nf_pk_sys_run ----

   nf_pk_sys_run(ks, n, sp, len) runs vm_sys_run over a SYSTEM of n VM instances,
   not a single control block, so it rests on a second, separately-stated
   hypothesis cake_sys_enter_ok (the owner's Option B: two explicit hypotheses).
   Its state representation is machine-level, mirroring the Pancake sys_rep but on
   the a64 memory (mem_dword), since sys_rep is over panSem word_lab memory. *)

(* The system in machine memory: the i-th instance's control-block pointer sits at
   ks + 8 i, and each instance is a control block cb. (sys_rep's machine analog.) *)
Definition sys_cb_def:
  sys_cb sc ks n cxf pf ss M <=>
    !i. i < n ==> mem_dword M (ks + (n2w i << 3)) = (cxf i).cx_k /\ cb sc (cxf i) (pf i) (ss i) M
End

(* The schedule in machine memory: len words at sp, instance indices. (sched_at's
   machine analog.) *)
Definition sched_cb_def:
  sched_cb M sp sched <=>
    !j. j < LENGTH sched ==> mem_dword M (sp + (n2w j << 3)) = n2w (EL j sched)
End

(* cake_sys_enter_ok: the C-ABI re-entry assumption for the system entry, modelled
   on cake_enter_ok but over sys_cb and eff = sys_run. Args: ks in x0, n in x1, the
   schedule pointer sp in x2, LENGTH sched in x3. Each instance is laid out apart
   (lay_ok) so the run of one cannot corrupt another or the VM state. *)
Definition cake_sys_enter_ok_def:
  cake_sys_enter_ok ext sc ks n cxf pf sched sp cx_sp base ws cml_inv entry eff <=>
    !ms ss (w : 'w).
      sys_cb sc ks n cxf pf ss ms.MEM /\ sched_cb ms.MEM sp sched /\ EVERY (\i. i < n) sched /\
      (!i. i < n ==> (ss i).stat = Running) /\
      cml_inv ms.MEM /\ a64_ok ms /\ ms.PC = entry /\
      ms.REG 0w = ks /\ ms.REG 1w = n2w n /\ ms.REG 2w = sp /\ ms.REG 3w = n2w (LENGTH sched) /\
      ms.SP_EL0 = cx_sp /\ aligned 2 (ms.REG 30w) /\ low (ms.REG 30w) ==>
      ?ms'. RTC (sys ext) (ms, w) (ms', SND (eff ss w)) /\ a64_ok ms' /\ ms'.PC = ms.REG 30w /\
            ms'.SP_EL0 = ms.SP_EL0 /\ (!j. 19 <= j /\ j < 30 ==> ms'.REG (n2w j) = ms.REG (n2w j)) /\
            sys_cb sc ks n cxf pf (FST (eff ss w)) ms'.MEM /\ cml_inv ms'.MEM /\
            !z. in_rng cx_sp 96 z \/ in_rng base (4 * LENGTH ws) z ==> ms'.MEM z = ms.MEM z
End

(* nf_pk_sys_run: a C call of the sys-run export runs the scheduled system to
   completion (sys_run over the schedule). Conditional on cake_sys_enter_ok.
   Evidence (not a discharge; gap A): vm_sys_run_correct (hol/vm/vmSysScript.sml)
   — the compiled vm_sys_run body computes sys_run ieee_ops ffi_hosts over sched. *)
Theorem nf_pk_sys_run_from_c:
  cake_sys_enter_ok ext sc ks n cxf pf sched sp cx_sp base ws cml_inv
    (code_base + n2w (api_entry (strlit "nf_pk_sys_run")))
    (\ss w. machine$sys_run fo host pf sched ss w) ==>
  !ms ss (w : 'w).
    sys_cb sc ks n cxf pf ss ms.MEM /\ sched_cb ms.MEM sp sched /\ EVERY (\i. i < n) sched /\
    (!i. i < n ==> (ss i).stat = Running) /\ (!i. i < n ==> lay_ok (cxf i) (pf i) base ws) /\
    cml_inv ms.MEM /\ a64_ok ms /\ ms.PC = code_base + n2w (api_entry (strlit "nf_pk_sys_run")) /\
    ms.REG 0w = ks /\ ms.REG 1w = n2w n /\ ms.REG 2w = sp /\ ms.REG 3w = n2w (LENGTH sched) /\
    ms.SP_EL0 = cx_sp /\ aligned 2 (ms.REG 30w) /\ low (ms.REG 30w) ==>
    ?ms'. RTC (sys ext) (ms, w) (ms', SND (machine$sys_run fo host pf sched ss w)) /\ a64_ok ms' /\
          ms'.PC = ms.REG 30w /\ ms'.SP_EL0 = ms.SP_EL0 /\
          (!j. 19 <= j /\ j < 30 ==> ms'.REG (n2w j) = ms.REG (n2w j)) /\
          sys_cb sc ks n cxf pf (FST (machine$sys_run fo host pf sched ss w)) ms'.MEM /\ cml_inv ms'.MEM /\
          !z. in_rng cx_sp 96 z \/ in_rng base (4 * LENGTH ws) z ==> ms'.MEM z = ms.MEM z
Proof
  simp[cake_sys_enter_ok_def] >> rpt strip_tac >>
  first_x_assum $ qspecl_then [`ms`, `ss`, `w`] mp_tac >> simp[]
QED

(* ---- M4: composition — repeated C step-calls realise `run` ----

   A C program drives the VM by calling nf_pk_step repeatedly. The machine does NOT
   run continuously across calls: between two calls the C caller runs its own code to
   re-establish the entry (PC = entry, x0 = cx_k, a fresh return address), which is
   arbitrary C we do not model. So the composition rests on a CALLER OBLIGATION, an
   explicit antecedent in the same category as lay_ok — NOT one of the two trusted
   hypotheses (cake_enter_ok, cake_sys_enter_ok). It is stated in the weakest benign
   form: from any post-call state that still represents a running VM state, the caller
   can reach an entry state for it by a MEMORY-PRESERVING path (register-only; so cb
   and cml_inv carry over). A caller that corrupts VM memory between calls falls
   outside the obligation and is owed no guarantee. Under it, cake_enter_ok composes:
   k calls realise run k, preserving cb + cml_inv throughout, FOR EVERY such caller. *)

(* A C-ABI entry state at `entry` representing the running VM state s (cml_inv carried
   separately, exactly as in cake_enter_ok's antecedent). *)
Definition enter_st_def:
  enter_st sc cx p entry s ms <=>
    cb sc cx p s ms.MEM /\ s.stat = Running /\ a64_ok ms /\ ms.PC = entry /\
    ms.REG 0w = cx.cx_k /\ ms.SP_EL0 = cx.cx_sp /\ aligned 2 (ms.REG 30w) /\ low (ms.REG 30w)
End

Theorem nf_pk_step_drives_run:
  (* trusted hypothesis (gap A): the C-ABI re-entry bridge for one call *)
  cake_enter_ok ext sc cx p base ws cml_inv entry (machine$step fo host p) /\
  (* caller obligation: the embedder re-enters by a memory-preserving path *)
  (!mr sx.
     cb sc cx p sx mr.MEM /\ cml_inv mr.MEM /\ a64_ok mr /\ sx.stat = Running ==>
     ?mt. (!v. RTC (sys ext) (mr, v) (mt, v)) /\ enter_st sc cx p entry sx mt /\
          mt.MEM = mr.MEM) ==>
  !k ms s (w : 'w).
    enter_st sc cx p entry s ms /\ cml_inv ms.MEM ==>
    ?ms'. RTC (sys ext) (ms, w) (ms', SND (machine$run fo host k p s w)) /\
          cb sc cx p (FST (machine$run fo host k p s w)) ms'.MEM /\ cml_inv ms'.MEM
Proof
  strip_tac >> Induct_on `k`
  >- (rpt strip_tac >> simp[run_def] >> qexists_tac `ms` >>
      fs[enter_st_def] >> simp[relationTheory.RTC_REFL]) >>
  rpt strip_tac >> simp[run_def] >>
  `?s1 w1. machine$step fo host p s w = (s1, w1)` by metis_tac[pairTheory.pair_CASES] >>
  gvs[] >>
  (* one C call, via cake_enter_ok *)
  qpat_x_assum `cake_enter_ok _ _ _ _ _ _ _ _ _`
    (mp_tac o SIMP_RULE std_ss [cake_enter_ok_def]) >>
  disch_then (qspecl_then [`ms`, `s`, `w`] mp_tac) >>
  impl_tac >- fs[enter_st_def] >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >> gvs[] >>
  (* ms1: RTC (ms,w)(ms1,w1), cb s1 ms1.MEM, cml_inv ms1.MEM, a64_ok ms1 *)
  reverse (Cases_on `s1.stat = Running`)
  >- (`machine$run fo host k p s1 w1 = (s1, w1)` by metis_tac[theoremsTheory.run_stopped] >>
      qexists_tac `ms1` >> gvs[]) >>
  (* caller obligation: re-enter at ms1, s1 *)
  qpat_x_assum `!mr sx. cb _ _ _ _ _ /\ _ ==> _`
    (qspecl_then [`ms1`, `s1`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `mt` strip_assume_tac) >>
  qpat_x_assum `!v. RTC (sys ext) (ms1,v) _` (assume_tac o Q.SPEC `w1`) >>
  (* IH at mt, s1, w1 *)
  qpat_x_assum `!ms s w. enter_st _ _ _ _ _ _ /\ _ ==> _`
    (qspecl_then [`mt`, `s1`, `w1`] mp_tac) >>
  impl_tac >- fs[] >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >> asm_rewrite_tac[] >>
  (* chain: (ms,w) ->* (ms1,w1) ->* (mt,w1) ->* (ms2, SND (run k p s1 w1)) *)
  irule a64RunTheory.sys_trans >> qexists_tac `(mt, w1)` >> conj_tac
  >- (irule a64RunTheory.sys_trans >> qexists_tac `(ms1, w1)` >> asm_rewrite_tac[])
  >- asm_rewrite_tac[]
QED

(* ---- Gate: these from-C theorems carry only the on-load DISK_THM tag ----
   No cheat, no oracle, no axiom beyond cake_enter_ok, which is an explicit
   hypothesis above (so it does not appear as a tag). Identical filter to the
   compile/keystone gates. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("nf_pk_step_from_c", nf_pk_step_from_c),
           ("nf_pk_run_slow_from_c", nf_pk_run_slow_from_c),
           ("nf_pk_run_from_c", nf_pk_run_from_c),
           ("nf_pk_sys_run_from_c", nf_pk_sys_run_from_c),
           ("nf_pk_step_drives_run", nf_pk_step_drives_run)];
