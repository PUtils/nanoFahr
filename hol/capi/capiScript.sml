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
Ancestors a64Cake apiCompile machine a64Run a64Mem
Libs wordsLib a64ChainLib

(* ---- Entry addresses, derived from the compiled symbol table ---- *)

(* api_syms : (mlstring # num # num) list, each (name, byte position, length).
   The export sits at `position` bytes into the compiled image; an entry's
   machine address is the image base plus that position. Derived, not
   hardcoded: a recompile that moves an export moves its address with it. *)
Definition api_entry_def:
  api_entry nm = THE (ALOOKUP (MAP (\ (n,p,l). (n,p)) api_syms) nm)
End

(* ---- The per-entry from-C theorems (cb entries) ---- *)

(* Two points about cake_enter_ok are settled only when it is discharged (milestone 7,
   docs/design/hol4-call-from-c.md): a trivial cml_inv (\M. F) would satisfy it vacuously,
   so a discharge fixes a concrete cml_inv and establishes it at start-up; and the
   trampoline's 384-byte register-save area below cx_sp must lie apart from the control
   block, the instance memory and the CakeML heap, a layout fact the discharge carries. *)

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
   argument, the table pointer pt, in x1. base is instantiated with a region the
   call leaves unchanged — the compiled function region, as the other entries do —
   and ws its words; the dispatch table vm_prep rewrites at pt is writable memory
   kept apart from the VM state, not the base region (the conclusion keeps base
   unchanged, whereas vm_prep rewrites the table).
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
   hypothesis cake_sys_enter_ok; the system entry needs its own, so two in all.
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

(* ---- M4: composition — a sequence of DISTINCT C calls on one instance ----

   A typed binding calls a Fahr function by writing a fresh entry pc, fresh fuel and
   status Running into the control-block head (cx_k, cx_k + 8, cx_k + 16), then
   re-entering the run export; the next bound call overwrites the head again. This
   changes memory, so it is NOT covered by nf_pk_step_drives_run's memory-preserving
   re-entry. The composition below covers it. It rests on the SAME trusted hypothesis as
   nf_pk_run_from_c — cake_enter_ok at the run export, UNCHANGED — and three caller
   obligations in the lay_ok category, none a trusted hypothesis: lay_ok itself,
   inv_cb_apart (cml_inv does not read the 56-byte control block) and a reset-reentry
   capability (the caller writes only the head, then re-enters). The concrete cml_inv of
   the discharge satisfies inv_cb_apart because lay_ok keeps the control block apart from
   the code and heap. *)

(* The effect of one bound call: run to termination from the reset state — pc := e,
   fuel := f, status Running, the registers and the memory kept. *)
Definition call_run_def:
  call_run fo host p (e, f) s w =
    machine$run fo host (SUC f) p (s with <| pc := e; fuel := f; stat := Running |>) w
End

(* A sequence of bound calls, each resetting the head then running. *)
Definition seq_calls_def:
  (seq_calls fo host p [] s w = (s, w)) /\
  (seq_calls fo host p (ef :: rest) s w =
     seq_calls fo host p rest (FST (call_run fo host p ef s w)) (SND (call_run fo host p ef s w)))
End

(* Caller obligation: cml_inv does not depend on the 56-byte control block — the
   invariant form of lay_ok's `apart cx.cx_k 56 base`. The concrete cml_inv satisfies it. *)
Definition inv_cb_apart_def:
  inv_cb_apart cx cml_inv <=>
    !M M'. cml_inv M /\ (!z. ~in_rng cx.cx_k 56 z ==> M' z = M z) ==> cml_inv M'
End

(* The reset writes pc, fuel and status into the head and leaves the rest of the block,
   the registers at cx_r and the memory at cx_m as they were: cb then holds at the reset
   state. Proved from lay_ok (cx_r and cx_m are apart from the control block). *)
Theorem reset_cb[local]:
  cb sc cx p s M /\ lay_ok cx p base ws /\ e < dimword (:64) /\ f < dimword (:64) /\
  (!z. ~in_rng cx.cx_k 24 z ==> M' z = M z) /\
  mem_dword M' cx.cx_k = n2w e /\ mem_dword M' (cx.cx_k + 8w) = n2w f /\
  mem_dword M' (cx.cx_k + 16w) = sc Running ==>
  cb sc cx p (s with <| pc := e; fuel := f; stat := Running |>) M'
Proof
  strip_tac >>
  `!z. ~in_rng cx.cx_k 56 z ==> M' z = M z`
    by (rpt strip_tac >> first_x_assum irule >> fs [in_rng_def]) >>
  `apart cx.cx_r 128 cx.cx_k 56 /\ apart cx.cx_m p.mem_size cx.cx_k 56`
    by (fs [lay_ok_def] >> metis_tac [apart_def]) >>
  `!j. j < 16 ==> mem_dword M' (cx.cx_r + n2w (8 * j)) = mem_dword M (cx.cx_r + n2w (8 * j))`
    by (rpt strip_tac >> ex_tac dword_apart [`cx.cx_k`, `56`, `128`] >> fs []) >>
  `!j. j < p.mem_size ==> M' (cx.cx_m + n2w j) = M (cx.cx_m + n2w j)`
    by (rpt strip_tac >>
        `~in_rng cx.cx_k 56 (cx.cx_m + n2w j)`
          by (`in_rng cx.cx_m p.mem_size (cx.cx_m + n2w j)`
                by (irule in_rng_at >> fs [lay_ok_def]) >>
              metis_tac [apart_def]) >>
        metis_tac []) >>
  `!off. 24 <= off /\ off + 8 <= 56 ==>
         mem_dword M' (cx.cx_k + n2w off) = mem_dword M (cx.cx_k + n2w off)`
    by (rpt strip_tac >> ex_tac dword_after [`24`] >> fs []) >>
  first_assum (mp_tac o Q.SPEC `32`) >> first_assum (mp_tac o Q.SPEC `40`) >>
  first_x_assum (mp_tac o Q.SPEC `48`) >> simp_tac (srw_ss()) [] >> rpt strip_tac >>
  fs [cb_def]
QED

Theorem nf_pk_run_drives_calls:
  (* trusted hypothesis (gap A): the C-ABI re-entry bridge for the run export, UNCHANGED *)
  cake_enter_ok ext sc cx p base ws cml_inv entry (\s w. machine$run fo host (SUC s.fuel) p s w) /\
  (* caller obligations, each in the lay_ok category, none a trusted hypothesis *)
  lay_ok cx p base ws /\
  inv_cb_apart cx cml_inv /\
  (* the reset re-entry: the caller writes only the pc/fuel/status head, then re-enters *)
  (!mr sx e f.
     cb sc cx p sx mr.MEM /\ cml_inv mr.MEM /\ a64_ok mr /\ e < dimword (:64) /\ f < dimword (:64) ==>
     ?mt. (!v. RTC (sys ext) (mr, v) (mt, v)) /\ a64_ok mt /\ mt.PC = entry /\
          mt.REG 0w = cx.cx_k /\ mt.SP_EL0 = cx.cx_sp /\ aligned 2 (mt.REG 30w) /\ low (mt.REG 30w) /\
          mem_dword mt.MEM cx.cx_k = n2w e /\ mem_dword mt.MEM (cx.cx_k + 8w) = n2w f /\
          mem_dword mt.MEM (cx.cx_k + 16w) = sc Running /\
          (!z. ~in_rng cx.cx_k 24 z ==> mt.MEM z = mr.MEM z)) ==>
  !calls ms s (w : 'w).
    cb sc cx p s ms.MEM /\ cml_inv ms.MEM /\ a64_ok ms /\
    EVERY (\ (e,f). e < dimword (:64) /\ f < dimword (:64)) calls ==>
    ?ms'. RTC (sys ext) (ms, w) (ms', SND (seq_calls fo host p calls s w)) /\
          cb sc cx p (FST (seq_calls fo host p calls s w)) ms'.MEM /\ cml_inv ms'.MEM
Proof
  (* induct on the leading universal via its goal type (no quotation, so the
     tail quantifiers ms/s/w stay in the step hypothesis) *)
  strip_tac >> Induct
  >- (rpt strip_tac >> qexists_tac `ms` >>
      fs [seq_calls_def, relationTheory.RTC_REFL]) >>
  rpt strip_tac >>
  `?e f. h = (e, f)` by metis_tac [pairTheory.pair_CASES] >> gvs [] >>
  `e < dimword (:64) /\ f < dimword (:64)` by fs [] >>
  simp [seq_calls_def, call_run_def] >>
  (* reset re-entry at ms for this call's (e, f) *)
  qpat_x_assum `!mr sx e f. _ ==> _` (qspecl_then [`ms`, `s`, `e`, `f`] mp_tac) >>
  impl_tac >- fs [] >>
  disch_then (qx_choose_then `mt` strip_assume_tac) >>
  (* cb holds at the reset state (head-write preserves it), and cml_inv is apart *)
  `cb sc cx p (s with <| pc := e; fuel := f; stat := Running |>) mt.MEM`
    by (ex_tac reset_cb [`ms.MEM`, `base`, `ws`] >> asm_rewrite_tac []) >>
  `cml_inv mt.MEM`
    by (`!z. ~in_rng cx.cx_k 56 z ==> mt.MEM z = ms.MEM z`
          by (rpt strip_tac >> first_x_assum irule >> fs [in_rng_def]) >>
        qpat_x_assum `inv_cb_apart cx cml_inv`
          (strip_assume_tac o REWRITE_RULE [inv_cb_apart_def]) >>
        first_x_assum (qspecl_then [`ms.MEM`, `mt.MEM`] match_mp_tac) >>
        asm_rewrite_tac []) >>
  (* one C call, via cake_enter_ok at mt (the reset state is Running) *)
  qpat_x_assum `cake_enter_ok _ _ _ _ _ _ _ _ _`
    (mp_tac o SIMP_RULE std_ss [cake_enter_ok_def]) >>
  disch_then (qspecl_then
    [`mt`, `s with <| pc := e; fuel := f; stat := Running |>`, `w`] mp_tac) >>
  impl_tac >- fs [] >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >> gvs [] >>
  (* the step hypothesis on the rest, from ms1 at the post-call state *)
  qpat_x_assum `!ms s w. _ ==> _`
    (qspecl_then [`ms1`,
      `FST (machine$run fo host (SUC f) p (s with <| pc := e; fuel := f; stat := Running |>) w)`,
      `SND (machine$run fo host (SUC f) p (s with <| pc := e; fuel := f; stat := Running |>) w)`] mp_tac) >>
  impl_tac >- fs [] >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qpat_x_assum `!v. RTC (sys ext) (ms, v) _` (assume_tac o Q.SPEC `w`) >>
  qexists_tac `ms2` >> asm_rewrite_tac [] >>
  (* chain: (ms,w) ->* (mt,w) ->* (ms1, SND call) ->* (ms2, SND (seq_calls rest)) *)
  irule a64RunTheory.sys_trans >>
  qexists_tac `(ms1, SND (machine$run fo host (SUC f) p (s with <| pc := e; fuel := f; stat := Running |>) w))` >>
  conj_tac
  >- (irule a64RunTheory.sys_trans >> qexists_tac `(mt, w)` >> asm_rewrite_tac [])
  >- asm_rewrite_tac []
QED

(* ---- Gate: these from-C theorems carry only the on-load DISK_THM tag ----
   No cheat, no oracle, no axiom; cake_enter_ok and cake_sys_enter_ok are explicit
   hypotheses on the theorems, not tags. Identical filter to the compile/keystone
   gates. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("nf_pk_step_from_c", nf_pk_step_from_c),
           ("nf_pk_run_slow_from_c", nf_pk_run_slow_from_c),
           ("nf_pk_run_from_c", nf_pk_run_from_c),
           ("nf_pk_sys_run_from_c", nf_pk_sys_run_from_c),
           ("nf_pk_step_drives_run", nf_pk_step_drives_run),
           ("nf_pk_run_drives_calls", nf_pk_run_drives_calls)];
