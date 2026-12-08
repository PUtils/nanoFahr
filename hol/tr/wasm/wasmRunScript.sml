(* Backend W, NTL to WebAssembly (docs/design/translator-wasm.md): the function, its entry, its hand-over and its loop, and the run
   theorem.

   wasm_run_correct: invoking the function with the control block's address k, from a memory whose control block holds a machine
   state s, reaches the function's end, a configuration with no instructions left, whose memory's control block holds the state the
   machine stops in, run from s for s.fuel + 1 steps, and whose host state is the world that run leaves. It holds for any program,
   any fuel and any choice of blocks (cov). The steps are wasmCore's own, wnext. The one thing assumed is hf_ok: that the import,
   called with k, runs one machine step on the control block, as nf_pk_step does, and changes nothing else of memory that the
   function relies on (Inv). *)
Theory wasmRun
Ancestors
  machine ntl theorems wasmCore wasmStep wasmLower wasmCtx wasmIns wasmBlock list rich_list arithmetic words
Libs
  wordsLib

(* ---- The function ---- *)

Definition w_imports_def:
  w_imports = [<| params := [T_i32] ; results := [] |>]
End

(* Local 0 is the parameter, k; 1 to 25 are i64; 26, the register block's address, is i32. *)
Definition wfunc_def:
  wfunc nb cov p =
    <| ftype := <| params := [T_i32] ; results := [] |> ;
       flocals := REPLICATE 25 T_i64 ++ [T_i32] ;
       fbody := reload_code ++ status_code 0 ++ [Loop BNone (lbody nb cov p)] |>
End

(* ---- The control block and the layout ---- *)

(* The control block at wk holds the state s: its pc, fuel, status (by sc) and halt value, the addresses of the register block and
   the instance's memory, and the memory's size; the register block at wr holds the registers, and the instance's memory at wm its
   bytes. *)
Definition cb_def:
  cb sc cx (p : prog) (s : state) (m : word8 list) <=>
    mem_d m cx.wk = n2w s.pc /\ mem_d m (cx.wk + 8) = n2w s.fuel /\ mem_d m (cx.wk + 16) = sc s.stat /\
    (!v. s.stat = Halted v ==> mem_d m (cx.wk + 24) = v) /\
    mem_d m (cx.wk + 32) = n2w cx.wr /\ mem_d m (cx.wk + 40) = n2w cx.wm /\ mem_d m (cx.wk + 48) = n2w p.mem_size /\
    (!j. j < 16 ==> mem_d m (cx.wr + 8 * j) = s.regs j) /\
    (!j. j < p.mem_size ==> EL (cx.wm + j) m = s.mem j) /\
    s.pc < 2 ** 64 /\ s.fuel < 2 ** 64
End

(* What of it stays put while the function runs blocks: the rest of the state is in locals then. *)
Definition ctl_def:
  ctl sc cx (p : prog) m <=>
    mem_d m (cx.wk + 16) = sc Running /\ mem_d m (cx.wk + 32) = n2w cx.wr /\ mem_d m (cx.wk + 40) = n2w cx.wm /\
    mem_d m (cx.wk + 48) = n2w p.mem_size
End

(* All three inside the linear memory, which has at most 2^32 bytes, and apart. *)
Definition lay_ok_def:
  lay_ok cx (p : prog) L <=>
    cx.wk + 56 <= L /\ cx.wr + 128 <= L /\ cx.wm + p.mem_size <= L /\ L <= 2 ** 32 /\
    apart cx.wk 56 cx.wr 128 /\ apart cx.wk 56 cx.wm p.mem_size /\ apart cx.wr 128 cx.wm p.mem_size
End

(* What the function writes: the pc and fuel, the registers and the instance's memory. Inv is whatever else the hand-over needs of
   memory, and it holds of any memory that differs only there. *)
Definition own_def:
  own cx (p : prog) z <=> in_rng cx.wk 16 z \/ in_rng cx.wr 128 z \/ in_rng cx.wm p.mem_size z
End

Definition inv_ok_def:
  inv_ok cx p Inv <=>
    !m m'. Inv m /\ LENGTH m' = LENGTH m /\ (!z. z < LENGTH m /\ ~own cx p z ==> EL z m' = EL z m) ==> Inv m'
End

(* The import: called with k, on a memory whose control block holds a running state, it returns with the control block holding the
   state one machine step leaves, and the host's state the world that step leaves; the memory keeps its length and Inv. *)
Definition hf_ok_def:
  hf_ok sc fo host cx p Inv (hf : 'w hostfn) <=>
    !m s (w : 'w).
      cb sc cx p s m /\ s.stat = Running /\ Inv m /\ lay_ok cx p (LENGTH m) ==>
      ?m'. hf 0 [I32 (n2w cx.wk)] m w = SOME (m', SND (step fo host p s w), SOME []) /\ LENGTH m' = LENGTH m /\
           cb sc cx p (FST (step fo host p s w)) m' /\ Inv m'
End

val run_ss = [rrun_bind, rstep_def, red_def, step_instr_def, binop_def, ibinop_def, relop_def, irelop_def, cvt_def, extend_def,
              eqz_def, b32_def, LET_THM, l_pc_def, l_fuel_def, l_base_def, l_rb_def, l_t0_def, l_t1_def, lreg_def, w_imports_def];

(* ---- The machine's run ---- *)

Theorem run_add:
  !m n s w. run fo host (m + n) p s w = let (s', w') = run fo host m p s w in run fo host n p s' w'
Proof
  Induct >> simp [run_def, arithmeticTheory.ADD_CLAUSES] >> rpt gen_tac >> pairarg_tac >> simp []
QED

Theorem run_1r[local]:
  run fo host 1 p s w = step fo host p s w
Proof
  rewrite_tac [arithmeticTheory.ONE, run_def] >> Cases_on `step fo host p s w` >> simp [run_def]
QED

Theorem run_long:
  s.fuel < n ==> run fo host n p s w = run fo host (SUC s.fuel) p s w
Proof
  strip_tac >> `?d. n = SUC s.fuel + d` by (qexists_tac `n - SUC s.fuel` >> decide_tac) >> asm_rewrite_tac [run_add] >>
  Cases_on `run fo host (SUC s.fuel) p s w` >> simp [] >>
  `q.stat <> Running` by metis_tac [termination, pairTheory.FST] >> simp [run_stopped]
QED

Theorem run_fuel[local]:
  !j s w s' w'. run fo host j p s w = (s', w') /\ s'.stat = Running ==> s'.fuel + j <= s.fuel
Proof
  Induct >> rw [run_def] >> pairarg_tac >> fs [] >>
  `s.stat = Running` by (CCONTR_TAC >> fs [step_stopped] >> gvs [run_stopped]) >>
  `s''.stat = Running` by (CCONTR_TAC >> fs [run_stopped] >> gvs []) >>
  res_tac >>
  `0 < step_cost p s.pc` by (rw [step_cost_def] >> CASE_TAC >> simp [cost_def, opcode_cost_def]) >>
  `step_cost p s.pc <= s.fuel` by (CCONTR_TAC >> fs [step_def, arithmeticTheory.NOT_LESS_EQUAL] >> gvs []) >>
  `s''.fuel = s.fuel - step_cost p s.pc` by metis_tac [fuel_decreases, pairTheory.FST] >> decide_tac
QED

(* ---- Memory ---- *)

Theorem n2w_lt32[local]:
  x < 2 ** 32 ==> w2n (n2w x : word32) = x
Proof
  simp []
QED

(* The registers to the register block, three steps each. *)
Theorem put_regs_run:
  !js c. EVERY (\j. j < 16) js /\ EL l_rb c.locals = I32 (n2w wr) /\ wr + 128 <= LENGTH c.mem /\ wr < 2 ** 32 /\
         l_rb < LENGTH c.locals /\ (!j. j < 16 ==> lreg j < LENGTH c.locals /\ EL (lreg j) c.locals = I64 (v j)) ==>
    ?m'. rrun imports hf (3 * LENGTH js) (c, put_regs js ++ rest) = SOME (c with mem := m', rest) /\
         LENGTH m' = LENGTH c.mem /\ (!j. MEM j js ==> mem_d m' (wr + 8 * j) = v j) /\
         (!z. z < LENGTH c.mem /\ ~(?j. MEM j js /\ in_rng (wr + 8 * j) 8 z) ==> EL z m' = EL z c.mem)
Proof
  Induct >- simp [put_regs_def, rrun_def, cfg_component_equality] >>
  rpt strip_tac >> fs [] >>
  qabbrev_tac `c1 = c with mem := write_mem (wr + 8 * h) (le_bytes 8 (w2n (v h))) c.mem` >>
  `wr + 8 * h + 8 <= LENGTH c.mem` by decide_tac >>
  `LENGTH c1.mem = LENGTH c.mem` by simp [Abbr `c1`, write_len, le_bytes_len] >>
  `rrun imports hf 3 (c, put_regs (h :: js) ++ rest) = SOME (c1, put_regs js ++ rest)`
    by (`EL (lreg h) c.locals = I64 (v h) /\ lreg h < LENGTH c.locals` by metis_tac [] >>
        fs [put_regs_def, l_rb_def, lreg_def] >> simp (Abbr `c1` :: run_ss) >> fs [val_type_def, tbytes_def, val_num_def]) >>
  first_x_assum (qspec_then `c1` mp_tac) >> impl_tac >- simp [Abbr `c1`] >> strip_tac >>
  qexists_tac `m'` >> rpt conj_tac
  >- (`3 * SUC (LENGTH js) = 3 + 3 * LENGTH js` by decide_tac >> pop_assum SUBST1_TAC >>
      `c1 with mem := m' = c with mem := m'` by simp [Abbr `c1`] >>
      mp_tac (Q.INST [`m` |-> `3`, `n` |-> `3 * LENGTH (js : num list)`, `x` |-> `(c, put_regs (h :: js) ++ rest)`,
                      `y` |-> `(c1, put_regs js ++ rest)`, `z` |-> `(c with mem := m', rest)`] rrun_seq) >>
      impl_tac >- fs [] >> simp [])
  >- fs []
  >- (rpt strip_tac >> fs [] >> rpt BasicProvers.VAR_EQ_TAC >> Cases_on `MEM h js` >- fs [] >>
      `mem_d m' (8 * h + wr) = mem_d c1.mem (8 * h + wr)`
        by (irule mem_d_cong >> fs [] >> rpt strip_tac >> first_x_assum irule >> reverse conj_tac >- fs [] >>
            qx_gen_tac `i` >> Cases_on `MEM i js` >> simp [in_rng_def] >> `i <> h` by metis_tac [] >> decide_tac) >>
      fs [Abbr `c1`, mem_d_write])
  >> rpt strip_tac >>
  `EL z m' = EL z c1.mem` by (first_x_assum irule >> fs [] >> metis_tac []) >>
  `~in_rng (8 * h + wr) 8 z` by metis_tac [] >>
  fs [Abbr `c1`, el_write, le_bytes_len, in_rng_def]
QED

(* The registers from the register block, three steps each. *)
Theorem get_regs_run:
  !js c. EVERY (\j. j < 16) js /\ EL l_rb c.locals = I32 (n2w wr) /\ wr + 128 <= LENGTH c.mem /\ wr < 2 ** 32 /\
         LENGTH c.locals = 27 ==>
    ?ls. rrun imports hf (3 * LENGTH js) (c, get_regs js ++ rest) = SOME (c with locals := ls, rest) /\ LENGTH ls = 27 /\
         (!j. MEM j js ==> EL (lreg j) ls = I64 (mem_d c.mem (wr + 8 * j))) /\
         (!x. (!j. MEM j js ==> x <> lreg j) ==> EL x ls = EL x c.locals)
Proof
  Induct >- simp [get_regs_def, rrun_def, cfg_component_equality] >>
  rpt strip_tac >> fs [] >>
  qabbrev_tac `c1 = c with locals := LUPDATE (I64 (mem_d c.mem (wr + 8 * h))) (lreg h) c.locals` >>
  `wr + 8 * h + 8 <= LENGTH c.mem` by decide_tac >>
  `rrun imports hf 3 (c, get_regs (h :: js) ++ rest) = SOME (c1, get_regs js ++ rest)`
    by (fs [get_regs_def, l_rb_def, lreg_def] >> simp (Abbr `c1` :: lreg_def :: load_val_def :: tbytes_def :: mem_d_def :: run_ss)) >>
  first_x_assum (qspec_then `c1` mp_tac) >> impl_tac >- fs [Abbr `c1`, EL_LUPDATE, l_rb_def, lreg_def] >> strip_tac >>
  qexists_tac `ls` >> rpt conj_tac
  >- (`3 * SUC (LENGTH js) = 3 + 3 * LENGTH js` by decide_tac >> pop_assum SUBST1_TAC >>
      irule rrun_seq >> qexists_tac `(c1, get_regs js ++ rest)` >> simp [] >> fs [Abbr `c1`])
  >- simp []
  >- (qx_gen_tac `i` >> Cases_on `MEM i js`
      >- (strip_tac >> fs [Abbr `c1`])
      >> strip_tac >> fs [] >> rpt BasicProvers.VAR_EQ_TAC >>
      qpat_x_assum `!x. _ ==> EL x ls = _` (qspec_then `lreg h` mp_tac) >> impl_tac >- (simp [lreg_def] >> metis_tac []) >>
      simp [Abbr `c1`, EL_LUPDATE, lreg_def])
  >> rpt strip_tac >> `EL x ls = EL x c1.locals` by (first_x_assum irule >> metis_tac []) >>
  `x <> lreg h` by metis_tac [] >> simp [Abbr `c1`, EL_LUPDATE]
QED

(* ---- The hand-over's code ---- *)

(* The registers, the pc and the fuel to the control block: 54 steps. *)
Theorem save_run:
  wrel cx p s c /\ EL l_pc c.locals = I64 (n2w s.pc) /\ lay_ok cx p (LENGTH c.mem) ==>
  ?m'. rrun imports hf 54 (c, save_code ++ rest) = SOME (c with mem := m', rest) /\ LENGTH m' = LENGTH c.mem /\
       mem_d m' cx.wk = n2w s.pc /\ mem_d m' (cx.wk + 8) = n2w s.fuel /\
       (!j. j < 16 ==> mem_d m' (cx.wr + 8 * j) = s.regs j) /\
       (!z. z < LENGTH c.mem /\ ~in_rng cx.wk 16 z /\ ~in_rng cx.wr 128 z ==> EL z m' = EL z c.mem)
Proof
  strip_tac >> fs [lay_ok_def] >> imp_res_tac wrel_len >>
  `EL l_rb c.locals = I32 (n2w cx.wr) /\ EL 0 c.locals = I32 (n2w cx.wk) /\ EL l_fuel c.locals = I64 (n2w s.fuel) /\
   LENGTH c.locals = 27 /\ !j. j < 16 ==> EL (lreg j) c.locals = I64 (s.regs j)` by fs [wrel_def, regs_rel_def] >>
  mp_tac (Q.INST [`wr` |-> `cx.wr`, `v` |-> `s.regs`,
                  `rest` |-> `[LocalGet 0; LocalGet l_pc; Store T_i64 0; LocalGet 0; LocalGet l_fuel; Store T_i64 8] ++ rest`]
                 (Q.SPECL [`GENLIST I 16`, `c`] put_regs_run)) >>
  impl_tac >- (simp [EVERY_GENLIST, l_rb_def, lreg_def] >> rpt strip_tac >> fs [lreg_def]) >>
  disch_then (qx_choose_then `m1` strip_assume_tac) >>
  qabbrev_tac `m2 = write_mem cx.wk (le_bytes 8 (w2n (n2w s.pc : word64))) m1` >>
  qabbrev_tac `m3 = write_mem (cx.wk + 8) (le_bytes 8 (w2n (n2w s.fuel : word64))) m2` >>
  `LENGTH m2 = LENGTH c.mem` by fs [Abbr `m2`, write_len, le_bytes_len] >>
  `LENGTH m3 = LENGTH c.mem`
    by (qunabbrev_tac `m3` >> `cx.wk + 8 + LENGTH (le_bytes 8 (w2n (n2w s.fuel : word64))) <= LENGTH m2` by fs [le_bytes_len] >>
        drule write_len >> fs []) >>
  `rrun imports hf 6 (c with mem := m1, [LocalGet 0; LocalGet l_pc; Store T_i64 0; LocalGet 0; LocalGet l_fuel; Store T_i64 8] ++ rest) =
   SOME (c with mem := m3, rest)`
    by (`cx.wk < 4294967296` by decide_tac >> fs [l_pc_def, l_fuel_def] >>
        asm_simp_tac (srw_ss() ++ numSimps.ARITH_ss) ([Abbr `m2`, Abbr `m3`, val_type_def, tbytes_def, val_num_def] @ run_ss)) >>
  qexists_tac `m3` >> rpt conj_tac
  >- (`54 = 3 * LENGTH (GENLIST I 16) + 6` by simp [] >> pop_assum SUBST1_TAC >>
      `save_code ++ rest = put_regs (GENLIST I 16) ++
                           ([LocalGet 0; LocalGet l_pc; Store T_i64 0; LocalGet 0; LocalGet l_fuel; Store T_i64 8] ++ rest)`
        by simp [save_code_def] >> pop_assum SUBST1_TAC >>
      mp_tac (Q.INST [`m` |-> `3 * LENGTH (GENLIST I 16)`, `n` |-> `6`,
                      `x` |-> `(c, put_regs (GENLIST I 16) ++
                                   ([LocalGet 0; LocalGet l_pc; Store T_i64 0; LocalGet 0; LocalGet l_fuel; Store T_i64 8] ++ rest))`,
                      `y` |-> `(c with mem := m1, [LocalGet 0; LocalGet l_pc; Store T_i64 0; LocalGet 0; LocalGet l_fuel; Store T_i64 8] ++ rest)`,
                      `z` |-> `(c with mem := m3, rest)`] rrun_seq) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp [])
  >- simp []
  >- (`mem_d m3 cx.wk = mem_d m2 cx.wk` by (irule mem_d_cong >> simp [Abbr `m3`, el_write, le_bytes_len]) >>
      simp [Abbr `m2`, mem_d_write])
  >- simp [Abbr `m3`, mem_d_write]
  >- (rpt strip_tac >> `mem_d m3 (cx.wr + 8 * j) = mem_d m1 (cx.wr + 8 * j)`
        by (irule mem_d_cong >> fs [Abbr `m3`, Abbr `m2`, el_write, le_bytes_len] >> rpt strip_tac >> rw [] >>
            fs [apart_def]) >>
      fs [MEM_GENLIST])
  >> rpt strip_tac >> simp [Abbr `m3`, Abbr `m2`, el_write, le_bytes_len] >> fs [in_rng_def] >>
  first_x_assum irule >> simp [MEM_GENLIST, in_rng_def] >> rpt strip_tac >> decide_tac
QED

(* The import, called with k. *)
Theorem call_run:
  EL 0 c.locals = I32 k /\ 0 < LENGTH c.locals /\ hf 0 [I32 k] c.mem c.host = SOME (m', h', SOME []) ==>
  rrun w_imports hf 3 (c, [LocalGet 0; Call 0] ++ rest) = SOME (c with <| mem := m' ; host := h' |>, rest)
Proof
  strip_tac >> simp run_ss
QED

Theorem w2w_lt32[local]:
  x < 2 ** 32 ==> n2w (w2n (n2w x : word64) MOD 2 ** 32) = (n2w x : word32)
Proof
  simp []
QED

Theorem lim_eq[local]:
  sz < 2 ** 64 /\ d < 2 ** 64 ==>
  (if w2n (n2w sz : word64) >= w2n (n2w d : word64) then n2w sz - n2w d else 0w : word64) = n2w (lim_val sz d)
Proof
  rw [lim_val_def] >> fs [n2w_sub]
QED

Theorem add_neg[local]:
  d <= sz /\ sz < 2 ** 64 /\ d < 2 ** 64 ==> (n2w sz : word64) + n2w (18446744073709551616 - d) = n2w (sz - d)
Proof
  rw [word_add_n2w] >> `sz + 18446744073709551616 - d = (sz - d) + 18446744073709551616` by decide_tac >>
  pop_assum SUBST1_TAC >> simp [ADD_MODULUS]
QED

Theorem neg_lits[local]:
  (-1w : word64) = n2w (18446744073709551616 - 1) /\ (0xFFFFFFFFFFFFFFFFw : word64) = n2w (18446744073709551616 - 1) /\
  (0xFFFFFFFFFFFFFFFDw : word64) = n2w (18446744073709551616 - 3) /\
  (0xFFFFFFFFFFFFFFF9w : word64) = n2w (18446744073709551616 - 7)
Proof
  simp []
QED

(* The control block and the registers into the locals: 82 steps. *)
Theorem reload_run:
  cb sc cx p s c.mem /\ lay_ok cx p (LENGTH c.mem) /\ LENGTH c.locals = 27 /\ EL 0 c.locals = I32 (n2w cx.wk) ==>
  ?ls. rrun imports hf 82 (c, reload_code ++ rest) = SOME (c with locals := ls, rest) /\
       wrel cx p s (c with locals := ls) /\ EL l_pc ls = I64 (n2w s.pc)
Proof
  strip_tac >> fs [lay_ok_def] >>
  `cx.wk < 2 ** 32 /\ cx.wr < 2 ** 32 /\ p.mem_size < 2 ** 64` by fs [] >>
  qabbrev_tac `R2 = [LocalGet 0; Load T_i64 0; LocalSet l_pc; LocalGet 0; Load T_i64 8; LocalSet l_fuel;
                     LocalGet 0; Load T_i64 40; LocalSet l_base; LocalGet 0; Load T_i64 48; LocalSet 22] ++
                    lim_code 1 23 ++ lim_code 3 24 ++ lim_code 7 25 ++ rest` >>
  `reload_code ++ rest = rb_code ++ (get_regs (GENLIST I 16) ++ R2)` by simp [reload_code_def, Abbr `R2`] >>
  pop_assum SUBST1_TAC >>
  qabbrev_tac `c1 = c with locals := LUPDATE (I32 (n2w cx.wr)) l_rb c.locals` >>
  `n2w (le_num (TAKE 8 (DROP (cx.wk + 32) c.mem))) = (n2w cx.wr : word64)` by fs [cb_def, mem_d_def] >>
  `rrun imports hf 4 (c, rb_code ++ (get_regs (GENLIST I 16) ++ R2)) = SOME (c1, get_regs (GENLIST I 16) ++ R2)`
    by (asm_simp_tac (srw_ss() ++ numSimps.ARITH_ss) ([rb_code_def, Abbr `c1`, load_val_def, tbytes_def] @ run_ss) >>
        simp [w2w_lt32]) >>
  mp_tac (Q.INST [`wr` |-> `cx.wr`, `rest` |-> `R2`] (Q.SPECL [`GENLIST I 16`, `c1`] get_regs_run)) >>
  impl_tac >- fs [Abbr `c1`, EVERY_GENLIST, EL_LUPDATE, l_rb_def] >>
  disch_then (qx_choose_then `ls2` strip_assume_tac) >>
  `c1.mem = c.mem /\ c1.host = c.host` by simp [Abbr `c1`] >>
  `EL 0 ls2 = I32 (n2w cx.wk)`
    by (qpat_x_assum `!x. _ ==> EL x ls2 = _` (qspec_then `0` mp_tac) >> simp [MEM_GENLIST, lreg_def] >>
        simp [Abbr `c1`, EL_LUPDATE, l_rb_def]) >>
  `!j. j < 16 ==> mem_d c.mem (cx.wr + 8 * j) = s.regs j` by fs [cb_def] >>
  `!j. j < 16 ==> EL (lreg j) ls2 = I64 (s.regs j)`
    by (rpt strip_tac >> `MEM j (GENLIST I 16)` by fs [MEM_GENLIST] >> metis_tac []) >>
  `n2w (le_num (TAKE 8 (DROP cx.wk c.mem))) = (n2w s.pc : word64) /\
   n2w (le_num (TAKE 8 (DROP (cx.wk + 8) c.mem))) = (n2w s.fuel : word64) /\
   n2w (le_num (TAKE 8 (DROP (cx.wk + 40) c.mem))) = (n2w cx.wm : word64) /\
   n2w (le_num (TAKE 8 (DROP (cx.wk + 48) c.mem))) = (n2w p.mem_size : word64)`
    by (qpat_x_assum `cb _ _ _ _ _` mp_tac >> rewrite_tac [cb_def, mem_d_def] >> strip_tac >> asm_rewrite_tac []) >>
  `rrun imports hf 82 (c, rb_code ++ (get_regs (GENLIST I 16) ++ R2)) = rrun imports hf 30 (c1 with locals := ls2, R2)`
    by (`82 = 4 + (3 * LENGTH (GENLIST I 16) + 30)` by simp [] >> pop_assum SUBST1_TAC >>
        qpat_x_assum `rrun _ _ 4 _ = _` (fn th => rewrite_tac [GEN_ALL (MATCH_MP (SPEC_ALL rrun_add) th)]) >>
        qpat_x_assum `rrun _ _ (3 * _) _ = _` (fn th => rewrite_tac [GEN_ALL (MATCH_MP (SPEC_ALL rrun_add) th)])) >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `Abbrev (c1 = _)` (fn th => fs [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
  asm_simp_tac (srw_ss() ++ numSimps.ARITH_ss)
    ([Abbr `R2`, lim_code_def, load_val_def, tbytes_def, cfg_component_equality, EL_LUPDATE] @ run_ss) >>
  rpt (qpat_x_assum `n2w (le_num _) = _` (fn th => rewrite_tac [th])) >>
  qpat_x_assum `cb _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [cb_def]) >>
  qpat_x_assum `mem_d c.mem (cx.wk + 48) = _` (fn th => rewrite_tac [REWRITE_RULE [mem_d_def] th]) >>
  rewrite_tac [neg_lits] >>
  simp [wrel_def, regs_rel_def, EL_LUPDATE, lim_val_def, n_locals_def, l_fuel_def, l_base_def, l_rb_def, lreg_def] >>
  rw [] >> fs [lreg_def, GREATER_EQ] >>
  TRY (qpat_x_assum `(if _ then _ else _) = _` mp_tac >> rw [] >> NO_TAC) >>
  rewrite_tac [neg_lits] >> irule add_neg >> simp []
QED

(* The status: on if 0, else out by d labels. *)
Theorem status_run:
  EL 0 c.locals = I32 (n2w cx.wk) /\ 0 < LENGTH c.locals /\ cx.wk + 24 <= LENGTH c.mem /\ cx.wk < 2 ** 32 ==>
  rrun imports hf 4 (c, status_code d ++ rest) =
  SOME (c, if mem_d c.mem (cx.wk + 16) = 0w then rest else Br d :: rest)
Proof
  strip_tac >> `w2n (n2w cx.wk : word32) = cx.wk` by fs [] >>
  asm_simp_tac (srw_ss() ++ numSimps.ARITH_ss) ([status_code_def, load_val_def, tbytes_def, mem_d_def] @ run_ss) >>
  Cases_on `le_num (TAKE 8 (DROP (cx.wk + 16) c.mem)) MOD 18446744073709551616 = 0` >> fs []
QED

(* ---- The dispatch ---- *)

Theorem dispatch_run[local]:
  EL l_pc c.locals = I64 (n2w i) /\ i < 2 ** 64 /\ l_pc < LENGTH c.locals /\ nb < 2 ** 32 ==>
  rrun imports hf 6 (c, dispatch_code nb) = SOME (c, [Br (if i < nb then i else nb)])
Proof
  strip_tac >> fs [l_pc_def] >> asm_simp_tac (srw_ss() ++ numSimps.ARITH_ss) ([dispatch_code_def] @ run_ss) >>
  Cases_on `i < nb` >> simp [] >> `i < 2 ** 32` by decide_tac >> simp [EL_GENLIST]
QED

(* From the loop's head to block i's code, or to the hand-over for a pc that is no block's. *)
Theorem head_run:
  EL l_pc c.locals = I64 (n2w i) /\ i < 2 ** 64 /\ l_pc < LENGTH c.locals /\ nb < 2 ** 32 ==>
  RTC (rnext imports hf) (c, head_es nb cov p) (c, if i < nb then blk_es nb cov p i else hand_es nb cov p)
Proof
  strip_tac >> qabbrev_tac `cs = codes nb cov p` >> qabbrev_tac `lb = lbody nb cov p` >>
  `LENGTH cs = nb` by simp [Abbr `cs`, codes_len] >>
  qabbrev_tac `fs = MAP fr cs ++ fr hand_code :: outer lb` >>
  `RTC (rnext imports hf) (c, head_es nb cov p) (c, plug fs (dispatch_code nb))`
    by (rewrite_tac [head_es_def] >>
        `lbody nb cov p = lb /\ Block BNone (build (dispatch_code nb) cs) :: hand_code = lb`
          by simp [Abbr `lb`, Abbr `cs`, lbody_def] >>
        qpat_x_assum `lbody _ _ _ = _` (fn th => rewrite_tac [th]) >>
        irule rtc_rnext_step >> qexists_tac `(c, plug (fr hand_code :: outer lb) (build (dispatch_code nb) cs))` >> conj_tac
        >- simp [Abbr `fs`, rtc_build]
        >> mp_tac (Q.INST [`fs` |-> `outer lb`, `is` |-> `build (dispatch_code nb) cs`, `rest` |-> `hand_code`] rnext_block) >>
        asm_rewrite_tac []) >>
  irule rtc_rnext_trans >> goal_assum (first_assum o mp_then Any mp_tac) >>
  irule rtc_rnext_snoc >> qexists_tac `(c, plug fs [Br (if i < nb then i else nb)])` >> conj_tac
  >- (irule rtc_plug_pair >> irule rrun_rtc >> qexists_tac `6` >> irule dispatch_run >> simp []) >>
  `zeros fs` by simp [Abbr `fs`, zeros_def, EVERY_MAP, fr_def, outer_def] >>
  Cases_on `i < nb` >> asm_rewrite_tac []
  >- (mp_tac (Q.INST [`d` |-> `i`, `es` |-> `[Br i]`, `n` |-> `0`, `k` |-> `[]`, `r` |-> `EL i cs`] rnext_break) >>
      impl_tac >- simp [red_br, Abbr `fs`, EL_APPEND1, EL_MAP, fr_def] >>
      `DROP (SUC i) fs = bfs cs hand_code lb i` by simp [Abbr `fs`, bfs_def, DROP_APPEND1, MAP_DROP] >>
      simp [blk_es_def])
  >> mp_tac (Q.INST [`d` |-> `nb`, `es` |-> `[Br nb]`, `n` |-> `0`, `k` |-> `[]`, `r` |-> `hand_code`] rnext_break) >>
  impl_tac >- simp [red_br, Abbr `fs`, EL_APPEND2, fr_def] >>
  `DROP (SUC nb) fs = outer lb` by fs [Abbr `fs`, DROP_APPEND2, ADD1] >>
  simp [hand_es_def]
QED

(* ---- The hand-over ---- *)

Theorem cb_ctl:
  cb sc cx p s m /\ s.stat = Running ==> ctl sc cx p m
Proof
  rw [cb_def, ctl_def]
QED

(* The hand-over's code: one machine step by the import, then back to the loop's head while the machine runs, else out. *)
Theorem hand_correct:
  handp nb cov cx p s c es /\ c.host = w /\ ctl sc cx p c.mem /\ Inv c.mem /\ lay_ok cx p (LENGTH c.mem) /\
  inv_ok cx p Inv /\ hf_ok sc fo host cx p Inv hf /\ sc Running = 0w /\ (!st. st <> Running ==> sc st <> 0w) ==>
  ?c'. RTC (rnext w_imports hf) (c, es)
                                (c', if (FST (step fo host p s w)).stat = Running then head_es nb cov p else []) /\
       c'.host = SND (step fo host p s w) /\ LENGTH c'.mem = LENGTH c.mem /\ Inv c'.mem /\
       cb sc cx p (FST (step fo host p s w)) c'.mem /\
       ((FST (step fo host p s w)).stat = Running ==>
        wrel cx p (FST (step fo host p s w)) c' /\ EL l_pc c'.locals = I64 (n2w (FST (step fo host p s w)).pc))
Proof
  strip_tac >> fs [handp_def] >> rpt BasicProvers.VAR_EQ_TAC >>
  qabbrev_tac `R1 = [LocalGet 0; Call 0] ++ (reload_code ++ (status_code 1 ++ [Br 0]))` >>
  `hand_code = save_code ++ R1` by simp [hand_code_def, Abbr `R1`] >>
  mp_tac (Q.INST [`rest` |-> `R1`, `imports` |-> `w_imports`] save_run) >> impl_tac >- simp [] >>
  disch_then (qx_choose_then `m1` strip_assume_tac) >>
  `LENGTH c.locals = 27 /\ EL 0 c.locals = I32 (n2w cx.wk) /\ s.fuel < 2 ** 64 /\
   !j. j < p.mem_size ==> EL (cx.wm + j) c.mem = s.mem j` by fs [wrel_def] >>
  `mem_d m1 (cx.wk + 16) = mem_d c.mem (cx.wk + 16) /\ mem_d m1 (cx.wk + 32) = mem_d c.mem (cx.wk + 32) /\
   mem_d m1 (cx.wk + 40) = mem_d c.mem (cx.wk + 40) /\ mem_d m1 (cx.wk + 48) = mem_d c.mem (cx.wk + 48)`
    by (rpt conj_tac >> irule mem_d_cong >> fs [lay_ok_def] >> rpt strip_tac >>
        qpat_x_assum `!z. _ ==> EL z m1 = _` irule >> fs [in_rng_def, apart_def]) >>
  `!j. j < p.mem_size ==> EL (cx.wm + j) m1 = s.mem j`
    by (rpt strip_tac >> `EL (cx.wm + j) m1 = EL (cx.wm + j) c.mem` suffices_by fs [] >>
        qpat_x_assum `!z. _ ==> EL z m1 = _` irule >> fs [in_rng_def, apart_def, lay_ok_def]) >>
  `cb sc cx p s m1` by (fs [cb_def, ctl_def] >> fs [] >> metis_tac []) >>
  `Inv m1`
    by (qpat_x_assum `inv_ok _ _ _` (fn th => irule (REWRITE_RULE [inv_ok_def] th)) >> qexists_tac `c.mem` >>
        rw [own_def] >> qpat_x_assum `!z. _ ==> EL z m1 = _` irule >> fs []) >>
  qpat_x_assum `hf_ok _ _ _ _ _ _ _` (mp_tac o REWRITE_RULE [hf_ok_def]) >>
  disch_then (qspecl_then [`m1`, `s`, `c.host`] mp_tac) >> impl_tac >- fs [] >>
  disch_then (qx_choose_then `m2` strip_assume_tac) >>
  Cases_on `step fo host p s c.host` >> rename1 `step fo host p s c.host = (s2, w2)` >> fs [] >>
  mp_tac (Q.INST [`imports` |-> `w_imports`, `rest` |-> `status_code 1 ++ [Br 0]`, `s` |-> `s2`,
                  `c` |-> `c with <| mem := m2 ; host := w2 |>`] reload_run) >>
  impl_tac >- fs [] >> disch_then (qx_choose_then `ls` strip_assume_tac) >>
  qabbrev_tac `c4 = (c with <| mem := m2 ; host := w2 |>) with locals := ls` >>
  `c4.locals = ls /\ c4.mem = m2 /\ c4.host = w2` by simp [Abbr `c4`] >>
  `EL 0 ls = I32 (n2w cx.wk) /\ LENGTH ls = 27` by (qpat_x_assum `wrel cx p s2 c4` mp_tac >> simp [wrel_def] >> rfs []) >>
  `mem_d m2 (cx.wk + 16) = sc s2.stat` by fs [cb_def] >>
  mp_tac (Q.INST [`imports` |-> `w_imports`, `rest` |-> `[Br 0]`, `d` |-> `1`, `c` |-> `c4`] status_run) >>
  impl_tac >- fs [lay_ok_def] >> strip_tac >>
  qabbrev_tac `X = if mem_d c4.mem (cx.wk + 16) = 0w then [Br 0] else [Br 1; Br 0]` >>
  `rrun w_imports hf (54 + (3 + (82 + 4))) (c, hand_code) = SOME (c4, X)`
    by (qpat_x_assum `_ = hand_code` (SUBST1_TAC o SYM) >> irule rrun_seq >> qexists_tac `(c with mem := m1, R1)` >> conj_tac
        >- first_assum ACCEPT_TAC >>
        qunabbrev_tac `R1` >> irule rrun_seq >> qexists_tac `(c with <| mem := m2 ; host := w2 |>, reload_code ++ (status_code 1 ++ [Br 0]))` >>
        conj_tac
        >- (mp_tac (Q.INST [`c` |-> `c with mem := m1`, `k` |-> `n2w cx.wk`, `m'` |-> `m2`, `h'` |-> `w2`,
                            `rest` |-> `reload_code ++ (status_code 1 ++ [Br 0])`] call_run) >>
            impl_tac >- fs [] >> simp [cfg_component_equality]) >>
        irule rrun_seq >> qexists_tac `(c4, status_code 1 ++ [Br 0])` >> conj_tac >- first_assum ACCEPT_TAC >>
        fs [Abbr `X`]) >>
  qabbrev_tac `lb = lbody nb cov p` >>
  `RTC (rnext w_imports hf) (c, hand_es nb cov p) (c4, plug (outer lb) X)`
    by (rewrite_tac [hand_es_def] >> fs [] >> irule rtc_plug_pair >> irule rrun_rtc >> metis_tac []) >>
  `zeros (outer lb)` by simp [zeros_def, outer_def] >>
  qexists_tac `c4` >> fs [] >>
  `X = if s2.stat = Running then [Br 0] else [Br 1; Br 0]`
    by (qunabbrev_tac `X` >> Cases_on `s2.stat = Running` >> fs [] >> metis_tac []) >>
  qpat_x_assum `RTC _ (c, hand_es _ _ _) _` mp_tac >> pop_assum SUBST1_TAC >> strip_tac >>
  Cases_on `s2.stat = Running` >> fs []
  >- (irule rtc_rnext_snoc >> qexists_tac `(c4, plug [(0, [], [])] [Loop BNone lb])` >> conj_tac
      >- (irule rtc_rnext_snoc >> qexists_tac `(c4, plug (outer lb) [Br 0])` >> conj_tac >- first_assum ACCEPT_TAC >>
          mp_tac (Q.INST [`d` |-> `0`, `fs` |-> `outer lb`, `es` |-> `[Br 0]`, `n` |-> `0`, `k` |-> `[Loop BNone lb]`,
                          `r` |-> `[]`, `c` |-> `c4`, `imports` |-> `w_imports`] rnext_break) >>
          impl_tac >- simp [red_br, outer_def] >> simp [outer_def]) >>
      mp_tac (Q.INST [`fs` |-> `[(0, [], [])]`, `is` |-> `lb`, `rest` |-> `[]`, `c` |-> `c4`, `imports` |-> `w_imports`]
                     rnext_loop) >>
      simp [head_es_def, outer_def, Abbr `lb`]) >>
  irule rtc_rnext_snoc >> qexists_tac `(c4, plug (outer lb) [Br 1; Br 0])` >> conj_tac >- first_assum ACCEPT_TAC >>
  mp_tac (Q.INST [`d` |-> `1`, `fs` |-> `outer lb`, `es` |-> `[Br 1; Br 0]`, `n` |-> `0`, `k` |-> `[]`,
                  `r` |-> `[]`, `c` |-> `c4`, `imports` |-> `w_imports`] rnext_break) >>
  impl_tac >- simp [red_br, outer_def] >> simp [outer_def, plug_def]
QED

(* ---- The loop ---- *)

(* From any pc's code to a hand-over: every block on the way runs at least one machine step, so it ends. *)
Theorem blocks_correct[local]:
  !f s (c:'a cfg) es. s.fuel = f /\ arrive nb cov cx p s c es /\ nb = p.code_len /\ nb < 2 ** 32 ==>
    ?j s' c' es'. RTC (rnext imports hf) (c, es) (c', es') /\ out cx p c c' /\ run fo (host:'a hosts) j p s (w:'a) = (s', w) /\
                  handp nb cov cx p s' c' es'
Proof
  completeInduct_on `f` >> rpt strip_tac >>
  `wrel cx p s c /\ s.stat = Running /\ s.pc < nb` by fs [arrive_def] >>
  `RTC (rnext imports hf) (c, es) (c, blk_es nb cov p s.pc)`
    by (qpat_x_assum `arrive _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [arrive_def])
        >- simp [relationTheory.RTC_REFL] >>
        mp_tac (Q.INST [`i` |-> `s.pc`] head_run) >> impl_tac >- (imp_res_tac wrel_len >> fs []) >> fs []) >>
  mp_tac block_correct >> impl_tac >- fs [] >>
  rewrite_tac [path_post_def] >> strip_tac
  >- (`s'.stat = Running` by fs [arrive_def] >> `s'.fuel + jn <= s.fuel` by metis_tac [run_fuel] >>
      first_x_assum (qspec_then `s'.fuel` mp_tac) >> impl_tac >- fs [] >>
      disch_then (qspecl_then [`s'`, `c'`, `es'`] mp_tac) >> impl_tac >- fs [] >> strip_tac >>
      qexistsl_tac [`jn + j`, `s''`, `c''`, `es''`] >> rpt conj_tac
      >- (mp_tac (Q.INST [`x` |-> `(c, es)`, `y` |-> `(c, blk_es nb cov p s.pc)`, `z` |-> `(c'', es'')`] rtc_rnext_trans) >>
          impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
                       mp_tac (Q.INST [`x` |-> `(c, blk_es nb cov p s.pc)`, `y` |-> `(c', es')`, `z` |-> `(c'', es'')`]
                                      rtc_rnext_trans) >>
                       impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp []) >> simp [])
      >- (mp_tac (Q.INST [`c1` |-> `c'`, `c2` |-> `c''`] out_trans) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
          simp [])
      >- (once_rewrite_tac [run_add] >> asm_simp_tac std_ss [LET_THM])
      >> first_assum ACCEPT_TAC)
  >> qexistsl_tac [`jn`, `s'`, `c'`, `es'`] >> asm_rewrite_tac [] >>
  mp_tac (Q.INST [`x` |-> `(c, es)`, `y` |-> `(c, blk_es nb cov p s.pc)`, `z` |-> `(c', es')`] rtc_rnext_trans) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp []
QED

(* What blocks keep. *)
Theorem out_keeps[local]:
  out cx p c c1 /\ ctl sc cx p c.mem /\ Inv c.mem /\ lay_ok cx p (LENGTH c.mem) /\ inv_ok cx p Inv ==>
  ctl sc cx p c1.mem /\ Inv c1.mem /\ lay_ok cx p (LENGTH c1.mem) /\ c1.host = c.host
Proof
  rw [out_def] >>
  `mem_d c1.mem (cx.wk + 16) = mem_d c.mem (cx.wk + 16) /\ mem_d c1.mem (cx.wk + 32) = mem_d c.mem (cx.wk + 32) /\
   mem_d c1.mem (cx.wk + 40) = mem_d c.mem (cx.wk + 40) /\ mem_d c1.mem (cx.wk + 48) = mem_d c.mem (cx.wk + 48)`
    by (rpt conj_tac >> irule mem_d_cong >> fs [lay_ok_def] >> rpt strip_tac >>
        qpat_x_assum `!x. _ ==> EL x c1.mem = _` irule >> fs [in_rng_def, apart_def]) >>
  rpt conj_tac
  >- fs [ctl_def]
  >- (qpat_x_assum `inv_ok _ _ _` (fn th => irule (REWRITE_RULE [inv_ok_def] th)) >> qexists_tac `c.mem` >>
      rw [own_def] >> qpat_x_assum `!x. _ ==> EL x c1.mem = _` irule >> fs [])
  >> fs []
QED

Theorem run_step3[local]:
  run fo host j p s w = (s1, w) /\ step fo host p s1 w = (s2, w2) /\ s.fuel < j + (1 + SUC s.fuel) ==>
  run fo host (SUC s.fuel) p s w = run fo host (SUC s.fuel) p s2 w2
Proof
  strip_tac >> `run fo host (SUC s.fuel) p s w = run fo host (j + (1 + SUC s.fuel)) p s w` by metis_tac [run_long] >>
  pop_assum SUBST1_TAC >> once_rewrite_tac [run_add] >> asm_simp_tac std_ss [LET_THM] >>
  once_rewrite_tac [run_add] >> asm_simp_tac std_ss [run_1r, LET_THM]
QED

(* From the loop's head to the function's end. *)
Theorem loop_correct:
  !f s c w. s.fuel = f /\ s.stat = Running /\ wrel cx p s c /\ EL l_pc c.locals = I64 (n2w s.pc) /\ s.pc < 2 ** 64 /\
            ctl sc cx p c.mem /\ Inv c.mem /\ lay_ok cx p (LENGTH c.mem) /\ c.host = w /\
            nb = p.code_len /\ nb < 2 ** 32 /\ inv_ok cx p Inv /\ hf_ok sc fo host cx p Inv hf /\
            sc Running = 0w /\ (!st. st <> Running ==> sc st <> 0w) ==>
    ?c'. RTC (rnext w_imports hf) (c, head_es nb cov p) (c', []) /\
         cb sc cx p (FST (run fo host (SUC s.fuel) p s w)) c'.mem /\ c'.host = SND (run fo host (SUC s.fuel) p s w) /\
         Inv c'.mem /\ LENGTH c'.mem = LENGTH c.mem
Proof
  completeInduct_on `f` >> rpt strip_tac >> qpat_x_assum `s.fuel = f` (SUBST_ALL_TAC o SYM) >>
  `?j s1 c1 es1. RTC (rnext w_imports hf) (c, head_es nb cov p) (c1, es1) /\ out cx p c c1 /\
                 run fo host j p s w = (s1, w) /\ handp nb cov cx p s1 c1 es1`
    by (Cases_on `s.pc < nb`
        >- (mp_tac (Q.INST [`imports` |-> `w_imports`] (Q.SPECL [`s.fuel`, `s`, `c`, `head_es nb cov p`] blocks_correct)) >>
            impl_tac >- fs [arrive_def] >> metis_tac []) >>
        qexistsl_tac [`0`, `s`, `c`, `hand_es nb cov p`] >> rpt conj_tac
        >- (mp_tac (Q.INST [`i` |-> `s.pc`, `imports` |-> `w_imports`] head_run) >>
            impl_tac >- (imp_res_tac wrel_len >> fs []) >> fs [])
        >- simp [out_refl]
        >- simp [run_def]
        >> fs [handp_def]) >>
  mp_tac (Q.INST [`c1` |-> `c1`] out_keeps) >> impl_tac >- fs [] >> strip_tac >>
  `s1.stat = Running` by fs [handp_def] >>
  `s1.fuel + j <= s.fuel` by metis_tac [run_fuel] >>
  mp_tac (Q.INST [`s` |-> `s1`, `c` |-> `c1`, `es` |-> `es1`] hand_correct) >> impl_tac >- fs [] >>
  Cases_on `step fo host p s1 w` >> rename1 `step fo host p s1 w = (s2, w2)` >> fs [] >> strip_tac >>
  `run fo host (SUC s.fuel) p s w = run fo host (SUC s.fuel) p s2 w2` by (mp_tac run_step3 >> impl_tac >- (rpt conj_tac >> fs []) >> simp []) >>
  pop_assum SUBST1_TAC >>
  reverse (Cases_on `s2.stat = Running`) >> fs []
  >- (`run fo host (SUC s.fuel) p s2 w2 = (s2, w2)` by simp [run_stopped] >> pop_assum SUBST1_TAC >>
      qexists_tac `c'` >> fs [] >> qpat_x_assum `nb = _` SUBST_ALL_TAC >> conj_tac
      >- (mp_tac (Q.INST [`x` |-> `(c, head_es p.code_len cov p)`, `y` |-> `(c1, es1)`, `z` |-> `(c', [])`,
                          `imports` |-> `w_imports`] rtc_rnext_trans) >>
          impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp []) >>
      fs [out_def]) >>
  `s2.fuel + 1 <= s1.fuel` by (mp_tac (Q.SPECL [`1`, `s1`, `w`, `s2`, `w2`] run_fuel) >> simp [run_1r]) >>
  `run fo host (SUC s.fuel) p s2 w2 = run fo host (SUC s2.fuel) p s2 w2` by (irule run_long >> decide_tac) >>
  pop_assum SUBST1_TAC >>
  first_x_assum (qspec_then `s2.fuel` mp_tac) >> impl_tac >- decide_tac >>
  disch_then (qspecl_then [`s2`, `c'`] mp_tac) >> impl_tac
  >- (fs [] >> rpt conj_tac >> TRY (fs [cb_def] >> NO_TAC) >> TRY (metis_tac [cb_ctl]) >> fs []) >>
  strip_tac >> qexists_tac `c''` >> rfs [] >> conj_tac
  >- (mp_tac (Q.INST [`x` |-> `(c, head_es p.code_len cov p)`, `y` |-> `(c', head_es p.code_len cov p)`,
                      `z` |-> `(c'', [])`, `imports` |-> `w_imports`] rtc_rnext_trans) >>
      impl_tac >- (conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                   mp_tac (Q.INST [`x` |-> `(c, head_es p.code_len cov p)`, `y` |-> `(c1, es1)`,
                                   `z` |-> `(c', head_es p.code_len cov p)`, `imports` |-> `w_imports`] rtc_rnext_trans) >>
                   impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp []) >> simp []) >>
  fs [out_def]
QED

(* ---- The entry, and the run theorem ---- *)

Theorem wstep_end:
  wstep imports hf (c, []) = NONE
Proof
  simp [wstep_def, red_def]
QED

Theorem wasm_run_correct:
  cb sc cx p s m /\ Inv m /\ lay_ok cx p (LENGTH m) /\ inv_ok cx p Inv /\ p.code_len < 2 ** 32 /\
  sc Running = 0w /\ (!st. st <> Running ==> sc st <> 0w) /\ hf_ok sc fo host cx p Inv hf ==>
  ?c'. RTC (wnext w_imports hf) (invoke (wfunc p.code_len cov p) [I32 (n2w cx.wk)] m w) (c', []) /\
       cb sc cx p (FST (run fo host (SUC s.fuel) p s w)) c'.mem /\ c'.host = SND (run fo host (SUC s.fuel) p s w) /\
       Inv c'.mem /\ LENGTH c'.mem = LENGTH m /\ wstep w_imports hf (c', []) = NONE
Proof
  strip_tac >> simp [wstep_end] >>
  qabbrev_tac `lb = lbody p.code_len cov p` >>
  qabbrev_tac `c0 = <| locals := I32 (n2w cx.wk) :: MAP default_val (REPLICATE 25 T_i64 ++ [T_i32]) ;
                       mem := m ; host := w |> : 'a cfg` >>
  `invoke (wfunc p.code_len cov p) [I32 (n2w cx.wk)] m w =
   (c0, plug [(0, [], [])] (reload_code ++ (status_code 0 ++ [Loop BNone lb])))`
    by simp [invoke_def, wfunc_def, Abbr `c0`, Abbr `lb`, plug_def] >>
  pop_assum SUBST1_TAC >>
  `c0.mem = m /\ c0.host = w /\ LENGTH c0.locals = 27 /\ EL 0 c0.locals = I32 (n2w cx.wk)`
    by simp [Abbr `c0`] >>
  mp_tac (Q.INST [`imports` |-> `w_imports`, `rest` |-> `status_code 0 ++ [Loop BNone lb]`, `c` |-> `c0`] reload_run) >>
  impl_tac >- fs [] >> disch_then (qx_choose_then `ls` strip_assume_tac) >>
  qabbrev_tac `c1 = c0 with locals := ls` >>
  `c1.locals = ls /\ c1.mem = m /\ c1.host = w` by simp [Abbr `c1`] >>
  `EL 0 ls = I32 (n2w cx.wk) /\ LENGTH ls = 27` by (qpat_x_assum `wrel cx p s c1` mp_tac >> simp [wrel_def]) >>
  mp_tac (Q.INST [`imports` |-> `w_imports`, `rest` |-> `[Loop BNone lb]`, `d` |-> `0`, `c` |-> `c1`] status_run) >>
  impl_tac >- fs [lay_ok_def] >> strip_tac >>
  `mem_d m (cx.wk + 16) = sc s.stat` by fs [cb_def] >>
  qabbrev_tac `X = if mem_d c1.mem (cx.wk + 16) = 0w then [Loop BNone lb] else Br 0 :: [Loop BNone lb]` >>
  `RTC (rnext w_imports hf) (c0, plug [(0, [], [])] (reload_code ++ (status_code 0 ++ [Loop BNone lb])))
                            (c1, plug [(0, [], [])] X)`
    by (irule rtc_plug_pair >> irule rrun_rtc >> qexists_tac `82 + 4` >> irule rrun_seq >>
        qexists_tac `(c1, status_code 0 ++ [Loop BNone lb])` >> conj_tac
        >- (qpat_x_assum `rrun _ _ 82 _ = _` mp_tac >> simp [Abbr `c1`]) >>
        fs [Abbr `X`]) >>
  Cases_on `s.stat = Running`
  >- (`X = [Loop BNone lb]` by fs [Abbr `X`] >>
      `RTC (rnext w_imports hf) (c0, plug [(0, [], [])] (reload_code ++ (status_code 0 ++ [Loop BNone lb])))
                                (c1, head_es p.code_len cov p)`
        by (irule rtc_rnext_snoc >> qexists_tac `(c1, plug [(0, [], [])] X)` >> conj_tac >- first_assum ACCEPT_TAC >>
            mp_tac (Q.INST [`fs` |-> `[(0, [], [])]`, `is` |-> `lb`, `rest` |-> `[]`, `c` |-> `c1`, `imports` |-> `w_imports`]
                           rnext_loop) >>
            simp [head_es_def, outer_def, Abbr `lb`]) >>
      mp_tac (Q.INST [`nb` |-> `p.code_len`, `c` |-> `c1`]
                (Q.SPECL [`s.fuel`, `s`, `c1`, `w`] loop_correct)) >>
      impl_tac >- (fs [] >> conj_tac >- fs [cb_def] >> metis_tac [cb_ctl]) >>
      strip_tac >> qexists_tac `c'` >> fs [] >>
      irule rtc_rnext_wnext >>
      mp_tac (Q.INST [`x` |-> `(c0, plug [(0, [], [])] (reload_code ++ status_code 0 ++ [Loop BNone lb]))`,
                      `y` |-> `(c1, head_es p.code_len cov p)`, `z` |-> `(c', [])`, `imports` |-> `w_imports`]
                     rtc_rnext_trans) >>
      impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp []) >>
  `X = Br 0 :: [Loop BNone lb]` by (fs [Abbr `X`] >> metis_tac []) >>
  `run fo host (SUC s.fuel) p s w = (s, w)` by simp [run_stopped] >>
  qexists_tac `c1` >> fs [] >>
  irule rtc_rnext_wnext >> irule rtc_rnext_snoc >> qexists_tac `(c1, plug [(0, [], [])] [Br 0; Loop BNone lb])` >> conj_tac
  >- first_assum ACCEPT_TAC >>
  mp_tac (Q.INST [`d` |-> `0`, `fs` |-> `[(0, [], [])]`, `es` |-> `[Br 0; Loop BNone lb]`, `n` |-> `0`, `k` |-> `[]`,
                  `r` |-> `[]`, `c` |-> `c1`, `imports` |-> `w_imports`] rnext_break) >>
  impl_tac >- simp [red_br, zeros_def] >> simp [plug_def]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("wasm_run_correct", wasm_run_correct)];
