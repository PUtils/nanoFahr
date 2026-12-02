(* A translated file's whole program is nfrun with two functions replaced: vm_prep does nothing, and vm_fast runs the translated code and
   returns the status. main, the loader and vm.pnk are nfrun's own. main_runs then says main does with them what main_correct says nfrun
   does, when @file gives the file that was translated. *)
Theory ntlPanMain
Ancestors
  panSem panLang panProps vmProg vmFloatProg nfrunProg machine file floatSpec vmStep vmSys vmLoop vmStepAll fastLoop nfrunFuns nfrunMain
  calls ntl ntlMerge ntlPan ntlPanRun
Libs
  preamble wordsLib vmTacsLib

(* ---- The program ---- *)

(* The image of a file's header, as parse gives it when it accepts, whatever the limits. *)
Definition file_image_def:
  file_image fb = <| i_code_len := le64 fb 8 ; i_mem_size := le64 fb 16 ; i_io_cap := le64 fb 24 ; i_cap_count := le64 fb 32 ;
                     i_data_len := le64 fb 40 ; i_modules := n2w (le64 fb 48) |>
End

Theorem parse_image:
  parse l fb = Accepted i ==> i = file_image fb
Proof
  simp[parse_def, file_image_def] >> rw[] >> fs[]
QED

Definition tr_prep_body_def:
  tr_prep_body : 64 panLang$prog = Return (Const 0w)
End

Definition tr_fast_body_def:
  tr_fast_body = DecCall «z» One «tr» [lv «k»] (Return (kw 16w))
End

Definition tr_code_def:
  tr_code L p = [(«vm_prep», [(«k», One); («pt», One)], tr_prep_body, One);
                 («vm_fast», [(«k», One); («pt», One)], tr_fast_body, One);
                 («tr», [(«k», One)], tr_body L p, One)]
End

Definition tr_in_def:
  tr_in L p (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP (tr_code L p) n = SOME e ==> FLOOKUP c n = SOME e
End

Theorem lookup_tr:
  tr_in L p c ==>
  lookup_code c «vm_prep» [ValWord a0; ValWord a1] = SOME (tr_prep_body, FEMPTY |+ («k», ValWord a0) |+ («pt», ValWord a1), One) /\
  lookup_code c «vm_fast» [ValWord a0; ValWord a1] = SOME (tr_fast_body, FEMPTY |+ («k», ValWord a0) |+ («pt», ValWord a1), One) /\
  lookup_code c «tr» [ValWord a0] = SOME (tr_body L p, FEMPTY |+ («k», ValWord a0), One)
Proof
  strip_tac >>
  `FLOOKUP c «vm_prep» = SOME ([(«k», One); («pt», One)], tr_prep_body, One) /\
   FLOOKUP c «vm_fast» = SOME ([(«k», One); («pt», One)], tr_fast_body, One) /\
   FLOOKUP c «tr» = SOME ([(«k», One)], tr_body L p, One)` by
    (rpt conj_tac >> qpat_x_assum `tr_in _ _ _` (irule o REWRITE_RULE [tr_in_def]) >> simp[tr_code_def]) >>
  simp[lookup_code_def, shape_of_def, FUPDATE_LIST_THM]
QED

(* ---- The translated code, with x ticks left over ---- *)

Theorem tr_body_spare:
  rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ s.stat = Running /\
  core_in t.code /\ float_in t.code /\ t.locals = FEMPTY |+ («k», ValWord k) /\ host_ok t.ffi.oracle /\
  (step_clock h p + L + 3) * (s.fuel + 1) + x <= t.clock ==>
  ?ck M'. x <= ck /\ ck <= t.clock /\ evaluate (tr_body L p, t) =
      (SOME (Return (ValWord 0w)),
       t with <| locals := FEMPTY; memory := M'; clock := ck; ffi := SND (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi) |>) /\
    rep k r m c h M' t.memaddrs t.be p (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)) /\
    (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)).stat <> Running
Proof
  strip_tac >>
  `(step_clock h p + 3) * (s.fuel + 1) <= (step_clock h p + L + 3) * (s.fuel + 1)` by simp[LE_MULT_RCANCEL] >>
  qspecl_then [`k`, `r`, `m`, `c`, `h`, `t with clock := t.clock - x`, `p`, `s`] mp_tac
    (Q.GENL [`k`, `r`, `m`, `c`, `h`, `t`, `p`, `s`] vm_run_implements_run) >>
  impl_tac >- (simp_tac (srw_ss()) [] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac) >>
  strip_tac >> qpat_x_assum `evaluate (vm_run_body, _) = _` kall_tac >>
  qspecl_then [`ieee_ops`, `k`, `r`, `m`, `c`, `h`, `t with clock := t.clock - x`, `p`, `s`, `L`] mp_tac
    (Q.GENL [`fo`, `k`, `r`, `m`, `c`, `h`, `t`, `p`, `s`, `L`] tr_body_correct) >>
  impl_tac >- (simp_tac (srw_ss()) [vm_step_correct] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac) >>
  simp_tac (srw_ss()) [] >> strip_tac >>
  drule (INST_TYPE [alpha |-> ``:64``] panPropsTheory.evaluate_add_clock_eq) >> simp_tac (srw_ss()) [] >>
  disch_then (qspec_then `x` mp_tac) >>
  `x <= t.clock` by decide_tac >>
  `(t with clock := t.clock - x + x) = t` by simp[state_component_equality] >> pop_assum SUBST1_TAC >> strip_tac >>
  qexistsl_tac [`ck + x`, `M`] >>
  `(t with clock := ck + x).clock <= t.clock` by (imp_res_tac evaluate_clock >> fs[]) >>
  fs[]
QED

(* ---- The two functions meet main's contract ---- *)

val ev = [evaluate_def, eval_def, OPT_MMAP_def, dec_clock_def, shape_of_def, empty_locals_def, size_of_sh_with_ctxt_def, is_wf_shape_def,
          FLOOKUP_UPDATE, mem_load_def, set_var_def, res_var_def, wordLangTheory.word_op_def, lv_def, kw_def];

(* vm_prep's body, on any state. *)
Theorem tr_prep_run[local]:
  evaluate (tr_prep_body, (t : (64, 'ffi) panSem$state)) = (SOME (Return (ValWord 0w)), t with locals := FEMPTY)
Proof
  simp (tr_prep_body_def :: ev)
QED

(* vm_fast's body, when what tr leaves is known: tr, then the status read. *)
Theorem tr_fast_run[local]:
  lookup_code t.code «tr» [ValWord k] = SOME (tr_body L p, FEMPTY |+ («k», ValWord k), One) /\ t.clock <> 0 /\
  FLOOKUP t.locals «k» = SOME (ValWord k) /\ FLOOKUP t.locals «z» = NONE /\
  evaluate (tr_body L p, (t : (64, 'ffi) panSem$state) with <| clock := t.clock - 1; locals := FEMPTY |+ («k», ValWord k) |>) =
    (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; memory := M'; clock := ck; ffi := ffi1 |>) /\ ck <= t.clock - 1 /\
  k + 16w IN t.memaddrs /\ M' (k + 16w) = Word w ==>
  evaluate (tr_fast_body, t) = (SOME (Return (ValWord w)), t with <| locals := FEMPTY; memory := M'; clock := ck; ffi := ffi1 |>)
Proof
  strip_tac >> rewrite_tac[tr_fast_body_def] >>
  qspecl_then [`t`, `[lv «k»]`, `[ValWord k]`, `«tr»`, `tr_body L p`, `FEMPTY |+ («k», ValWord k)`, `0w`,
               `t with <| locals := FEMPTY; memory := M'; clock := ck; ffi := ffi1 |>`, `«z»`, `Return (kw 16w)`] mp_tac
    (Q.GENL [`t`, `es`, `args`, `f`, `body`, `nl`, `v`, `t1`, `rt`, `prog1`] deccall_word) >>
  impl_tac
  >- (`dec_clock t with locals := FEMPTY |+ («k», ValWord k) = t with <| clock := t.clock - 1; locals := FEMPTY |+ («k», ValWord k) |>` by
        simp[dec_clock_def, state_component_equality] >>
      asm_rewrite_tac[] >> simp[OPT_MMAP_def, lv_def, eval_def]) >>
  disch_then SUBST1_TAC >> simp ev
QED

Theorem tr_runner:
  core_in code /\ float_in code /\ tr_in L p code ==> runner_ok (:'ffi) (\pt p M. T) (L + 4) code p s
Proof
  strip_tac >> simp_tac std_ss [runner_ok_def] >> conj_tac >> rpt strip_tac
  >- (qexistsl_tac [`t.clock - 1`, `t.memory`] >>
      `t with <| clock := t.clock - 1; memory := t.memory |> = t with clock := t.clock - 1` by simp[state_component_equality] >>
      `lookup_code t.code «vm_prep» [ValWord k; ValWord pt] =
         SOME (tr_prep_body, FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt), One)` by metis_tac[lookup_tr] >>
      qspecl_then [`t`, `[e1; e2]`, `[ValWord k; ValWord pt]`, `«vm_prep»`, `tr_prep_body`,
                   `FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt)`, `0w`, `rt`, `p1`] mp_tac
        (Q.GENL [`t`, `es`, `args`, `f`, `body`, `nl`, `v`, `rt`, `prog1`] deccall_pure) >>
      impl_tac >- (asm_rewrite_tac[tr_prep_run] >> simp[OPT_MMAP_def]) >>
      strip_tac >> asm_rewrite_tac[] >> decide_tac) >>
  `lookup_code t.code «vm_fast» [ValWord k; ValWord pt] =
     SOME (tr_fast_body, FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt), One) /\
   lookup_code t.code «tr» [ValWord k] = SOME (tr_body L p, FEMPTY |+ («k», ValWord k), One)` by metis_tac[lookup_tr] >>
  `(step_clock h p + (L + 4)) * (s.fuel + 1) = (step_clock h p + L + 3) * (s.fuel + 1) + (s.fuel + 1)` by
    simp[RIGHT_ADD_DISTRIB, LEFT_ADD_DISTRIB] >>
  `2 <= t.clock /\ (step_clock h p + L + 3) * (s.fuel + 1) + x <= t.clock - 2` by decide_tac >>
  qspecl_then [`k`, `r`, `m`, `c`, `h`, `t with <| clock := t.clock - 2; locals := FEMPTY |+ («k», ValWord k) |>`, `p`, `s`, `x`] mp_tac
    (Q.GENL [`k`, `r`, `m`, `c`, `h`, `t`, `p`, `s`, `x`] tr_body_spare) >>
  impl_tac >- (simp_tac (srw_ss()) [] >> metis_tac[]) >>
  simp_tac (srw_ss()) [] >> strip_tac >> qexistsl_tac [`ck`, `M'`] >>
  qabbrev_tac `out = run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi` >>
  `k + 16w IN t.memaddrs` by fs[layout_def, ctrl_def] >>
  `M' (k + 16w) = Word (stat_code (FST out).stat)` by fs[rep_def] >>
  qabbrev_tac `nl : mlstring |-> 64 v = FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt)` >>
  qspecl_then [`dec_clock t with locals := nl`, `stat_code (FST out).stat`, `SND out`] mp_tac
    (Q.GENL [`t`, `w`, `ffi1`] tr_fast_run) >>
  impl_tac
  >- (simp_tac (srw_ss()) [dec_clock_def] >> asm_rewrite_tac[] >> simp[Abbr `nl`, FLOOKUP_UPDATE] >> fs[]) >>
  strip_tac >>
  qspecl_then [`t`, `[e1; e2]`, `[ValWord k; ValWord pt]`, `«vm_fast»`, `tr_fast_body`, `nl`, `stat_code (FST out).stat`,
               `t with <| locals := FEMPTY; memory := M'; clock := ck; ffi := SND out |>`, `rt`, `p1`] mp_tac
    (Q.GENL [`t`, `es`, `args`, `f`, `body`, `nl`, `v`, `t1`, `rt`, `prog1`] deccall_word) >>
  impl_tac
  >- (asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> simp[dec_clock_def, state_component_equality]) >>
  strip_tac >> asm_rewrite_tac[] >>
  `t with <| locals := t.locals; memory := M'; clock := ck; ffi := SND out |> =
   t with <| clock := ck; memory := M'; ffi := SND out |>` by simp[state_component_equality] >>
  fs[]
QED

(* ---- main ---- *)

(* main with the translated functions, for the file they were translated from: what main_correct says of nfrun, with more clock. *)
Theorem tr_main_correct:
  (t : (64, 'ffi) panSem$state).locals = FEMPTY /\ aligned 3 t.base_addr /\ t.top_addr = t.base_addr + n2w (8 * nw) /\
  w2n t.base_addr + 8 * nw < 18446744073709551616 /\ (!y. y < 8 * nw /\ y MOD 8 = 0 ==> t.base_addr + n2w y IN t.memaddrs) /\
  (!x. x IN t.memaddrs ==> ?w. t.memory x = Word w) /\ t.be = F /\
  core_in t.code /\ float_in t.code /\ tr_in L (loaded_prog fb (file_image fb)) t.code /\ nfrun_in t.code /\ host_ok t.ffi.oracle /\
  LENGTH ab = 64 /\ fills t.ffi.oracle «args» ab /\ fills t.ffi.oracle «allow» allow /\ fills t.ffi.oracle «file» fb /\
  le64 ab 48 = LENGTH fb /\ le64 ab 56 = LENGTH allow /\ LENGTH allow < 2 ** 56 /\ LENGTH fb < 2 ** 56 /\
  320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) <= 8 * nw /\ 3 * LENGTH fb + 100 <= t.clock /\
  (!i. parse (args_lims ab) fb = Accepted i ==>
       i.i_io_cap < 2 ** 32 /\ i.i_mem_size < 2 ** 56 /\
       320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) + 8 * i.i_cap_count + 8 * ((i.i_io_cap + 31) DIV 8) +
         8 * ((i.i_io_cap + 23) DIV 8) + 8 * ((i.i_mem_size + 7) DIV 8) + 16 * i.i_code_len <= 8 * nw /\
       (300 + (L + 4) + i.i_cap_count + 3 * i.i_io_cap) * (le64 ab 0 + 1) + 2 * i.i_cap_count + i.i_mem_size + 3 * i.i_code_len +
         3 * LENGTH fb + 210 <= t.clock) ==>
  ?ffi0 t'. ffi0.oracle = t.ffi.oracle /\
    evaluate (main_body, t) = (FST (main_end (nfrun_out ieee_ops ab allow fb ffi0)), t') /\
    t'.ffi = SND (main_end (nfrun_out ieee_ops ab allow fb ffi0))
Proof
  strip_tac >>
  qspecl_then [`t`, `nw`, `ab`, `allow`, `fb`, `\pt p M. T`, `L + 4`] mp_tac
    (Q.GENL [`t`, `nw`, `ab`, `allow`, `fb`, `prepd`, `rc`] main_runs) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      drule parse_image >> disch_then SUBST1_TAC >> irule tr_runner >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  rewrite_tac[]
QED
