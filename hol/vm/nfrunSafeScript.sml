(* main_correct joined to file_safety: what main reports, for any @args, @allow and @file, is a rejection, a refused grant, or the end
   of a run of the loaded program that file_safety holds of. *)
Theory nfrunSafe
Ancestors
  machine file floatSpec endToEnd nfrunMain panSem

(* What nfrun_out gives: the file rejected, its grant refused, or the run file_safety is about, with what that theorem says of it. *)
Theorem nfrun_out_safe:
  nfrun_out fo ab allow fb ffi = (out, ffi') ==>
  (?e. parse (args_lims ab) fb = Rejected e /\ out = (1w, n2w (err_num e), 0w, 0w) /\ ffi' = ffi) \/
  (?i. parse (args_lims ab) fb = Accepted i /\ ~grant_ok allow fb i /\ out = (1w, 8w, 0w, 0w) /\ ffi' = ffi) \/
  (?i s. parse (args_lims ab) fb = Accepted i /\ grant_ok allow fb i /\
     run fo ffi_hosts (SUC (le64 ab 0)) (loaded_prog fb i) (loaded_state fb i (le64 ab 0)) ffi = (s, ffi') /\
     out = run_out s /\ s.stat <> Running /\
     (!c. (loaded_prog fb i).granted c ==> allowed allow c) /\
     (!x. (loaded_prog fb i).mem_size <= x ==> s.mem x = 0w) /\
     ((!c. ~(loaded_prog fb i).granted c) ==>
        !h. run fo h (SUC (le64 ab 0)) (loaded_prog fb i) (loaded_state fb i (le64 ab 0)) ffi = (s, ffi')))
Proof
  simp[nfrun_out_def] >> Cases_on `parse (args_lims ab) fb` >> simp[load_out_def] >>
  rename1 `Accepted i` >> Cases_on `grant_ok allow fb i` >> simp[] >>
  Cases_on `run fo ffi_hosts (SUC (le64 ab 0)) (loaded_prog fb i) (loaded_state fb i (le64 ab 0)) ffi` >> simp[] >>
  strip_tac >> gvs[] >>
  `(!c. (loaded_prog fb i).granted c ==> allowed allow c) /\
   (!n x. (loaded_prog fb i).mem_size <= x ==>
      (FST (run fo ffi_hosts n (loaded_prog fb i) (loaded_state fb i (le64 ab 0)) ffi)).mem x = 0w) /\
   (FST (run fo ffi_hosts (SUC (le64 ab 0)) (loaded_prog fb i) (loaded_state fb i (le64 ab 0)) ffi)).stat <> Running` by
    metis_tac[file_safety] >>
  rfs[] >> rpt strip_tac
  >- (first_x_assum (qspecl_then [`SUC (le64 ab 0)`, `x`] mp_tac) >> simp[])
  >> `!n. run fo h n (loaded_prog fb i) (loaded_state fb i (le64 ab 0)) ffi =
          run fo ffi_hosts n (loaded_prog fb i) (loaded_state fb i (le64 ab 0)) ffi` by metis_tac[file_safety] >>
  simp[]
QED

(* So main, from any start main_correct accepts, calls @done with that outcome. *)
Theorem main_safe:
  (t : (64, 'ffi) panSem$state).locals = FEMPTY /\ aligned 3 t.base_addr /\ t.top_addr = t.base_addr + n2w (8 * nw) /\
  w2n t.base_addr + 8 * nw < 18446744073709551616 /\ (!y. y < 8 * nw /\ y MOD 8 = 0 ==> t.base_addr + n2w y IN t.memaddrs) /\
  (!x. x IN t.memaddrs ==> ?w. t.memory x = Word w) /\ t.be = F /\
  core_in t.code /\ float_in t.code /\ fast_in t.code /\ nfrun_in t.code /\ host_ok t.ffi.oracle /\
  LENGTH ab = 64 /\ fills t.ffi.oracle «args» ab /\ fills t.ffi.oracle «allow» allow /\ fills t.ffi.oracle «file» fb /\
  le64 ab 48 = LENGTH fb /\ le64 ab 56 = LENGTH allow /\ LENGTH allow < 2 ** 56 /\ LENGTH fb < 2 ** 56 /\
  320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) <= 8 * nw /\ 3 * LENGTH fb + 100 <= t.clock /\
  (!i. parse (args_lims ab) fb = Accepted i ==>
       ~word_bit 2 i.i_modules /\ i.i_io_cap < 2 ** 32 /\ i.i_mem_size < 2 ** 56 /\
       320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) + 8 * i.i_cap_count + 8 * ((i.i_io_cap + 31) DIV 8) +
         8 * ((i.i_io_cap + 23) DIV 8) + 8 * ((i.i_mem_size + 7) DIV 8) + 16 * i.i_code_len <= 8 * nw /\
       (312 + i.i_cap_count + 3 * i.i_io_cap) * (le64 ab 0 + 1) + 2 * i.i_cap_count + i.i_mem_size + 3 * i.i_code_len + 3 * LENGTH fb + 210 <= t.clock) ==>
  ?ffi0 out ffi' t'. ffi0.oracle = t.ffi.oracle /\ nfrun_out ieee_ops ab allow fb ffi0 = (out, ffi') /\
    evaluate (main_body, t) = (FST (main_end (out, ffi')), t') /\ t'.ffi = SND (main_end (out, ffi')) /\
    ((?e. parse (args_lims ab) fb = Rejected e /\ out = (1w, n2w (err_num e), 0w, 0w) /\ ffi' = ffi0) \/
     (?i. parse (args_lims ab) fb = Accepted i /\ ~grant_ok allow fb i /\ out = (1w, 8w, 0w, 0w) /\ ffi' = ffi0) \/
     (?i s. parse (args_lims ab) fb = Accepted i /\ grant_ok allow fb i /\
        run ieee_ops ffi_hosts (SUC (le64 ab 0)) (loaded_prog fb i) (loaded_state fb i (le64 ab 0)) ffi0 = (s, ffi') /\
        out = run_out s /\ s.stat <> Running /\
        (!c. (loaded_prog fb i).granted c ==> allowed allow c) /\
        (!x. (loaded_prog fb i).mem_size <= x ==> s.mem x = 0w) /\
        ((!c. ~(loaded_prog fb i).granted c) ==>
           !h. run ieee_ops h (SUC (le64 ab 0)) (loaded_prog fb i) (loaded_state fb i (le64 ab 0)) ffi0 = (s, ffi'))))
Proof
  strip_tac >> drule_all main_correct >> strip_tac >>
  Cases_on `nfrun_out ieee_ops ab allow fb ffi0` >> rename1 `_ = (out, ffi')` >>
  qexistsl_tac [`ffi0`, `out`, `ffi'`, `t'`] >> gvs[] >>
  drule nfrun_out_safe >> simp[]
QED
