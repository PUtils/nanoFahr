(* Backend MIPS64 (docs/design/translator-mips64.md): where the VM's registers and memory live, and the code for memory accesses.

   VM registers 0 to 15 are in vreg j (s0 to s7, s8, v0, v1, a4 to a7, t0); the instance's memory starts at the address in a1
   ($5). An access forms its address in t1 ($13): the base register, plus the sign-extended offset, which goes through t2 ($14),
   plus a1. NTL's memory is little-endian and the model's is big-endian, so an access goes a byte at a time: a load builds the value
   in t3 ($15) from its top byte down, a shift by 8 and an or for each byte; a store writes t3's low byte, shifts t3 right by 8,
   and goes on. Stores write memory, so they run under stx, which also checks that no store writes the code. *)
Theory m64Data
Ancestors
  machine ntl m64Step m64Ops
Libs
  wordsLib blastLib

val ex_ss = [xs_def, ex_def, set_r_def, set_hl_def, set_ld_def, tick_def, gives_def, combinTheory.APPLY_UPDATE_THM];

(* ---- The registers ---- *)

Definition vregs_def:
  vregs : word5 list = [16w; 17w; 18w; 19w; 20w; 21w; 22w; 23w; 30w; 2w; 3w; 8w; 9w; 10w; 11w; 12w]
End

Definition vreg_def:
  vreg (j : num) = EL j vregs
End

Theorem vreg_not:
  j < 16 ==>
  vreg j <> 0w /\ ~scratch (vreg j) /\ vreg j <> 4w /\ vreg j <> 5w /\ vreg j <> 6w /\ vreg j <> 7w /\ vreg j <> 13w /\
  vreg j <> 14w /\ vreg j <> 15w /\ vreg j <> 28w /\ vreg j <> 29w /\ vreg j <> 31w
Proof
  strip_tac >>
  `EVERY (\r. r <> 0w /\ ~scratch r /\ r <> 4w /\ r <> 5w /\ r <> 6w /\ r <> 7w /\ r <> 13w /\ r <> 14w /\ r <> 15w /\
              r <> 28w /\ r <> 29w /\ r <> 31w) vregs /\ LENGTH vregs = 16` by simp [vregs_def, scratch_def] >>
  fs [listTheory.EVERY_EL, vreg_def]
QED

Theorem vreg_11:
  j < 16 /\ k < 16 ==> (vreg j = vreg k <=> j = k)
Proof
  strip_tac >> `ALL_DISTINCT vregs /\ LENGTH vregs = 16` by simp [vregs_def] >>
  fs [listTheory.EL_ALL_DISTINCT_EL_EQ, vreg_def]
QED

Definition m64_regs_def:
  m64_regs (s : state) (ms : mips_state) <=> !j. j < 16 ==> ms.gpr (vreg j) = s.regs j
End

(* The instance's memory starts at the address in a1, and lies wholly inside the address space. *)
Definition m64_mem_def:
  m64_mem p (s : state) (ms : mips_state) <=>
    w2n (ms.gpr 5w) + p.mem_size <= dimword (:64) /\ !k. k < p.mem_size ==> ms.MEM (ms.gpr 5w + n2w k) = s.mem k
End

(* ---- The address ---- *)

(* t1 := vreg b + the offset + a1; the offset goes through t2. *)
Definition ea_code_def:
  ea_code b (imm : word32) = li_code 14w imm ++ [ArithR (DADDU (vreg b, 14w, 13w)); ArithR (DADDU (13w, 5w, 13w))]
End

Theorem li_val[local]:
  !v : word32. (sw2sw ((((31 >< 16) v : word16) @@ (0w : word16)) : word32) : word64) || w2w ((15 >< 0) v : word16) = sw2sw v
Proof
  BBLAST_TAC
QED

Theorem ea_correct:
  b < 16 ==> gives (ea_code b imm) ms 13w (ms.gpr (vreg b) + sw2sw imm + ms.gpr 5w)
Proof
  strip_tac >> drule vreg_not >> strip_tac >>
  simp (ea_code_def :: li_code_def :: ex_ss) >> rw [li_val] >> fs [scratch_def]
QED

(* ---- Loads ---- *)

(* t3 := the n bytes at t1 + q on, little-endian; t2 is scratch. *)
Definition ldv_def:
  ldv (q : num) 0 = [ArithR (XOR (15w, 15w, 15w))] /\
  ldv q (SUC n) =
    ldv (q + 1) n ++ [Shift (DSLL (15w, 15w, 8w)); Load (LBU (13w, 14w, n2w q)); ArithR (OR (14w, 15w, 15w))]
End

Theorem ldv_nz:
  !n q. EVERY nz (ldv q n)
Proof
  Induct >> simp [ldv_def, nz_def]
QED

Theorem sw2sw_small[local]:
  q < 8 ==> sw2sw (n2w q : word16) : word64 = n2w q
Proof
  strip_tac >> `q = 0 \/ q = 1 \/ q = 2 \/ q = 3 \/ q = 4 \/ q = 5 \/ q = 6 \/ q = 7` by decide_tac >> rw [] >> EVAL_TAC
QED

Theorem byte_shift[local]:
  !(b : word8) (x : word64). w2w b || x << 8 = w2w b + 256w * x
Proof
  BBLAST_TAC
QED

Theorem ldv_correct:
  !n q ms. q + n <= 8 /\ (!k. k < n ==> ms.MEM (n2w (q + k) + ms.gpr 13w) = m (a + q + k)) ==>
           ?ms'. xs (ldv q n) ms = SOME ms' /\ ms'.gpr 15w = load_le m (a + q) n /\ ms'.gpr 13w = ms.gpr 13w /\
                 (!r. ~scratch r ==> ms'.gpr r = ms.gpr r) /\ ms'.MEM = ms.MEM
Proof
  Induct >- (simp (ldv_def :: load_le_def :: ex_ss) >> rw [scratch_def]) >>
  rpt strip_tac >> simp [ldv_def, xs_append] >>
  first_x_assum (qspecl_then [`q + 1`, `ms`] mp_tac) >> impl_tac
  >- (rw [] >> first_x_assum (qspec_then `k + 1` mp_tac) >> simp []) >>
  strip_tac >> simp ex_ss >>
  first_x_assum (qspec_then `0` mp_tac) >> simp [sw2sw_small, load_le_def] >> strip_tac >>
  rw [scratch_def, byte_shift] >> fs [scratch_def] >> simp [byte_shift, arithmeticTheory.ADD1]
QED

Definition load_code_def:
  load_code a b imm n = ea_code b imm ++ ldv 0 n ++ [ArithI (DADDIU (15w, vreg a, 0w))]
End

Theorem mem_byte[local]:
  m64_mem p s ms /\ w2n (x : word64) + k < p.mem_size /\ y = x + ms.gpr 5w + n2w k ==> ms.MEM y = s.mem (k + w2n x)
Proof
  rw [m64_mem_def] >> first_x_assum (qspec_then `w2n x + k` mp_tac) >> simp [] >>
  disch_then (SUBST1_TAC o SYM) >> AP_TERM_TAC >>
  simp [GSYM wordsTheory.word_add_n2w, wordsTheory.n2w_w2n] >>
  metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC]
QED

(* NLoad of n bytes, once its check has passed. *)
Theorem load_correct:
  a < 16 /\ b < 16 /\ 0 < n /\ n <= 8 /\ m64_regs s ms /\ m64_mem p s ms /\ in_bounds p (ea s b imm) n ==>
  gives (load_code a b imm n) ms (vreg a) (load_le s.mem (ea s b imm) n)
Proof
  strip_tac >> imp_res_tac vreg_not >>
  drule ea_correct >> disch_then (qspecl_then [`ms`, `imm`] strip_assume_tac) >> fs [gives_def] >>
  simp [load_code_def, xs_append] >>
  qspecl_then [`n`, `0`, `s'`] mp_tac (Q.GENL [`m`, `a`] ldv_correct |> Q.SPECL [`s.mem`, `ea s b imm`]) >>
  impl_tac
  >- (rw [] >> `s.regs b = ms.gpr (vreg b)` by fs [m64_regs_def] >>
      `s'.gpr 5w = ms.gpr 5w` by (qpat_x_assum `!r. _ ==> s'.gpr r = _` (qspec_then `5w` mp_tac) >> simp [scratch_def]) >>
      simp [ea_def] >> irule mem_byte >> fs [in_bounds_def, ea_def] >> qexists_tac `p` >> simp [] >>
      metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC]) >>
  strip_tac >> simp ex_ss >> rw [scratch_def] >> fs [scratch_def]
QED

(* ---- Steps that may store ---- *)

Definition stx_def:
  stx i s =
    case i of
    | Store (SB (rs, rt, imm)) => SOME (set_mem s ((sw2sw imm + s.gpr rs =+ (7 >< 0) (s.gpr rt)) s.MEM))
    | _ => ex i s
End

Definition snz_def:
  snz i <=> case i of Store (SB (rs, rt, imm)) => rs <> 0w /\ rt <> 0w | _ => nz i
End

Theorem stx_ex[local]:
  (!rs rt imm. i <> Store (SB (rs, rt, imm))) ==> stx i s = ex i s /\ snz i = nz i
Proof
  rw [stx_def, snz_def] >> BasicProvers.EVERY_CASE_TAC >> fs []
QED

Theorem stx_step:
  m64_ok s /\ word_at s.MEM s.PC (enc i) /\ snz i /\ stx i s = SOME s' ==>
  NextStateMIPS s = SOME s' /\ m64_ok s' /\ s'.PC = s.PC + 4w
Proof
  Cases_on `?rs rt imm. i = Store (SB (rs, rt, imm))`
  >- (fs [] >> rw [stx_def, snz_def] >> fs [] >> drule_all sb_step >> simp [] >>
      fs [m64_ok_def, set_mem_def, tick_def] >> fs [alignmentTheory.aligned_extract] >>
      qpat_x_assum `(1 >< 0) s.PC = _` mp_tac >> BBLAST_TAC) >>
  fs [] >> `stx i s = ex i s /\ snz i = nz i` by (irule stx_ex >> metis_tac []) >> fs [] >> strip_tac >>
  drule_all ex_step >> simp []
QED

(* A run of stx that writes nothing in R, where the code is. *)
Definition sxs_def:
  sxs R [] s = SOME s /\
  sxs R (i :: is) s =
    case stx i s of NONE => NONE | SOME s1 => if (!x. R x ==> s1.MEM x = s.MEM x) then sxs R is s1 else NONE
End

Theorem sxs_append:
  !is js s. sxs R (is ++ js) s = case sxs R is s of NONE => NONE | SOME s1 => sxs R js s1
Proof
  Induct >> rw [sxs_def] >> Cases_on `stx h s` >> simp [] >> rw []
QED

Definition code_in_def:
  code_in R (a : word64) n <=> !k. k < 4 * n ==> R (a + n2w k)
End

Theorem code_in_tl[local]:
  code_in R a (SUC n) ==> code_in R (a + 4w) n /\ R a /\ R (a + 1w) /\ R (a + 2w) /\ R (a + 3w)
Proof
  rw [code_in_def]
  >- (first_x_assum (qspec_then `k + 4` mp_tac) >> simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
      metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC])
  >> FIRST (map (fn k => first_x_assum (qspec_then k mp_tac) >> simp [] >> NO_TAC) [`0`, `1`, `2`, `3`])
QED

Theorem code_at_agree:
  !is a. code_at m a is /\ code_in R a (LENGTH is) /\ (!x. R x ==> m' x = m x) ==> code_at m' a is
Proof
  Induct >> simp [code_at_def] >> rpt gen_tac >> strip_tac >> drule code_in_tl >> strip_tac >>
  fs [word_at_def] >> metis_tac []
QED

Theorem sxs_run:
  !is s s'. m64_ok s /\ code_at s.MEM s.PC is /\ code_in R s.PC (LENGTH is) /\ EVERY snz is /\ sxs R is s = SOME s' ==>
            nexts (LENGTH is) s = SOME s' /\ m64_ok s' /\ (!x. R x ==> s'.MEM x = s.MEM x) /\
            s'.PC = s.PC + n2w (4 * LENGTH is)
Proof
  Induct >- (rw [sxs_def] >> simp [CONJUNCT1 nexts_def]) >>
  rpt gen_tac >> simp [sxs_def, code_at_def] >> strip_tac >> Cases_on `stx h s` >> fs [] >>
  rename1 `stx h s = SOME s1` >> drule_all stx_step >> strip_tac >> drule code_in_tl >> strip_tac >>
  `code_at s1.MEM s1.PC is` by (fs [] >> irule code_at_agree >> metis_tac []) >>
  first_x_assum (qspecl_then [`s1`, `s'`] mp_tac) >> impl_tac >- fs [] >> strip_tac >>
  asm_rewrite_tac [CONJUNCT2 nexts_def] >> simp [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w] >>
  metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC]
QED

(* What runs under xs runs under sxs, whatever R is. *)
Theorem xs_sxs:
  !is s s'. xs is s = SOME s' ==> sxs R is s = SOME s'
Proof
  Induct >> rw [xs_def, sxs_def] >> Cases_on `ex h s` >> fs [] >>
  `stx h s = ex h s` by (irule (cj 1 (UNDISCH stx_ex) |> DISCH_ALL) >> rpt strip_tac >> fs [ex_def]) >>
  imp_res_tac ex_fields >> fs []
QED

Theorem nz_snz:
  EVERY nz is ==> EVERY snz is
Proof
  rw [listTheory.EVERY_MEM] >> res_tac >> fs [snz_def] >> BasicProvers.EVERY_CASE_TAC >> fs [nz_def]
QED

(* ---- Stores ---- *)

(* Bytes of v from a on, least significant first, in the model's memory. *)
Definition st_mem_def:
  st_mem (m : word64 -> word8) (a : word64) 0 (v : word64) = m /\
  st_mem m a (SUC n) v = st_mem ((a =+ (7 >< 0) v) m) (a + 1w) n (v >>> 8)
End

(* Write t3's n low bytes at t1 + q on, least significant first. *)
Definition stv_def:
  stv (q : num) 0 = [] /\
  stv q (SUC n) = Store (SB (13w, 15w, n2w q)) :: Shift (DSRL (15w, 15w, 8w)) :: stv (q + 1) n
End

Theorem stv_snz:
  !n q. EVERY snz (stv q n)
Proof
  Induct >> simp [stv_def, snz_def, nz_def]
QED

Theorem stv_correct:
  !n q ms. q + n <= 8 /\ (!k. k < n ==> ~R (n2w (q + k) + ms.gpr 13w)) ==>
           ?ms'. sxs R (stv q n) ms = SOME ms' /\ ms'.MEM = st_mem ms.MEM (n2w q + ms.gpr 13w) n (ms.gpr 15w) /\
                 ms'.gpr 13w = ms.gpr 13w /\ (!r. ~scratch r ==> ms'.gpr r = ms.gpr r)
Proof
  Induct >- simp [stv_def, sxs_def, st_mem_def] >>
  rpt strip_tac >> simp [stv_def, sxs_def, stx_def, st_mem_def] >>
  `~R (n2w q + ms.gpr 13w)` by (first_x_assum (qspec_then `0` mp_tac) >> simp []) >>
  simp [set_mem_def, tick_def, sw2sw_small, combinTheory.APPLY_UPDATE_THM] >>
  `!x. R x ==> (if n2w q + ms.gpr 13w = x then (7 >< 0) (ms.gpr 15w) else ms.MEM x) = ms.MEM x` by (rw [] >> fs []) >>
  simp ex_ss >> simp [combinTheory.APPLY_UPDATE_THM] >>
  qmatch_goalsub_abbrev_tac `sxs R (stv (q + 1) n) ms1` >>
  first_x_assum (qspecl_then [`q + 1`, `ms1`] mp_tac) >> impl_tac
  >- (unabbrev_all_tac >> simp [combinTheory.APPLY_UPDATE_THM] >> rw [] >>
      first_x_assum (qspec_then `k + 1` mp_tac) >> simp []) >>
  strip_tac >> unabbrev_all_tac >> fs [combinTheory.APPLY_UPDATE_THM, scratch_def] >>
  `n2w (q + 1) + ms.gpr 13w = n2w q + ms.gpr 13w + 1w`
    by (simp [GSYM wordsTheory.word_add_n2w] >> metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC]) >>
  simp []
QED

Theorem addr_inj[local]:
  w2n (base : word64) + size <= dimword (:64) /\ j < size /\ k < size ==> (base + n2w j = base + n2w k <=> j = k)
Proof
  rw [wordsTheory.WORD_EQ_ADD_LCANCEL] >> `j < dimword (:64) /\ k < dimword (:64)` by decide_tac >>
  fs [wordsTheory.n2w_11]
QED

Theorem st_mem_out:
  !n M a v x. (!j. j < n ==> x <> a + n2w j) ==> st_mem M a n v x = M x
Proof
  Induct >> rw [st_mem_def] >>
  `st_mem ((a =+ (7 >< 0) v) M) (a + 1w) n (v >>> 8) x = ((a =+ (7 >< 0) v) M) x`
    by (first_x_assum irule >> rpt strip_tac >> first_x_assum (qspec_then `SUC j` mp_tac) >>
        simp [arithmeticTheory.ADD1, GSYM wordsTheory.word_add_n2w] >>
        metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC]) >>
  pop_assum SUBST1_TAC >> rw [combinTheory.APPLY_UPDATE_THM] >> first_x_assum (qspec_then `0` mp_tac) >> simp []
QED

Theorem low_byte[local]:
  !v : word64. (7 >< 0) v : word8 = w2w v
Proof
  BBLAST_TAC
QED

(* The bytes st_mem writes through a1 are mem_write's. *)
Theorem st_mem_rel:
  !n M m a v. w2n base + size <= dimword (:64) /\ a + n <= size /\ (!k. k < size ==> M (base + n2w k) = m k) ==>
              !k. k < size ==> st_mem M (base + n2w a) n v (base + n2w k) = mem_write m a n v k
Proof
  Induct >- simp [st_mem_def, mem_write_def] >>
  rpt strip_tac >> simp [st_mem_def] >>
  `base + n2w a + 1w = base + n2w (a + 1)` by simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  pop_assum SUBST1_TAC >>
  first_x_assum (qspecl_then [`(base + n2w a =+ (7 >< 0) v) M`, `(a =+ (7 >< 0) v) m`, `a + 1`, `v >>> 8`] mp_tac) >>
  impl_tac
  >- (fs [] >> rw [combinTheory.APPLY_UPDATE_THM] >> `a < size` by decide_tac >> metis_tac [addr_inj]) >>
  disch_then (qspec_then `k` mp_tac) >> simp [] >> disch_then kall_tac >>
  rw [mem_write_def, combinTheory.APPLY_UPDATE_THM, byte_of_def, low_byte, wordsTheory.LSR_ADD] >>
  TRY (`F` by decide_tac >> fs [] >> NO_TAC) >>
  `8 * (k - (a + 1)) + 8 = 8 * (k - a)` by decide_tac >> simp []
QED

Definition store_code_def:
  store_code a b imm n = ea_code b imm ++ [ArithI (DADDIU (vreg a, 15w, 0w))] ++ stv 0 n
End

Theorem store_code_snz:
  a < 16 /\ b < 16 ==> EVERY snz (store_code a b imm n)
Proof
  strip_tac >> imp_res_tac vreg_not >> simp [store_code_def, ea_code_def, li_code_def, stv_snz, snz_def, nz_def]
QED

Theorem load_code_nz:
  a < 16 /\ b < 16 ==> EVERY nz (load_code a b imm n)
Proof
  strip_tac >> imp_res_tac vreg_not >> simp [load_code_def, ea_code_def, li_code_def, ldv_nz, nz_def]
QED

Theorem addr_shift[local]:
  !(x : word64) a k. n2w k + (x + n2w a) = n2w (a + k) + x
Proof
  rpt gen_tac >> REWRITE_TAC [GSYM wordsTheory.word_add_n2w] >> CONV_TAC wordsLib.WORD_ARITH_CONV
QED

Theorem addr_shift2[local]:
  !(x : word64) a j. x + n2w a + n2w j = n2w (a + j) + x
Proof
  rpt gen_tac >> REWRITE_TAC [GSYM wordsTheory.word_add_n2w] >> CONV_TAC wordsLib.WORD_ARITH_CONV
QED

(* NStore of n bytes, once its check has passed. R, where the code is, is not in the instance's memory. *)
Theorem store_correct:
  a < 16 /\ b < 16 /\ n <= 8 /\ m64_regs s ms /\ m64_mem p s ms /\ in_bounds p (ea s b imm) n /\
  (!x k. R x /\ k < p.mem_size ==> x <> ms.gpr 5w + n2w k) ==>
  ?ms'. sxs R (store_code a b imm n) ms = SOME ms' /\ m64_regs s ms' /\
        m64_mem p (s with mem := mem_write s.mem (ea s b imm) n (s.regs a)) ms' /\
        (!x. (!k. k < p.mem_size ==> x <> ms.gpr 5w + n2w k) ==> ms'.MEM x = ms.MEM x) /\
        (!r. ~scratch r ==> ms'.gpr r = ms.gpr r)
Proof
  strip_tac >> imp_res_tac vreg_not >>
  drule ea_correct >> disch_then (qspecl_then [`ms`, `imm`] strip_assume_tac) >> fs [gives_def] >>
  drule xs_sxs >> disch_then (qspec_then `R` assume_tac) >>
  simp [store_code_def, sxs_append] >>
  simp (sxs_def :: stx_def :: ex_ss) >>
  qmatch_goalsub_abbrev_tac `sxs R (stv 0 n) ms2` >>
  `s.regs b = ms.gpr (vreg b) /\ s.regs a = ms.gpr (vreg a)` by fs [m64_regs_def] >>
  `s'.gpr 5w = ms.gpr 5w` by (qpat_x_assum `!r. _ ==> s'.gpr r = _` (qspec_then `5w` mp_tac) >> simp [scratch_def]) >>
  `ms2.gpr 13w = ms.gpr 5w + n2w (ea s b imm) /\ ms2.gpr 15w = s.regs a /\ ms2.MEM = ms.MEM /\
   !r. ~scratch r ==> ms2.gpr r = ms.gpr r`
    by (unabbrev_all_tac >> simp [combinTheory.APPLY_UPDATE_THM, ea_def, scratch_def] >> rw [] >>
        TRY (metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC]) >>
        qpat_x_assum `!r. _ ==> s'.gpr r = _` (qspec_then `r` mp_tac) >> simp [scratch_def]) >>
  qspecl_then [`n`, `0`, `ms2`] mp_tac stv_correct >> impl_tac
  >- (conj_tac >- simp [] >> gen_tac >> disch_tac >> qpat_x_assum `in_bounds _ _ _` (strip_assume_tac o REWRITE_RULE [in_bounds_def]) >>
      `ea s b imm + k < p.mem_size` by decide_tac >>
      REWRITE_TAC [arithmeticTheory.ADD_CLAUSES] >>
      qpat_x_assum `ms2.gpr 13w = _` SUBST1_TAC >> REWRITE_TAC [addr_shift] >>
      qpat_x_assum `!k. ~R _ \/ _` (qspec_then `ea s b imm + k` mp_tac) >>
      qpat_x_assum `ea s b imm + k < _` (fn th => REWRITE_TAC [th])) >>
  rpt strip_tac >> qexists_tac `ms'` >> conj_tac >- first_assum ACCEPT_TAC >> rpt conj_tac
  >- (fs [m64_regs_def] >> rw [] >> metis_tac [vreg_not])
  >- (fs [m64_mem_def, in_bounds_def] >> rpt strip_tac >>
      `ms'.gpr 5w = ms.gpr 5w` by simp [scratch_def] >> simp [] >>
      qspecl_then [`n`, `ms.MEM`, `s.mem`, `ea s b imm`, `s.regs a`] mp_tac
        (Q.INST [`base` |-> `ms.gpr 5w`, `size` |-> `p.mem_size`] st_mem_rel) >>
      simp [])
  >- (rpt strip_tac >>
      qpat_x_assum `ms'.MEM = _` SUBST1_TAC >> qpat_x_assum `ms2.MEM = _` SUBST1_TAC >>
      qpat_x_assum `ms2.gpr 13w = _` SUBST1_TAC >> REWRITE_TAC [wordsTheory.WORD_ADD_0] >>
      irule st_mem_out >> rpt strip_tac >>
      qpat_x_assum `in_bounds _ _ _` (strip_assume_tac o REWRITE_RULE [in_bounds_def]) >>
      `ea s b imm + j < p.mem_size` by decide_tac >>
      qpat_x_assum `!k. k < p.mem_size ==> _` (qspec_then `ea s b imm + j` mp_tac) >>
      qpat_x_assum `x = _` SUBST1_TAC >> qpat_x_assum `ea s b imm + j < _` (fn th => REWRITE_TAC [th, addr_shift2]))
  >> rpt strip_tac >> qpat_x_assum `!r. ~scratch r ==> ms'.gpr r = _` (qspec_then `r` mp_tac) >>
     qpat_x_assum `!r. ~scratch r ==> ms2.gpr r = _` (qspec_then `r` mp_tac) >> asm_rewrite_tac [] >> simp []
QED
