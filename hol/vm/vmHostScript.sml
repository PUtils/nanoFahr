(* What the host calls need beyond vmStep: calling has_cap, copy and zero from vm_step, the byte arrays a foreign call reads and writes,
   and the foreign call itself, which under host_ok always returns. *)
Theory vmHost
Ancestors
  panSem panLang vmProg machine arith helpers calls hostFuns vmStep
Libs
  preamble wordsLib blastLib

(* ---- Calls ---- *)

local
  val ss = [lookup_code_def, vm_code_def, FLOOKUP_FUPDATE_LIST, ALOOKUP_def, shape_of_def]
  fun mk_mlstring s = ``strlit ^(stringSyntax.fromMLstring s)``
in
  fun lookup name n =
    let val vs = List.tabulate (n, fn i => mk_var ("a" ^ Int.toString i, ``:word64``))
        val args = listSyntax.mk_list (map (fn v => ``ValWord ^v``) vs, ``:64 v``)
    in SIMP_CONV (srw_ss()) ss ``lookup_code vm_code ^(mk_mlstring name) ^args`` |> SIMP_RULE (srw_ss()) [FUPDATE_LIST_THM] |> GEN_ALL end
end;
val lookup_has_cap = save_thm ("lookup_has_cap", lookup "has_cap" 3);
val lookup_copy = save_thm ("lookup_copy", lookup "copy" 3);
val lookup_zero = save_thm ("lookup_zero", lookup "zero" 2);

Theorem locals_same[local]:
  ((t : ('a, 'b) panSem$state) with <| locals := t.locals; memory := m; clock := c |>) = (t with <| memory := m; clock := c |>) /\
  ((t : ('a, 'b) panSem$state) with <| locals := t.locals; clock := c |>) = (t with clock := c)
Proof
  simp[panSemTheory.state_component_equality]
QED

(* has_cap takes a tick for each entry of the table, and one for the call. *)
Theorem call_has_cap:
  t.code = vm_code /\ t.clock <> 0 /\ LENGTH caps <= t.clock - 1 /\ LENGTH caps < 2 ** 64 /\
  eval t e1 = SOME (ValWord tb) /\ eval t e2 = SOME (ValWord (n2w (LENGTH caps))) /\ eval t e3 = SOME (ValWord cap) /\
  (!j. j < LENGTH caps ==> tb + (n2w j << 3) IN t.memaddrs /\ t.memory (tb + (n2w j << 3)) = Word (EL j caps)) ==>
  evaluate (DecCall rt One «has_cap» [e1; e2; e3] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (if MEM cap caps then 1w else 0w)) (t with clock := t.clock - 1 - LENGTH caps)))
Proof
  rpt strip_tac >>
  qspec_then `dec_clock t with locals := FEMPTY |+ («t», ValWord tb) |+ («n», ValWord (n2w (LENGTH caps))) |+ («cap», ValWord cap)`
    mp_tac (Q.GEN `t` has_cap_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >>
  simp[evaluate_def, OPT_MMAP_def, lookup_has_cap, FUPDATE_LIST_THM, fix_clock_def, shape_of_def] >>
  fs[dec_clock_def, locals_same]
QED

(* copy and zero take a tick for each byte, and one for the call, and leave memory as bytes_st says. *)
Theorem call_zero:
  t.code = vm_code /\ t.clock <> 0 /\ n <= t.clock - 1 /\ n < 2 ** 64 /\
  eval t e1 = SOME (ValWord dst) /\ eval t e2 = SOME (ValWord (n2w n)) /\
  (!j. j < n ==> mem_load_byte t.memory t.memaddrs t.be (dst + n2w j) <> NONE) ==>
  evaluate (DecCall rt One «zero» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w)
                       (t with <| clock := t.clock - 1 - n; memory := bytes_st t.memory t.memaddrs t.be dst (K 0w) n |>)))
Proof
  rpt strip_tac >>
  qspec_then `dec_clock t with locals := FEMPTY |+ («dst», ValWord dst) |+ («n», ValWord (n2w n))`
    (mp_tac o Q.INST [`dst` |-> `dst`, `n` |-> `n`]) (Q.GEN `t` zero_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >>
  simp[evaluate_def, OPT_MMAP_def, lookup_zero, FUPDATE_LIST_THM, fix_clock_def, shape_of_def] >>
  fs[dec_clock_def, locals_same]
QED

Theorem call_copy:
  t.code = vm_code /\ t.clock <> 0 /\ n <= t.clock - 1 /\ n < 2 ** 64 /\
  eval t e1 = SOME (ValWord dst) /\ eval t e2 = SOME (ValWord src) /\ eval t e3 = SOME (ValWord (n2w n)) /\
  (!j. j < n ==> mem_load_byte t.memory t.memaddrs t.be (dst + n2w j) <> NONE) /\
  (!j. j < n ==> mem_load_byte t.memory t.memaddrs t.be (src + n2w j) = SOME (bs j)) /\
  (!j j'. j < n /\ j' < n ==> src + n2w j <> dst + n2w j') ==>
  evaluate (DecCall rt One «copy» [e1; e2; e3] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w)
                       (t with <| clock := t.clock - 1 - n; memory := bytes_st t.memory t.memaddrs t.be dst bs n |>)))
Proof
  rpt strip_tac >>
  qspec_then `dec_clock t with locals := FEMPTY |+ («dst», ValWord dst) |+ («src», ValWord src) |+ («n», ValWord (n2w n))`
    mp_tac (Q.GEN `t` copy_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >>
  simp[evaluate_def, OPT_MMAP_def, lookup_copy, FUPDATE_LIST_THM, fix_clock_def, shape_of_def] >>
  fs[dec_clock_def, locals_same]
QED

(* ---- Byte arrays ---- *)

Theorem read_bytearray_bytes:
  !n a f. (!i. i < n ==> mem_load_byte M dm be (a + n2w i) = SOME (f i)) ==>
          read_bytearray a n (mem_load_byte M dm be) = SOME (GENLIST f n)
Proof
  Induct >> rw[miscTheory.read_bytearray_def] >>
  first_assum (qspec_then `0` mp_tac) >> impl_tac >- simp[] >> simp_tac (srw_ss()) [] >> disch_then SUBST1_TAC >>
  first_x_assum (qspecl_then [`a + 1w`, `\i. f (i + 1)`] mp_tac) >>
  impl_tac >- (rpt strip_tac >> first_x_assum (qspec_then `i + 1` mp_tac) >> simp[GSYM word_add_n2w]) >>
  simp[GENLIST_CONS, combinTheory.o_DEF, ADD1]
QED

Theorem store_byte_ok[local]:
  mem_load_byte m dm be w <> NONE ==> mem_store_byte m dm be (w:word64) b = SOME (st_byte m dm be w b)
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[]
QED

Theorem readable_st_byte[local]:
  (mem_load_byte (st_byte m dm be (w:word64) b) dm be u = NONE) <=> (mem_load_byte m dm be u = NONE)
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM] >>
  every_case_tac >> gvs[]
QED

Theorem load_st_byte[local]:
  mem_load_byte m dm be w <> NONE ==>
  mem_load_byte (st_byte m dm be (w:word64) b) dm be u = if u = w then SOME b else mem_load_byte m dm be u
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM] >>
  `good_dimindex (:64)` by EVAL_TAC >> gvs[miscTheory.good_dimindex_get_byte_set_byte] >>
  every_case_tac >> gvs[] >> metis_tac[miscTheory.get_byte_set_byte_diff]
QED

Theorem word_st_byte[local]:
  byte_align w <> x ==> st_byte m dm be (w:word64) b x = m x
Proof
  rw[st_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM]
QED

Theorem addr_suc[local]:
  (a : word64) + 1w + n2w i = a + n2w (i + 1)
Proof
  rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp[]
QED

(* write_bytearray stores the last byte first; it never changes which bytes are readable. *)
Theorem write_bytearray_readable:
  !bs (a:word64) u. (mem_load_byte (write_bytearray a bs m dm be) dm be u = NONE) <=> (mem_load_byte m dm be u = NONE)
Proof
  Induct >> rw[write_bytearray_def] >>
  Cases_on `mem_store_byte (write_bytearray (a + 1w) bs m dm be) dm be a h` >> simp[] >>
  `x = st_byte (write_bytearray (a + 1w) bs m dm be) dm be a h` by simp[st_byte_def] >> simp[readable_st_byte]
QED

Theorem write_bytearray_word:
  !bs (a:word64) x. (!i. i < LENGTH bs ==> byte_align (a + n2w i) <> x) ==> write_bytearray a bs m dm be x = m x
Proof
  Induct >> rw[write_bytearray_def] >>
  Cases_on `mem_store_byte (write_bytearray (a + 1w) bs m dm be) dm be a h` >> simp[] >>
  `x' = st_byte (write_bytearray (a + 1w) bs m dm be) dm be a h` by simp[st_byte_def] >>
  `byte_align a <> x` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >> simp[word_st_byte] >>
  first_x_assum irule >> rpt strip_tac >> first_x_assum (qspec_then `i + 1` mp_tac) >> fs[addr_suc]
QED

Theorem write_bytearray_store[local]:
  (!i. i < SUC (LENGTH bs) ==> mem_load_byte m dm be ((a:word64) + n2w i) <> NONE) ==>
  mem_store_byte (write_bytearray (a + 1w) bs m dm be) dm be a h = SOME (st_byte (write_bytearray (a + 1w) bs m dm be) dm be a h)
Proof
  strip_tac >> irule store_byte_ok >> simp[write_bytearray_readable] >> first_x_assum (qspec_then `0` mp_tac) >> simp[]
QED

Theorem write_bytearray_other:
  !bs (a:word64) u. (!i. i < LENGTH bs ==> mem_load_byte m dm be (a + n2w i) <> NONE) /\ (!i. i < LENGTH bs ==> u <> a + n2w i) ==>
    mem_load_byte (write_bytearray a bs m dm be) dm be u = mem_load_byte m dm be u
Proof
  Induct >> rw[write_bytearray_def] >> simp[write_bytearray_store] >>
  `mem_load_byte (write_bytearray (a + 1w) bs m dm be) dm be a <> NONE` by
    (simp[write_bytearray_readable] >> qpat_assum `!i. _ ==> mem_load_byte _ _ _ _ <> NONE` (qspec_then `0` mp_tac) >>
     simp_tac (srw_ss()) []) >>
  `u <> a` by (qpat_assum `!i. _ ==> u <> _` (qspec_then `0` mp_tac) >> simp_tac (srw_ss()) []) >>
  simp[load_st_byte] >> qpat_x_assum `!a u. _` irule >> rpt strip_tac >>
  FIRST [qpat_x_assum `!i. _ ==> mem_load_byte _ _ _ _ <> NONE` (qspec_then `i + 1` mp_tac) >> fs[addr_suc] >> NO_TAC,
         qpat_x_assum `!i. _ ==> u <> _` (qspec_then `i + 1` mp_tac) >> fs[addr_suc] >> NO_TAC]
QED

Theorem write_bytearray_inside:
  !bs (a:word64) i. LENGTH bs < 2 ** 64 /\ (!i. i < LENGTH bs ==> mem_load_byte m dm be (a + n2w i) <> NONE) /\ i < LENGTH bs ==>
    mem_load_byte (write_bytearray a bs m dm be) dm be (a + n2w i) = SOME (EL i bs)
Proof
  Induct >> rw[write_bytearray_def] >> simp[write_bytearray_store] >>
  `mem_load_byte (write_bytearray (a + 1w) bs m dm be) dm be a <> NONE` by
    (simp[write_bytearray_readable] >> first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  simp[load_st_byte] >> Cases_on `i` >> simp[] >>
  `a + n2w (SUC n) = (a + 1w) + n2w n` by simp[addr_suc, ADD1] >> pop_assum SUBST1_TAC >>
  qpat_x_assum `!a i. _` irule >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!i. i < SUC _ ==> _ <> NONE` (qspec_then `i + 1` mp_tac) >> simp[GSYM addr_suc]
QED

(* ---- The foreign call ---- *)

(* Under host_ok a call to @host or @hostio always returns: the buffer gets the oracle's answer, the FFI state moves on, and the oracle,
   so host_ok, is unchanged. *)
Theorem ext_call:
  eval t e1 = SOME (ValWord a1) /\ eval t e2 = SOME (ValWord l1) /\ eval t e3 = SOME (ValWord a2) /\ eval t e4 = SOME (ValWord l2) /\
  read_bytearray a1 (w2n l1) (mem_load_byte t.memory t.memaddrs t.be) = SOME conf /\
  read_bytearray a2 (w2n l2) (mem_load_byte t.memory t.memaddrs t.be) = SOME buf /\
  host_ok t.ffi.oracle /\ (nm = «host» \/ nm = «hostio») ==>
  ?st' bs'. call_FFI t.ffi (ExtCall nm) conf buf = FFI_return st' bs' /\ LENGTH bs' = LENGTH buf /\ st'.oracle = t.ffi.oracle /\
    evaluate (ExtCall nm e1 e2 e3 e4, t) = (NONE, t with <| memory := write_bytearray a2 bs' t.memory t.memaddrs t.be; ffi := st' |>)
Proof
  strip_tac >> fs[host_ok_def] >>
  first_x_assum (qspecl_then [`nm`, `t.ffi.ffi_state`, `conf`, `buf`] mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
  simp[evaluate_def, ffiTheory.call_FFI_def] >> rw[] >> gvs[]
QED

(* Under host_ok, @host and @hostio return, with as many bytes as they were given, and leave the oracle as it was. *)
Theorem host_ffi:
  host_ok st.oracle /\ (nm = «host» \/ nm = «hostio») ==>
  ?st' bs'. call_FFI st (ExtCall nm) conf buf = FFI_return st' bs' /\ LENGTH bs' = LENGTH buf /\ st'.oracle = st.oracle
Proof
  strip_tac >> fs[host_ok_def] >> first_x_assum (qspecl_then [`nm`, `st.ffi_state`, `conf`, `buf`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >> simp[ffiTheory.call_FFI_def] >> rw[] >> gvs[]
QED

Theorem le8_0:
  le8 0w = REPLICATE 8 0w
Proof
  EVAL_TAC
QED

(* ---- What the word call gives the host ---- *)

Theorem rb_num[local]:
  0 < n ==> read_bytearray (a:word64) n g =
     case g a of NONE => NONE | SOME b => case read_bytearray (a + 1w) (n - 1) g of NONE => NONE | SOME bs => SOME (b :: bs)
Proof
  Cases_on `n` >> simp[miscTheory.read_bytearray_def]
QED

Theorem stores_n[local]:
  0 < n ==> stores m dm be (a:word64) v k n = stores (st_byte m dm be (a + n2w k) (byte_of v k)) dm be a v (k + 1) (n - 1)
Proof
  Cases_on `n` >> simp[stores_def]
QED

Theorem addr_ne2[local]:
  ((a:word64) = a + c <=> c = 0w) /\ (a + c = a <=> c = 0w)
Proof
  BBLAST_TAC
QED

val apart_tac =
  qpat_assum `!j j'. j < 24 /\ j' < 8 ==> _` (fn th =>
     assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPECL [`0`, `0`] th)) >>
     assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC `0` th)) >>
     assume_tac (SIMP_RULE (srw_ss()) [] (Q.GEN `j` (Q.SPECL [`j`, `0`] th))));
val zero_inst_tac =
  qpat_assum `!j. j < 24 ==> mem_load_byte _ _ _ _ <> NONE` (fn th => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC `0` th))) >>
  qpat_assum `!j. j < 8 ==> mem_load_byte _ _ _ _ <> NONE` (fn th => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC `0` th)));

(* The 24 bytes @host reads, after the VM's four stores: the capability, r1 and r2, low byte first; and the 8 zero bytes of the answer
   buffer. Every address is concrete, so both reads are worked out byte by byte. *)
Theorem host_word_args:
  (!j. j < 24 ==> mem_load_byte M dm be (sb + n2w j) <> NONE) /\ (!j. j < 8 ==> mem_load_byte M dm be (ob + n2w j) <> NONE) /\
  (!j j'. j < 24 /\ j' < 8 ==> sb + n2w j <> ob + n2w j') ==>
  let M' = stores (stores (stores (stores M dm be sb v1 0 8) dm be (sb + 8w) v2 0 8) dm be (sb + 16w) v3 0 8) dm be ob 0w 0 8 in
  read_bytearray sb 24 (mem_load_byte M' dm be) = SOME (le8 v1 ++ le8 v2 ++ le8 v3) /\
  read_bytearray ob 8 (mem_load_byte M' dm be) = SOME (le8 0w)
Proof
  strip_tac >> apart_tac >> zero_inst_tac >> simp_tac std_ss [LET_THM] >>
  simp[rb_num, miscTheory.read_bytearray_def, stores_n, stores_def, load_st_byte, readable_st_byte, le8_def, addr_ne2,
       WORD_EQ_ADD_LCANCEL]
QED

(* No byte of one scratch buffer is a byte of the other. *)
Theorem sb_ob_apart:
  layout k r m c h dm p ==> !j j'. j < 24 + p.io_cap /\ j' < 16 + p.io_cap ==> h.sb + n2w j <> h.ob + n2w j'
Proof
  rw[layout_def] >> strip_tac >>
  qpat_x_assum `!j. j < _ + 24 ==> _ /\ _` (qspec_then `j` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `!j'. _` (qspec_then `j'` mp_tac) >> impl_tac >- simp[] >> simp[]
QED

Theorem off_add[local]:
  (a:word64) + n2w d + n2w k = n2w (k + d) + a
Proof
  SRW_TAC [wordsLib.WORD_ARITH_ss] [GSYM wordsTheory.word_add_n2w]
QED

(* A word holding none of the scratch bytes is untouched by the word call's stores and the host's answer. *)
Theorem host_word_frame:
  (!j. j < 24 ==> byte_align (sb + n2w j) <> x) /\ (!j. j < 8 ==> byte_align (ob + n2w j) <> x) /\ LENGTH bs = 8 ==>
  write_bytearray ob bs (stores (stores (stores (stores M dm be sb v1 0 8) dm be (sb + 8w) v2 0 8) dm be (sb + 16w) v3 0 8)
                                dm be ob 0w 0 8) dm be x = M x
Proof
  strip_tac >> DEP_REWRITE_TAC [write_bytearray_word] >> conj_tac
  >- (rpt strip_tac >> qpat_x_assum `!j. j < 8 ==> _` (qspec_then `i` mp_tac) >> fs[]) >>
  DEP_REWRITE_TAC [stores_word] >> rpt conj_tac >> rpt strip_tac >>
  FIRST [qpat_x_assum `!j. j < 8 ==> _` (qspec_then `i` mp_tac) >> fs[] >> NO_TAC,
         qpat_x_assum `!j. j < 24 ==> _` (qspec_then `i` mp_tac) >> fs[] >> NO_TAC,
         qpat_x_assum `!j. j < 24 ==> _` (qspec_then `i + 8` mp_tac) >> fs[off_add] >> ONCE_REWRITE_TAC [WORD_ADD_COMM] >> simp[] >> NO_TAC,
         qpat_x_assum `!j. j < 24 ==> _` (qspec_then `i + 16` mp_tac) >> fs[off_add] >> ONCE_REWRITE_TAC [WORD_ADD_COMM] >> simp[] >> NO_TAC]
QED

(* ---- The machine's side of a word call ---- *)

Theorem host_step:
  s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\ fetch p s.pc = SOME (Host cap) ==>
  step fo host p s w =
    if p.granted cap then
      (let (ret, w') = host.h_word cap (s.regs 1) (s.regs 2) w in
       (goto p (set_reg s.regs 0 ret) s.mem (s with fuel := s.fuel - 1) (s.pc + 1), w'))
    else (s with <| fuel := s.fuel - 1; stat := Trapped BadCap |>, w)
Proof
  rw[step_def, step_cost_1, exec_def] >> pairarg_tac >> simp[]
QED

Theorem fetch_host:
  p.code_byte (8 * pc) = 64w /\ p.code_byte (8 * pc + 1) = 0w /\ p.code_byte (8 * pc + 2) = 0w /\ p.code_byte (8 * pc + 3) = 0w ==>
  fetch p pc = SOME (Host (w2n (imm_of_bytes (p.code_byte (8 * pc + 4)) (p.code_byte (8 * pc + 5)) (p.code_byte (8 * pc + 6))
                                              (p.code_byte (8 * pc + 7)))))
Proof
  strip_tac >> `!k. pc * 8 + k = 8 * pc + k` by simp[] >> simp[fetch_def, LET_THM, module_on_def, decode_def, is_reg_def]
QED

Theorem stores_other[local]:
  k + n <= 8 /\ (!i. i < n ==> mem_load_byte M dm be (a + n2w (k + i)) <> NONE) /\ (!i. i < n ==> u <> a + n2w (k + i)) ==>
  mem_load_byte (stores M dm be (a:word64) v k n) dm be u = mem_load_byte M dm be u
Proof
  strip_tac >> DEP_REWRITE_TAC [stores_load] >> simp[] >> IF_CASES_TAC >> fs[] >> res_tac
QED

(* A byte that is none of the scratch bytes reads the same after the word call's stores and the host's answer. *)
Theorem host_word_bytes:
  (!j. j < 24 ==> mem_load_byte M dm be (sb + n2w j) <> NONE) /\ (!j. j < 8 ==> mem_load_byte M dm be (ob + n2w j) <> NONE) /\
  LENGTH bs = 8 /\ (!j. j < 24 ==> byte_align (sb + n2w j) <> byte_align u) /\ (!j. j < 8 ==> byte_align (ob + n2w j) <> byte_align u) ==>
  mem_load_byte (write_bytearray ob bs (stores (stores (stores (stores M dm be sb v1 0 8) dm be (sb + 8w) v2 0 8) dm be (sb + 16w) v3 0 8)
                                dm be ob 0w 0 8) dm be) dm be u = mem_load_byte M dm be u
Proof
  strip_tac >> `(!j. j < 24 ==> u <> sb + n2w j) /\ (!j. j < 8 ==> u <> ob + n2w j)` by (rw[] >> strip_tac >> fs[] >> res_tac >> fs[]) >>
  DEP_REWRITE_TAC [write_bytearray_other, stores_other] >> simp[readable_stores] >> rpt conj_tac >> rpt strip_tac >>
  FIRST [qpat_x_assum `!j. j < 8 ==> _ <> NONE` (qspec_then `i` mp_tac) >> fs[] >> NO_TAC,
         qpat_x_assum `!j. j < 8 ==> u <> _` (qspec_then `i` mp_tac) >> fs[] >> NO_TAC,
         qpat_x_assum `!j. j < 24 ==> _ <> NONE` (qspec_then `i` mp_tac) >> fs[] >> NO_TAC,
         qpat_x_assum `!j. j < 24 ==> u <> _` (qspec_then `i` mp_tac) >> fs[] >> NO_TAC,
         qpat_x_assum `!j. j < 24 ==> _ <> NONE` (qspec_then `i + 8` mp_tac) >> fs[off_add] >> ONCE_REWRITE_TAC [WORD_ADD_COMM] >> simp[] >> NO_TAC,
         qpat_x_assum `!j. j < 24 ==> u <> _` (qspec_then `i + 8` mp_tac) >> fs[off_add] >> ONCE_REWRITE_TAC [WORD_ADD_COMM] >> simp[] >> NO_TAC,
         qpat_x_assum `!j. j < 24 ==> _ <> NONE` (qspec_then `i + 16` mp_tac) >> fs[off_add] >> ONCE_REWRITE_TAC [WORD_ADD_COMM] >> simp[] >> NO_TAC,
         qpat_x_assum `!j. j < 24 ==> u <> _` (qspec_then `i + 16` mp_tac) >> fs[off_add] >> ONCE_REWRITE_TAC [WORD_ADD_COMM] >> simp[] >> NO_TAC]
QED
