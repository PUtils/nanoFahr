(* Backend B on x86-64 (docs/design/translator.md, "Optimisations, NTL to NTL"): loops whose fuel and bounds are settled on entry.

   The block at the head of a loop that ntlLoop's loop_ok takes starts with a guard: the step is 1, i is below n, every access of the
   n - i trips is in bounds (range_ok, one test per access) and the fuel covers the trips. When all hold, the fuel for every trip is
   taken at once and the trips run with no charge and no check, the bnz going back to the first; after the last, a jmp to the block of
   the exit. When any fails, the block that would otherwise be there runs. ntlLoop's guard_ok says what the guard settles, against run;
   lblock_correct is block_correct for these blocks. *)
Theory x64Loop
Ancestors
  list rich_list machine ntl ntlLoop x64_step x64Step x64Ops x64Check x64Ins x64Block
Libs
  wordsLib blastLib x64_stepLib x64ChainLib

(* ---- The machinery, as in x64Check ---- *)

val more = List.mapPartial (fn ((_, n), (th, _)) =>
  if String.isPrefix "e_" n andalso String.isSuffix "_def" n then SOME th else NONE) (DB.thy "x64");
val () = computeLib.add_funs ([x64Theory.encode_def, x64Theory.rex_prefix_def, x64Theory.not_byte_def, x64Theory.is_rax_def,
  x64Theory.xmm_mem_to_rm_def, x64Theory.encode_sse_binop_def, x64Theory.encode_sse_def, x64Theory.Zsize_width_def] @ more);

val encode_tm = prim_mk_const {Thy = "x64", Name = "encode"};
val jcc_tm = prim_mk_const {Thy = "x64", Name = "e_jcc_rel32"};
fun is_enc t = is_comb t andalso (same_const (rator t) encode_tm orelse same_const (rator t) jcc_tm);
val ENC_CONV =
  DEPTH_CONV (fn t => if is_enc t then (EVAL THENC SIMP_CONV (srw_ss()) [imm32_eqs] THENC EVAL) t else NO_CONV t);

val ms_tm = ``ms : x64_state``;
val s_tm = ``s : x64_state``;

fun inst_vals th =
  let fun one h = case total dest_eq h of
                    SOME (l, r) => if is_var r andalso not (Lib.mem (fst (dest_var r)) ["ms", "s"]) then SOME (r |-> l) else NONE
                  | NONE => NONE
  in INST (List.mapPartial one (hyp th)) th end;

fun inst_asl asl th =
  let fun one h = if null (op_set_diff aconv (free_vars h) [ms_tm]) then NONE
                  else Lib.total (fn () => first (fn a => can (match_term h) a) asl) () |>
                       Option.map (fn a => fst (match_term h a))
  in INST (List.concat (List.mapPartial one (hyp th))) th end;

fun dest_bytes_at t =
  case strip_comb t of
    (c, [_, _, l]) => if fst (dest_const c) = "bytes_at" then SOME (fst (listSyntax.dest_list l)) else NONE
  | _ => NONE
  handle HOL_ERR _ => NONE;

val step_tac : tactic = fn (asl, w) =>
  let val bs = first (fn t => isSome (dest_bytes_at t)) asl |> dest_bytes_at |> valOf
      val th = x64_step bs |> INST [s_tm |-> ms_tm] |> inst_vals |> inst_asl asl |> DISCH_ALL |> PURE_REWRITE_RULE [AND_IMP_INTRO]
  in mp_tac th (asl, w) end;

val into_tac = RULE_ASSUM_TAC (CONV_RULE ENC_CONV) >> CONV_TAC ENC_CONV >> step_tac >>
               (impl_tac >- fs [bytes_at_def, x64_ok_def, GSYM wordsTheory.WORD_ADD_ASSOC]);
val done_tac = disch_then SUBST1_TAC >> simp [x64Theory.x64_state_component_equality, combinTheory.APPLY_UPDATE_THM];

Theorem imm64_bytes[local]:
  !w : word32. (7 >< 0) w = (7 >< 0) (sw2sw w : word64) : word8 /\
               (15 >< 8) w = (15 >< 8) (sw2sw w : word64) : word8 /\
               (23 >< 16) w = (23 >< 16) (sw2sw w : word64) : word8 /\
               (31 >< 24) w = (31 >< 24) (sw2sw w : word64) : word8
Proof
  BBLAST_TAC
QED

(* ---- The instructions the guard adds ---- *)

(* mov rcx, k. *)
Theorem step_movi_rcx:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RCX, sw2sw (k : word32))))) ==>
  NextStateX64 ms = SOME (ms with <| REG := (RCX =+ sw2sw k) ms.REG ; RIP := ms.RIP + 10w |>)
Proof
  strip_tac >> RULE_ASSUM_TAC (CONV_RULE ENC_CONV) >> CONV_TAC ENC_CONV >>
  RULE_ASSUM_TAC (PURE_REWRITE_RULE [imm64_bytes]) >>
  step_tac >> (impl_tac >- fs [bytes_at_def, x64_ok_def, GSYM wordsTheory.WORD_ADD_ASSOC]) >> done_tac
QED

(* add rax, rcx: the carry says the sum does not fit. *)
Theorem step_add_rcx:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zbinop (Zadd, Z64, Zr_rm (RAX, Zr RCX)))) ==>
  ?fl. NextStateX64 ms = SOME (ms with <| EFLAGS := fl ; REG := (RAX =+ ms.REG RAX + ms.REG RCX) ms.REG ; RIP := ms.RIP + 3w |>) /\
       fl Z_CF = SOME (dimword (:64) <= w2n (ms.REG RAX) + w2n (ms.REG RCX))
Proof
  strip_tac >> into_tac >> done_tac
QED

(* mul rcx. *)
Theorem step_mul_rcx:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zmul (Z64, Zr RCX))) ==>
  ?fl. NextStateX64 ms =
       SOME (ms with <| EFLAGS := fl ;
                        REG := (RDX =+ n2w ((w2n (ms.REG RAX) * w2n (ms.REG RCX)) DIV 2 ** 64)) ((RAX =+ ms.REG RAX * ms.REG RCX) ms.REG) ;
                        RIP := ms.RIP + 3w |>)
Proof
  strip_tac >> into_tac >> done_tac
QED

(* test rdx, rdx. *)
Theorem step_test_rdx:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zbinop (Ztest, Z64, Zrm_r (Zr RDX, RDX)))) ==>
  ?fl. NextStateX64 ms = SOME (ms with <| EFLAGS := fl ; RIP := ms.RIP + 3w |>) /\ fl Z_ZF = SOME (ms.REG RDX = 0w)
Proof
  strip_tac >> into_tac >> done_tac
QED

(* cmp r10, rax: the carry says the fuel is below rax. *)
Theorem step_cmp_r10:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zbinop (Zcmp, Z64, Zr_rm (zR10, Zr RAX)))) ==>
  ?fl. NextStateX64 ms = SOME (ms with <| EFLAGS := fl ; RIP := ms.RIP + 3w |>) /\ fl Z_CF = SOME (ms.REG zR10 <+ ms.REG RAX)
Proof
  strip_tac >> into_tac >> done_tac
QED

(* sub r10, rax: the fuel of every trip taken at once. *)
Theorem step_sub_r10:
  x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (Zbinop (Zsub, Z64, Zrm_r (Zr zR10, RAX)))) ==>
  ?fl. NextStateX64 ms = SOME (ms with <| EFLAGS := fl ; REG := (zR10 =+ ms.REG zR10 - ms.REG RAX) ms.REG ; RIP := ms.RIP + 3w |>)
Proof
  strip_tac >> into_tac >> done_tac
QED

(* ---- A trip with no charge and no check ---- *)

(* Which instructions a loop may have, and their code: as in a block, but an access goes straight to memory. *)
Definition fok_def:
  fok ins <=>
    case ins of
    | Li a imm => a < 16
    | Mov a b => a < 16 /\ b < 16
    | Ext f a b => a < 16 /\ b < 16
    | Alu f a b c => a < 16 /\ b < 16 /\ c < 16 /\ alu_ok f
    | Load wd a b imm => a < 16 /\ b < 16
    | Store wd a b imm => a < 16 /\ b < 16
    | Jmp t => T
    | Bnz c t => T
    | _ => F
End

Definition fcode_def:
  fcode vloc ins =
    case ins of
    | Li a imm => enc_all (li_code vloc a imm)
    | Mov a b => enc_all (mov_code vloc a b)
    | Ext f a b => enc_all (ext_code vloc f a b)
    | Alu f a b c => enc_all (alu_code vloc f a b c)
    | Load wd a b imm => enc_all (addr_code vloc b imm ++ load_code vloc wd a)
    | Store wd a b imm => enc_all (addr_code vloc b imm ++ store_code vloc wd a)
    | _ => []
End

(* The VM state with registers and memory rm. *)
Definition with_rm_def:
  with_rm (s : state) rm = s with <| regs := FST rm ; mem := SND rm |>
End

Theorem with_rm_same[local]:
  with_rm s (s.regs, s.mem) = s
Proof
  simp [with_rm_def, state_component_equality]
QED

Theorem with_rm_set[local]:
  with_rm s (set_reg s.regs a v, s.mem) = set_r s a v
Proof
  simp [with_rm_def, set_r_def, state_component_equality]
QED

Theorem with_rm_rm[local]:
  with_rm (with_rm s x) y = with_rm s y
Proof
  simp [with_rm_def, state_component_equality]
QED

(* ---- One instruction of the loop body, with no fuel charge and no bounds check ---- *)

val simple_tac =
  FIRST [drule_all li_code_correct, drule_all mov_code_correct, drule_all ext_code_correct, drule_all alu_code_correct] >>
  strip_tac >> qexists_tac `ms'` >> imp_res_tac nrc_rtc >>
  `!s'. x64_regs vloc s' ms' /\ s'.mem = s.mem /\ s'.fuel = s.fuel ==> x64_rel vloc cx p s' ms' /\ out cx p ms ms'` by
    metis_tac [rel_keeps] >>
  pop_assum (drule_then mp_tac) >> simp [set_r_def] >> strip_tac >>
  asm_rewrite_tac [with_rm_set, GSYM code_len_enc] >> simp [set_r_def] >> metis_tac [wordsTheory.WORD_ADD_COMM];

fun mem_tac th =
  qpat_x_assum `code_at _ _ (_ ++ _)` (strip_assume_tac o REWRITE_RULE [code_at_append]) >>
  drule_all addr_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `x64_rel vloc cx p s ms1` by (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac []) >>
  `ms1.MEM = ms.MEM` by fs [x64_same_def] >>
  `s.regs n0 + sw2sw c = sw2sw c + s.regs n0` by simp [Once wordsTheory.WORD_ADD_COMM] >>
  mp_tac (Q.INST [`ms` |-> `ms1`, `a` |-> `n`, `wd` |-> `w`] th) >>
  impl_tac >- fs [in_bounds_def] >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >- (irule out_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule out_same >> asm_rewrite_tac [])
  >- (asm_rewrite_tac [enc_all_append, listTheory.LENGTH_APPEND, GSYM code_len_enc] >>
      simp [code_len_append, wordsTheory.word_add_n2w])
  >> rfs [with_rm_set, with_rm_def] >>
  `!m. s with <|regs := s.regs; mem := m|> = s with mem := m` by simp [state_component_equality] >> fs [];

Theorem fast_ins:
  fok ins /\ acc_ok p (s.regs, s.mem) ins /\ x64_rel vloc cx p s ms /\ bytes_at ms.MEM ms.RIP (fcode vloc ins) ==>
  ?ms'. RTC x64_next ms ms' /\ out cx p ms ms' /\ ms'.RIP = ms.RIP + n2w (LENGTH (fcode vloc ins)) /\
        x64_rel vloc cx p (with_rm s (eff (s.regs, s.mem) ins)) ms'
Proof
  strip_tac >> `vloc_ok vloc /\ x64_regs vloc s ms /\ x64_ok ms` by fs [x64_rel_def, x64_st_def] >>
  Cases_on `ins` >> fs [fok_def, fcode_def, eff_def, acc_ok_def, GSYM code_at_bytes, code_len_enc] >>
  TRY (qexists_tac `ms` >> simp [out_def, with_rm_same] >> NO_TAC) >> TRY (simple_tac >> NO_TAC)
  >- mem_tac load_at_correct >> mem_tac store_at_correct
QED

Theorem code_safe_app:
  code_safe cx p a (xs ++ ys) ==> code_safe cx p a xs /\ code_safe cx p (a + n2w (LENGTH xs)) ys
Proof
  rw [code_safe_def] >>
  `a + n2w j + n2w (LENGTH xs) = a + n2w (LENGTH xs + j)` by
    (simp [GSYM wordsTheory.word_add_n2w] >> simp [AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]) >>
  pop_assum SUBST1_TAC >> first_x_assum irule >> simp []
QED

Theorem code_safe_sub:
  code_safe cx p base bs /\ sub_at bs h xs ==> code_safe cx p (at base h) xs
Proof
  rw [code_safe_def, sub_at_def, at_def] >> first_x_assum (qspec_then `LENGTH u + j` mp_tac) >>
  simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem fast_seq:
  !is s ms. EVERY fok is /\ okl p is (s.regs, s.mem) /\ x64_rel vloc cx p s ms /\
    bytes_at ms.MEM ms.RIP (FLAT (MAP (fcode vloc) is)) /\ code_safe cx p ms.RIP (FLAT (MAP (fcode vloc) is)) ==>
    ?ms'. RTC x64_next ms ms' /\ out cx p ms ms' /\ ms'.RIP = ms.RIP + n2w (LENGTH (FLAT (MAP (fcode vloc) is))) /\
          x64_rel vloc cx p (with_rm s (FOLDL eff (s.regs, s.mem) is)) ms'
Proof
  Induct >- (rw [] >> qexists_tac `ms` >> simp [out_def, with_rm_same]) >>
  rpt gen_tac >> simp_tac (srw_ss()) [okl_def, bytes_at_append] >> strip_tac >> drule code_safe_app >> strip_tac >>
  drule_all fast_ins >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  qabbrev_tac `s1 = with_rm s (eff (s.regs, s.mem) h)` >>
  `(s1.regs, s1.mem) = eff (s.regs, s.mem) h` by (qunabbrev_tac `s1` >> rewrite_tac [with_rm_def] >> simp_tac (srw_ss()) []) >>
  `bytes_at ms.MEM ms1.RIP (FLAT (MAP (fcode vloc) is))` by
    (asm_rewrite_tac [] >> once_rewrite_tac [wordsTheory.WORD_ADD_COMM] >> asm_rewrite_tac []) >>
  `code_safe cx p ms1.RIP (FLAT (MAP (fcode vloc) is))` by asm_rewrite_tac [] >>
  `bytes_at ms1.MEM ms1.RIP (FLAT (MAP (fcode vloc) is))` by metis_tac [bytes_out] >>
  first_x_assum (qspecl_then [`s1`, `ms1`] mp_tac) >> impl_tac >- (asm_rewrite_tac [] >> fs []) >>
  asm_rewrite_tac [] >> disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >- (irule out_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
  >- (asm_rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> MATCH_ACCEPT_TAC wordsTheory.WORD_ADD_COMM)
  >> qunabbrev_tac `s1` >> full_simp_tac bool_ss [with_rm_rm]
QED

(* ---- The guard's code ---- *)

(* Pieces of straight-line code, or a jne, jb or jae to the fallback f. *)
Datatype:
  gp = GB (instruction list) | GNE | GBL | GAE
End

Definition gcond_def:
  gcond GNE = Z_NE /\ gcond GBL = Z_B /\ gcond GAE = Z_NB /\ gcond (GB is) = Z_ALWAYS
End

Definition glen_def:
  glen (GB is) = LENGTH (enc_all is) /\ glen GNE = 6n /\ glen GBL = 6 /\ glen GAE = 6
End

Definition plen_def:
  plen ps = SUM (MAP glen ps)
End

Definition lay_def:
  lay a f [] = [] /\
  lay a f (g :: ps) =
    (case g of GB is => enc_all is | _ => jcc (gcond g) (rel (a + 6) f)) ++ lay (a + glen g) f ps
End

Theorem lay_len:
  !ps a f. LENGTH (lay a f ps) = plen ps
Proof
  Induct >> simp [lay_def, plen_def] >> Cases >> simp [glen_def, gcond_def, jcc_len, GSYM plen_def]
QED

Theorem lay_append:
  !A B a. lay a f (A ++ B) = lay a f A ++ lay (a + plen A) f B
Proof
  Induct >> simp [lay_def, plen_def] >> simp [GSYM plen_def, arithmeticTheory.ADD_ASSOC]
QED

(* rax := n - i. *)
Definition nt_code_def:
  nt_code vloc l = [ld RAX (vloc l.ln); Zbinop (Zsub, Z64, Zr_rm (RAX, loc_rm (vloc l.li)))]
End

Definition movc_def:
  movc (k : num) = Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RCX, sw2sw (n2w k : word32)))
End

Definition addc_def:
  addc = Zbinop (Zadd, Z64, Zr_rm (RAX, Zr RCX))
End

Definition testd_def:
  testd = Zbinop (Ztest, Z64, Zrm_r (Zr RDX, RDX))
End

Definition wd_of_def:
  wd_of (n : num) = if n = 1 then W8 else if n = 2 then W16 else if n = 4 then W32 else W64
End

(* The step is 1; i is below n. *)
Definition g_head_def:
  g_head vloc l =
    [GB [ld RAX (vloc l.ls); cmpi 1]; GNE;
     GB [ld RAX (vloc l.li); Zbinop (Zcmp, Z64, Zr_rm (RAX, loc_rm (vloc l.ln)))]; GAE]
End

(* One access, over all the trips: rax := its base + (nt - 1 + d) * its step + imm, with no carry, then below the width's limit. *)
Definition g_chk_def:
  g_chk vloc l (b, eo, d, im, n) =
    (case eo of
       NONE => [GB [ld RAX (vloc b)]]
     | SOME e =>
         [GB (nt_code vloc l ++ (if d then [] else [Zbinop (Zadd, Z64, Zrm_i (Zr RAX, sw2sw (0xFFFFFFFFw : word32)))]) ++
              [Zmul (Z64, loc_rm (vloc e)); testd]); GNE;
          GB [ld RCX (vloc b); addc]; GBL]) ++
    [GB [movc im; addc]; GBL; GB [cmp_lim (wd_of n)]; GAE]
End

(* The fuel for nt trips of L instructions, taken at once. *)
Definition g_fuel_def:
  g_fuel vloc l L =
    [GB (nt_code vloc l ++ [movc L; Zmul (Z64, Zr RCX); testd]); GNE;
     GB [Zbinop (Zcmp, Z64, Zr_rm (zR10, Zr RAX))]; GBL;
     GB [Zbinop (Zsub, Z64, Zrm_r (Zr zR10, RAX))]]
End

Definition guard_ps_def:
  guard_ps vloc l cks L = g_head vloc l ++ FLAT (MAP (g_chk vloc l) cks) ++ g_fuel vloc l L
End

(* ---- Running the guard ---- *)

Definition reach_def:
  reach ms P <=> ?ms'. RTC x64_next ms ms' /\ P ms'
End

Theorem reach_next:
  NextStateX64 ms = SOME ms1 ==> reach ms1 P ==> reach ms P
Proof
  rw [reach_def] >> qexists_tac `ms'` >> simp [] >> irule rtc_step >> qexists_tac `ms1` >> simp [x64_next_def]
QED

Theorem reach_now:
  P ms ==> reach ms P
Proof
  rw [reach_def] >> qexists_tac `ms` >> simp []
QED


Theorem glens:
  LENGTH (encode (Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RCX, sw2sw (k : word32))))) = 10 /\
  LENGTH (encode (Zbinop (Zadd, Z64, Zr_rm (RAX, Zr RCX)))) = 3 /\
  LENGTH (encode (Zmul (Z64, Zr RCX))) = 3 /\
  LENGTH (encode (Zbinop (Ztest, Z64, Zrm_r (Zr RDX, RDX)))) = 3 /\
  LENGTH (encode (Zbinop (Zcmp, Z64, Zr_rm (zR10, Zr RAX)))) = 3 /\
  LENGTH (encode (Zbinop (Zsub, Z64, Zrm_r (Zr zR10, RAX)))) = 3
Proof
  CONV_TAC ENC_CONV >> simp []
QED

Definition gflag_def:
  gflag GNE = Z_ZF /\ gflag GBL = Z_CF /\ gflag GAE = Z_CF /\ gflag (GB is) = Z_CF
End

Definition gtaken_def:
  gtaken GNE b = ~b /\ gtaken GBL b = b /\ gtaken GAE b = ~b /\ gtaken (GB is) b = F
End

Theorem lay_gb:
  bytes_at m (at base a) (lay a f (GB is :: ps)) <=>
  code_at m (at base a) is /\ bytes_at m (at base (a + code_len is)) (lay (a + code_len is) f ps)
Proof
  simp [lay_def, glen_def, bytes_at_append, code_at_bytes, at_add, code_len_enc]
QED

Theorem lay_j:
  (g = GNE \/ g = GBL \/ g = GAE) ==>
  (bytes_at m (at base a) (lay a f (g :: ps)) <=>
   bytes_at m (at base a) (jcc (gcond g) (rel (a + 6) f)) /\ bytes_at m (at base (a + 6)) (lay (a + 6) f ps))
Proof
  rw [] >> simp [lay_def, glen_def, gcond_def, bytes_at_append, jcc_len, at_add]
QED

Theorem rel_loc:
  x64_rel vloc cx p s ms /\ b < 16 ==> loc_ok (vloc b) /\ loc_val ms (vloc b) = s.regs b
Proof
  strip_tac >> `vloc_ok vloc /\ x64_regs vloc s ms` by fs [x64_rel_def, x64_st_def] >> fs [vloc_ok_def, x64_regs_def]
QED

Theorem same_refl:
  x64_ok ms ==> x64_same ms ms
Proof
  rw [x64_same_def]
QED

Theorem rel_loc2:
  x64_rel vloc cx p s ms ==> !b. b < 16 ==> loc_ok (vloc b) /\ loc_val ms (vloc b) = s.regs b
Proof
  metis_tac [rel_loc]
QED

Theorem jmp_tgt:
  a + 6 < 2 ** 31 /\ f < 2 ** 31 ==>
  at base a + 6w + sw2sw (rel (a + 6) f) = at base f /\ at base a + 6w = at base (a + 6) /\
  sw2sw (rel (a + 6) f) + at base (a + 6) = at base f
Proof
  strip_tac >> `at base a + 6w = at base (a + 6)` by rewrite_tac [GSYM at_add] >> asm_rewrite_tac [] >>
  `at base (a + 6) + sw2sw (rel (a + 6) f) = at base f` by (irule at_rel >> simp []) >>
  asm_rewrite_tac [] >> once_rewrite_tac [wordsTheory.WORD_ADD_COMM] >> asm_rewrite_tac []
QED

Theorem reach_jmp:
  (g = GNE \/ g = GBL \/ g = GAE) /\ x64_ok ms /\ ms.RIP = at base a /\
  bytes_at ms.MEM ms.RIP (jcc (gcond g) (rel (a + 6) f)) /\ a + 6 < 2 ** 31 /\ f < 2 ** 31 /\
  ms.EFLAGS (gflag g) = SOME b /\
  (gtaken g b ==> reach (ms with RIP := at base f) P) /\
  (~gtaken g b ==> reach (ms with RIP := at base (a + 6)) P) ==> reach ms P
Proof
  strip_tac >> mp_tac (Q.INST [`base` |-> `base`] jmp_tgt) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  rw [] >> fs [gcond_def, gflag_def, gtaken_def] >>
  FIRST [drule_all step_jne, drule_all step_jb, drule_all step_jae] >> strip_tac >>
  pop_assum (fn t => irule (MATCH_MP reach_next t)) >>
  Cases_on `b` >> asm_rewrite_tac [] >> fs []
QED

Theorem reach_name:
  (!v. v = ms1 ==> reach v P) ==> reach ms1 P
Proof
  metis_tac []
QED

Theorem same_rip:
  x64_same ms X ==> x64_same ms (X with RIP := pc)
Proof
  rw [x64_same_def, x64_ok_def] >> fs [x64_ok_def]
QED

val rip_c = ``x64_state_RIP``;
fun is_rip_eq t = is_eq t andalso (case dest_comb (lhs t) of (c, _) => same_const c rip_c) handle HOL_ERR _ => false;
fun is_bytes_at t = (fst (dest_const (fst (strip_comb t))) = "bytes_at") handle HOL_ERR _ => false;
fun is_rel_of X t = (case strip_comb t of (c, args) => fst (dest_const c) = "x64_rel" andalso aconv (last args) X) handle HOL_ERR _ => false;
fun is_fl_fact t = is_eq t andalso (let val l = lhs t in is_comb l andalso is_var (rator l) end handle HOL_ERR _ => false);
fun is_jcc_bytes t = is_bytes_at t andalso (fst (dest_const (fst (strip_comb (rand t)))) = "jcc" handle HOL_ERR _ => false);
val pss = std_ss ++ simpLib.type_ssfrag ``:x64_state`` ++ simpLib.type_ssfrag ``:Zreg`` ++ simpLib.type_ssfrag ``:Zeflags``;
val vv_tm = ``vv : x64_state``;
val probes = [``vv.REG RAX``, ``vv.REG RCX``, ``vv.REG RDX``, ``vv.REG zR10``, ``vv.REG RSP``, ``vv.RIP``, ``vv.MEM``,
              ``vv.exception``, ``vv.EFLAGS Z_CF``, ``vv.EFLAGS Z_ZF``];
val lnorm = [code_len_def, glens, mem_lens, arithmeticTheory.ADD_0, arithmeticTheory.ADD_ASSOC, at_add];
val lay_ne = Q.INST [`g` |-> `GNE`] lay_j |> SIMP_RULE (srw_ss()) [];
val lay_bl = Q.INST [`g` |-> `GBL`] lay_j |> SIMP_RULE (srw_ss()) [];
val lay_ae = Q.INST [`g` |-> `GAE`] lay_j |> SIMP_RULE (srw_ss()) [];
fun inst_by th fact =
  let val pat = first is_bytes_at (strip_conj (fst (dest_imp (concl th))))
      val (s, ts) = match_term pat fact
  in INST s (INST_TYPE ts th) end;

fun rl_of X asl = MATCH_MP rel_loc2 (ASSUME (first (is_rel_of X) asl));

(* The goal is reach Y P, Y the state after X: name Y v, with what it holds. *)
fun name_tac X : tactic = fn (asl, w) =>
  let val rl = rl_of X asl
      val rip = mk_icomb (rip_c, X)
      val mem = mk_icomb (``x64_state_MEM``, X)
  in (irule reach_name >> gen_tac >> disch_then (fn eq =>
        let val v = lhs (concl eq) in
        (fn (asl, w) =>
           let val ths = eq :: combinTheory.APPLY_UPDATE_THM :: cmp_flags_def :: rl :: map ASSUME (filter is_fl_fact asl)
               val facts = List.mapPartial (fn t => SOME (SIMP_CONV pss ths (subst [vv_tm |-> v] t)) handle HOL_ERR _ => NONE) probes
           in MAP_EVERY assume_tac facts (asl, w) end) >>
        sg `x64_same ^X ^v` >- (rewrite_tac [eq] >> simp [x64_same_def, combinTheory.APPLY_UPDATE_THM] >> fs [x64_ok_def]) >>
        qpat_x_assum `x64_same ms ^X` (fn t => pop_assum (fn t2 => assume_tac (MATCH_MP same_trans (CONJ t t2)) >> assume_tac t2)) >>
        sg `x64_rel vloc cx p s ^v` >- (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac []) >>
        (fn (asl, w) =>
           let val mf = first (fn a => is_eq a andalso aconv (lhs a) ``^v.MEM``) asl
               val rf = first (fn a => is_eq a andalso aconv (lhs a) ``^v.RIP``) asl
               fun later a = is_bytes_at a andalso can (find_term (aconv mem)) a andalso can (find_term (aconv rip)) a
           in RULE_ASSUM_TAC (fn t => if later (concl t) then REWRITE_RULE [GSYM (ASSUME mf), GSYM (ASSUME rf)] t else t) (asl, w)
           end)
        end)) (asl, w)
  end;

fun is_code_at t = (fst (dest_const (fst (strip_comb t))) = "code_at") handle HOL_ERR _ => false;
fun bring_tac X : tactic = fn (asl, w) =>
  let val rip = mk_icomb (rip_c, X)
      val ripths = map ASSUME (filter is_rip_eq asl)
      val rth = REWRITE_CONV (ripths @ lnorm) rip
      val cfs = filter is_code_at asl |> map (REWRITE_RULE lnorm o ASSUME)
      val cf = first (fn th => aconv (rand (rator (concl th))) (rhs (concl rth))) cfs
      val sm = first (fn a => aconv a ``x64_same ms ^X``) asl |> ASSUME |> REWRITE_RULE [x64_same_def]
      val memth = CONJUNCT1 sm
      val cf' = if aconv X ``ms : x64_state`` then REWRITE_RULE [GSYM rth] cf else REWRITE_RULE [GSYM rth, GSYM memth] cf
  in assume_tac cf' (asl, w) end;
fun cstep th : tactic = fn (asl, w) =>
  let val X = rand (rator w)
      val rip = mk_icomb (rip_c, X)
      val have = exists (fn a => is_bytes_at a andalso aconv (rand (rator a)) rip) asl orelse
                 exists (fn a => is_code_at a andalso aconv (rand (rator a)) rip) asl
  in ((if have then ALL_TAC else bring_tac X) >>
      TRY (PAT_X_ASSUM ``code_at (mm : word64 -> word8) ^rip (ii :: iis)`` (strip_assume_tac o REWRITE_RULE [code_at_def, glens, mem_lens])) >>
      (fn (asl, w) =>
         let val fact = first (fn a => is_bytes_at a andalso aconv (rand (rator a)) rip) asl
             val rl = rl_of X asl
         in (mp_tac (inst_by th fact) >> impl_tac >- (rpt conj_tac >> asm_simp_tac (srw_ss()) [x64_ok_def, rl])) (asl, w) end) >>
      strip_tac >> qpat_x_assum `NextStateX64 _ = SOME _` (fn t => irule (MATCH_MP reach_next t)) >> name_tac X) (asl, w)
  end;

(* A jump of the guard at X; leaves the fallback goal, then the fall-through goal. *)
val jstep : tactic = fn (asl, w) =>
  let val X = rand (rator w)
      val rip = mk_icomb (rip_c, X)
      val ripths = map ASSUME (filter is_rip_eq asl)
      val rth = REWRITE_CONV (ripths @ lnorm) rip
      val A = rand (rhs (concl rth))
      val base = rand (rator (rhs (concl rth)))
      val jfacts = filter is_jcc_bytes asl |> map (REWRITE_RULE lnorm o ASSUME)
      val jf = first (fn th => aconv (rand (rator (concl th))) (rhs (concl rth))) jfacts
      val jt = rand (concl jf)
      val g = rand (rand (rator jt))
      val F = rand (rand jt)
      val gfl = EVAL (mk_icomb (``gflag``, g)) |> concl |> rhs
      val fl = first (fn a => is_eq a andalso aconv (lhs a) (mk_comb (mk_icomb (``x64_state_EFLAGS``, X), gfl))) asl
      val b = rand (rhs fl)
      val sm = first (fn a => aconv a ``x64_same ms ^X``) asl |> ASSUME |> REWRITE_RULE [x64_same_def]
      val memth = CONJUNCT1 sm
      val okth = CONJUNCT1 (CONJUNCT2 sm)
      val jf' = if aconv X ``ms : x64_state`` then REWRITE_RULE [GSYM rth] jf else REWRITE_RULE [GSYM rth, GSYM memth] jf
      val th = INST [``g : gp`` |-> g, ``a : num`` |-> A, ``f : num`` |-> F, ``b : bool`` |-> b, ``base : word64`` |-> base,
                     ``ms : x64_state`` |-> X] reach_jmp
      val ant = fst (dest_imp (concl th))
  in (SUBGOAL_THEN ant (fn a => ACCEPT_TAC (MP th a)) >> rpt conj_tac >> TRY (ACCEPT_TAC rth) >> TRY (ACCEPT_TAC jf') >>
      TRY (ACCEPT_TAC okth) >> TRY (simp [gflag_def, gcond_def, ASSUME fl] >> NO_TAC) >> TRY (decide_tac >> NO_TAC) >>
      rpt strip_tac >> TRY (name_tac X)) (asl, w)
  end;

(* The fallback: the goal is reach (X with RIP := at base f) P. *)
val fall_tac : tactic =
  qpat_x_assum `!v. x64_same ms v /\ v.RIP = at base f ==> reach v P` (fn t => assume_tac t >> irule t) >>
  simp [] >> irule same_rip >> first_assum ACCEPT_TAC;

val sw1 = EVAL ``sw2sw (n2w 1 : word32) : word64``;
fun gsetup defs : tactic =
  strip_tac >> `x64_ok ms` by fs [x64_rel_def, x64_st_def] >> drule same_refl >> strip_tac >>
  qpat_x_assum `bytes_at _ _ (lay _ _ _)` mp_tac >>
  asm_rewrite_tac (defs @ [listTheory.APPEND, lay_gb, lay_ne, lay_ae, lay_bl]) >> strip_tac >>
  qpat_x_assum `ms.RIP = _` (fn t => RULE_ASSUM_TAC (REWRITE_RULE [GSYM t]) >> assume_tac t) >>
  RULE_ASSUM_TAC (REWRITE_RULE [ld_def, cmpi_def, x64_ok_def, nt_code_def, movc_def, addc_def, testd_def]) >>
  qpat_x_assum `_ + plen _ < _` (assume_tac o SIMP_RULE (srw_ss()) (defs @ [plen_def, glen_def, enc_all_def, ld_def, cmpi_def,
     nt_code_def, movc_def, addc_def, testd_def, glens, mem_lens]));

Theorem head_run:
  x64_rel vloc cx p s ms /\ ms.RIP = at base a /\ bytes_at ms.MEM ms.RIP (lay a f (g_head vloc l ++ ps)) /\
  a + plen (g_head vloc l) < 2 ** 31 /\ f < 2 ** 31 /\ l.ls < 16 /\ l.li < 16 /\ l.ln < 16 /\
  (!v. x64_same ms v /\ v.RIP = at base f ==> reach v P) /\
  (!v. x64_same ms v /\ v.RIP = at base (a + plen (g_head vloc l)) /\ s.regs l.ls = 1w /\ s.regs l.li <+ s.regs l.ln ==> reach v P) ==>
  reach ms P
Proof
  gsetup [g_head_def] >> cstep step_load >> cstep step_cmpi >> jstep >- fall_tac >> cstep step_load >> cstep step_cmp >>
  jstep >- fall_tac >>
  qpat_x_assum `!v. x64_same ms v /\ v.RIP = at base (_ + _) /\ _ ==> _` irule >> rpt conj_tac
  >- (asm_rewrite_tac [] >> simp [plen_def, g_head_def, glen_def, enc_all_def, ld_def, cmpi_def])
  >> TRY (first_assum ACCEPT_TAC) >> imp_res_tac rel_loc >> fs [gtaken_def, sw1] >> rfs []
QED

Theorem add_nc:
  ~(dimword (:64) <= w2n (a : word64) + w2n b) ==> w2n (a + b) = w2n a + w2n b
Proof
  Cases_on `a` >> Cases_on `b` >> simp [wordsTheory.word_add_n2w]
QED

Theorem lim_lo:
  p.mem_size + 1 < dimword (:64) ==> ((x : word64) <+ n2w (lim p wd) <=> w2n x + width_bytes wd <= p.mem_size)
Proof
  strip_tac >> `lim p wd < dimword (:64)` by (fs [lim_def] >> decide_tac) >>
  asm_simp_tac std_ss [wordsTheory.WORD_LO, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  simp_tac std_ss [lim_def] >> Cases_on `wd` >> simp [width_bytes_def] >> decide_tac
QED

Theorem wd_of_width:
  (n = 1 \/ n = 2 \/ n = 4 \/ n = 8) ==> width_bytes (wd_of n) = n
Proof
  rw [wd_of_def] >> EVAL_TAC
QED

Theorem sub_lo:
  (b : word64) <+ a ==> w2n (a - b) = w2n a - w2n b
Proof
  strip_tac >> irule wordsTheory.word_sub_w2n >> fs [wordsTheory.WORD_LO, wordsTheory.WORD_LS]
QED

Theorem dec_w2n:
  0 < w2n (v : word64) ==> w2n (v + sw2sw (0xFFFFFFFFw : word32)) = w2n v - 1
Proof
  strip_tac >> `sw2sw (0xFFFFFFFFw : word32) = -1w : word64` by EVAL_TAC >> asm_rewrite_tac [GSYM wordsTheory.word_sub_def] >>
  `1w <=+ v` by simp [wordsTheory.WORD_LS] >> drule wordsTheory.word_sub_w2n >> simp []
QED

Theorem sw_small:
  im < 2 ** 31 ==> w2n (sw2sw (n2w im : word32) : word64) = im
Proof
  strip_tac >> `im < 2147483648 /\ im < 4294967296` by fs [] >>
  `im MOD 4294967296 = im /\ im MOD 18446744073709551616 = im` by
    (conj_tac >> irule arithmeticTheory.LESS_MOD >> decide_tac) >>
  simp [wordsTheory.sw2sw_w2w_add, wordsTheory.word_msb_n2w_numeric, wordsTheory.w2w_n2w, wordsTheory.INT_MIN_def,
        wordsTheory.w2n_n2w, bitTheory.BITS_ZERO3]
QED

Theorem mul_hi1:
  w2n (x : word64) * w2n (y : word64) DIV 18446744073709551616 MOD 18446744073709551616 = 0 ==>
  w2n (x * y) = w2n x * w2n y
Proof
  strip_tac >> qspec_then `x` assume_tac wordsTheory.w2n_lt >> qspec_then `y` assume_tac wordsTheory.w2n_lt >> fs [] >>
  `w2n x * w2n y < 18446744073709551616 * 18446744073709551616` by
    (irule arithmeticTheory.LESS_EQ_LESS_TRANS >> qexists_tac `w2n x * 18446744073709551616` >> simp []) >>
  `w2n x * w2n y DIV 18446744073709551616 < 18446744073709551616` by simp [arithmeticTheory.DIV_LT_X] >>
  `w2n x * w2n y DIV 18446744073709551616 = 0` by fs [arithmeticTheory.LESS_MOD] >>
  `w2n x * w2n y < 18446744073709551616` by fs [arithmeticTheory.DIV_EQ_0] >>
  Cases_on `x` >> Cases_on `y` >> fs [wordsTheory.word_mul_n2w]
QED

Theorem chk_tail:
  im < 2 ** 31 /\ width_bytes (wd_of n) = n /\ p.mem_size + 1 < dimword (:64) /\ w2n (x : word64) = t /\
  ~(dimword (:64) <= w2n x + w2n (sw2sw (n2w im : word32) : word64)) /\
  x + sw2sw (n2w im : word32) <+ n2w (lim p (wd_of n)) ==>
  t + im + n <= p.mem_size /\ t + im + n < dimword (:64)
Proof
  strip_tac >> drule add_nc >> drule sw_small >> rpt strip_tac >>
  `w2n (x + sw2sw (n2w im : word32)) + width_bytes (wd_of n) <= p.mem_size` by metis_tac [lim_lo] >>
  rfs [] >> decide_tac
QED

Theorem chk_none:
  im < 2 ** 31 /\ width_bytes (wd_of n) = n /\ p.mem_size + 1 < dimword (:64) /\
  ~(dimword (:64) <= w2n (r b) + w2n (sw2sw (n2w im : word32) : word64)) /\
  r b + sw2sw (n2w im : word32) <+ n2w (lim p (wd_of n)) ==>
  top r nt (b, NONE, d, im, n) <= p.mem_size /\ top r nt (b, NONE, d, im, n) < dimword (:64)
Proof
  strip_tac >> mp_tac (Q.INST [`x` |-> `(r : num -> word64) b`, `t` |-> `w2n ((r : num -> word64) b)`] chk_tail) >> impl_tac >- fs [] >> simp [top_def]
QED

Theorem chk_some_g:
  im < 2 ** 31 /\ width_bytes (wd_of n) = n /\ p.mem_size + 1 < dimword (:64) /\
  w2n (y : word64) = nt - 1 + (if d then 1 else 0) /\
  w2n (r e) * w2n y DIV 18446744073709551616 MOD 18446744073709551616 = 0 /\
  ~(18446744073709551616 <= w2n (r b) + w2n ((r : num -> word64) e * y)) /\
  ~(18446744073709551616 <= w2n (sw2sw (n2w im : word32) : word64) + w2n (r b + r e * y)) /\
  sw2sw (n2w im : word32) + r b + r e * y <+ n2w (lim p (wd_of n)) ==>
  top r nt (b, SOME e, d, im, n) <= p.mem_size /\ top r nt (b, SOME e, d, im, n) < dimword (:64)
Proof
  strip_tac >>
  `w2n (r e * y) = w2n (r e) * w2n y` by (irule mul_hi1 >> first_assum ACCEPT_TAC) >>
  `w2n (r b + r e * y) = w2n (r b) + w2n (r e * y)` by
    (irule add_nc >> rewrite_tac [wordsTheory.dimword_64] >> first_assum ACCEPT_TAC) >>
  `w2n (sw2sw (n2w im : word32) : word64) = im` by (irule sw_small >> first_assum ACCEPT_TAC) >>
  `w2n (sw2sw (n2w im : word32) + (r b + r e * y)) = w2n (sw2sw (n2w im : word32) : word64) + w2n (r b + r e * y)` by
    (irule add_nc >> rewrite_tac [wordsTheory.dimword_64] >> first_assum ACCEPT_TAC) >>
  `w2n (sw2sw (n2w im : word32) + r b + r e * y) + width_bytes (wd_of n) <= p.mem_size` by metis_tac [lim_lo] >>
  `sw2sw (n2w im : word32) + r b + r e * y = sw2sw (n2w im : word32) + (r b + r e * y)` by
    rewrite_tac [wordsTheory.WORD_ADD_ASSOC] >>
  rewrite_tac [top_def, optionTheory.option_case_def] >>
  qabbrev_tac `KK = nt - 1 + (if d then 1 else 0)` >>
  `KK * w2n (r e) = w2n (r e) * KK` by MATCH_ACCEPT_TAC arithmeticTheory.MULT_COMM >>
  `im + (w2n (r b) + w2n (r e) * KK) + n <= p.mem_size` by
    (qpat_x_assum `w2n (sw2sw _ + r b + _) + _ <= _` mp_tac >> asm_rewrite_tac []) >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> qpat_x_assum `p.mem_size + 1 < _` mp_tac >> rewrite_tac [wordsTheory.dimword_64] >> asm_rewrite_tac [] >> decide_tac
QED

(* ---- Which loops ---- *)

(* The registers the loop's variables are in, from its instructions is and its bnz on c: the last write to c is ltu c, i, n, and the
   registers that go up by one add of a register the loop leaves alone. loop_ok checks the rest. *)
Definition adds_def:
  adds is = FLAT (MAP (\i. case i of Alu Add a b e => if a = b then [(a, e)] else [] | _ => []) is)
End

Definition find_lp_def:
  find_lp is c =
    let ks = FILTER (\k. wr (EL k is) = SOME c) (COUNT_LIST (LENGTH is)) in
      if ks = [] then NONE
      else case EL (LAST ks) is of
           | Alu Ltu c' x y =>
               (let ind = FILTER (\xe. ind_ok is (FST xe) (SND xe)) (adds is) in
                  case ALOOKUP ind x of
                  | SOME e => SOME <| li := x ; ls := e ; ln := y ; lc := c ; lk := LAST ks ; lind := ind |>
                  | NONE => NONE)
           | _ => NONE
End

(* What the code needs of a check: registers below 16, an immediate below 2^31, and a width of 1, 2, 4 or 8. *)
Definition ck_ok_def:
  ck_ok ((b, eo, d, im, n) : num # num option # bool # num # num) <=>
    b < 16 /\ im < 2 ** 31 /\ (case eo of NONE => T | SOME e => e < 16) /\ (n = 1 \/ n = 2 \/ n = 4 \/ n = 8)
End

fun gprep defs : tactic =
  `x64_ok ms` by fs [x64_rel_def, x64_st_def] >> drule same_refl >> strip_tac >>
  qpat_x_assum `bytes_at _ _ (lay _ _ _)` mp_tac >>
  asm_rewrite_tac (defs @ [listTheory.APPEND, lay_gb, lay_ne, lay_ae, lay_bl]) >> strip_tac >>
  qpat_x_assum `ms.RIP = _` (fn t => RULE_ASSUM_TAC (REWRITE_RULE [GSYM t]) >> assume_tac t) >>
  RULE_ASSUM_TAC (REWRITE_RULE [ld_def, cmpi_def, x64_ok_def, nt_code_def, movc_def, addc_def, testd_def]) >>
  qpat_x_assum `_ + plen _ < _` (assume_tac o SIMP_RULE (srw_ss()) (defs @ [plen_def, glen_def, enc_all_def, ld_def, cmpi_def,
     nt_code_def, movc_def, addc_def, testd_def, glens, mem_lens]));

val bnd_tac : tactic =
  qpat_x_assum `ck4 = 1 \/ _` kall_tac >> imp_res_tac rel_loc >> fs [gtaken_def] >> rfs [] >>
  `read_mem64 ms.MEM (n2w (lim_off (wd_of ck4)) + ms.REG RSP) = n2w (lim p (wd_of ck4))` by
     (qpat_x_assum `x64_rel vloc cx p s ms` (strip_assume_tac o REWRITE_RULE [x64_rel_def, x64_st_def]) >>
      ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM] >> asm_rewrite_tac []) >>
  mp_tac (Q.INST [`r` |-> `s.regs`, `b` |-> `ck0`, `im` |-> `ck3`, `n` |-> `ck4`, `d` |-> `ck2`,
                  `nt` |-> `w2n (s.regs l.ln) - w2n (s.regs l.li)`] chk_none) >>
  impl_tac >- (rpt conj_tac
   >- simp []
   >- first_assum ACCEPT_TAC
   >- simp []
   >- (qpat_x_assum `~(18446744073709551616 <= _)` mp_tac >> simp [])
   >> `s.regs ck0 + sw2sw (n2w ck3 : word32) = sw2sw (n2w ck3 : word32) + s.regs ck0 : word64` by MATCH_ACCEPT_TAC wordsTheory.WORD_ADD_COMM >>
      qpat_x_assum `sw2sw _ + s.regs ck0 <+ _` mp_tac >>
      qpat_x_assum `read_mem64 ms.MEM _ = n2w (lim p _)` SUBST1_TAC >> strip_tac >> asm_rewrite_tac []) >>
  strip_tac >> simp [];

val flat_tac : tactic =
  qpat_x_assum `bytes_at _ _ (lay _ _ _)`
    (assume_tac o REWRITE_RULE [listTheory.APPEND, listTheory.APPEND_NIL] o BETA_RULE o
     REWRITE_RULE [g_chk_def, optionTheory.option_case_def, nt_code_def]);

fun sbnd_tac d y yfact : tactic =
  `read_mem64 ms.MEM (n2w (lim_off (wd_of ck4)) + ms.REG RSP) = n2w (lim p (wd_of ck4))` by
     (qpat_x_assum `x64_rel vloc cx p s ms` (strip_assume_tac o REWRITE_RULE [x64_rel_def, x64_st_def]) >>
      ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM] >> asm_rewrite_tac []) >>
  yfact >>
  mp_tac (Q.INST [`r` |-> `s.regs`, `b` |-> `ck0`, `e` |-> `x`, `im` |-> `ck3`, `n` |-> `ck4`, `y` |-> y, `d` |-> d,
                  `nt` |-> `w2n (s.regs l.ln) - w2n (s.regs l.li)`] chk_some_g) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp [] >> NO_TAC) >>
     qpat_x_assum `_ <+ read_mem64 _ _` mp_tac >>
     qpat_x_assum `read_mem64 ms.MEM _ = n2w (lim p _)` SUBST1_TAC >> simp []) >>
  strip_tac >> RULE_ASSUM_TAC (REWRITE_RULE [wordsTheory.dimword_64]) >> asm_rewrite_tac [];

val tfact : tactic =
  `w2n (binop_val Zsub (s.regs l.ln) (s.regs l.li)) = w2n (s.regs l.ln) - w2n (s.regs l.li) - 1 + 1` by
     (rewrite_tac [binop_val_def] >>
      mp_tac (Q.INST [`a` |-> `s.regs l.ln`, `b` |-> `s.regs l.li`] sub_lo) >>
      qpat_x_assum `s.regs l.li <+ s.regs l.ln` mp_tac >> rewrite_tac [wordsTheory.WORD_LO] >>
      rpt strip_tac >> rfs [wordsTheory.WORD_LO] >> decide_tac);

val ffact : tactic =
  `w2n (binop_val Zsub (s.regs l.ln) (s.regs l.li) + 0xFFFFFFFFFFFFFFFFw) = w2n (s.regs l.ln) - w2n (s.regs l.li) - 1 + 0` by
     (`(0xFFFFFFFFFFFFFFFFw : word64) = sw2sw (0xFFFFFFFFw : word32)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
      rewrite_tac [binop_val_def] >>
      mp_tac (Q.INST [`a` |-> `s.regs l.ln`, `b` |-> `s.regs l.li`] sub_lo) >>
      mp_tac (Q.INST [`v` |-> `s.regs l.ln - s.regs l.li`] dec_w2n) >>
      qpat_x_assum `s.regs l.li <+ s.regs l.ln` mp_tac >> rewrite_tac [wordsTheory.WORD_LO] >>
      rpt strip_tac >> rfs []);

fun sfin_tac d y yfact : tactic =
  TRY (qpat_x_assum `ck4 = 1 \/ _` kall_tac) >> imp_res_tac rel_loc >> fs [gtaken_def] >> rfs [] >> sbnd_tac d y yfact;

val pass_tac : tactic =
  qpat_x_assum `!v. x64_same ms v /\ v.RIP = at base (_ + _) /\ _ ==> _` irule >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  TRY (asm_rewrite_tac [] >> simp [plen_def, g_chk_def, glen_def, enc_all_def, ld_def, nt_code_def, movc_def, addc_def,
                                   testd_def, glens, mem_lens] >> NO_TAC);

(* One access check: it falls back to f, or passes knowing the access is in bounds on every trip. *)
Theorem chk_run:
  x64_rel vloc cx p s ms /\ ms.RIP = at base a /\ bytes_at ms.MEM ms.RIP (lay a f (g_chk vloc l ck ++ ps)) /\
  a + plen (g_chk vloc l ck) < 2 ** 31 /\ f < 2 ** 31 /\ ck_ok ck /\ l.li < 16 /\ l.ln < 16 /\ s.regs l.li <+ s.regs l.ln /\
  (!v. x64_same ms v /\ v.RIP = at base f ==> reach v P) /\
  (!v. x64_same ms v /\ v.RIP = at base (a + plen (g_chk vloc l ck)) /\
       top s.regs (w2n (s.regs l.ln) - w2n (s.regs l.li)) ck <= p.mem_size /\
       top s.regs (w2n (s.regs l.ln) - w2n (s.regs l.li)) ck < dimword (:64) ==> reach v P) ==> reach ms P
Proof
  rpt strip_tac >> PairCases_on `ck` >>
  qpat_x_assum `ck_ok _` (fn th => MAP_EVERY assume_tac (CONJUNCTS (REWRITE_RULE [ck_ok_def] th))) >>
  `p.mem_size + 1 < dimword (:64)` by fs [x64_rel_def, x64_st_def] >>
  `width_bytes (wd_of ck4) = ck4` by (irule wd_of_width >> asm_rewrite_tac []) >>
  Cases_on `ck1` >> RULE_ASSUM_TAC (REWRITE_RULE [optionTheory.option_case_def])
  >- (gprep [g_chk_def, optionTheory.option_case_def] >> cstep step_load >> cstep step_movi_rcx >> cstep step_add_rcx >>
      jstep >- fall_tac >> cstep step_cmp_lim >> jstep >- fall_tac >>
      qpat_x_assum `!v. x64_same ms v /\ v.RIP = at base (_ + _) /\ _ ==> _` irule >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC) >>
      TRY (asm_rewrite_tac [] >> simp [plen_def, g_chk_def, glen_def, enc_all_def, ld_def, nt_code_def, movc_def, addc_def,
                                       testd_def, glens, mem_lens] >> NO_TAC) >>
      bnd_tac)
  >> RULE_ASSUM_TAC BETA_RULE >> Cases_on `ck2` >> RULE_ASSUM_TAC (REWRITE_RULE [])
  >- (flat_tac >> gprep [g_chk_def, optionTheory.option_case_def] >> cstep step_load >> cstep step_binop >> cstep step_mul >>
      cstep step_test_rdx >> jstep >- fall_tac >> cstep step_load >> cstep step_add_rcx >> jstep >- fall_tac >>
      cstep step_movi_rcx >> cstep step_add_rcx >> jstep >- fall_tac >> cstep step_cmp_lim >> jstep >- fall_tac >> pass_tac >>
      sfin_tac `T` `binop_val Zsub (s.regs l.ln) (s.regs l.li)` tfact)
  >> flat_tac >> gprep [g_chk_def, optionTheory.option_case_def] >> cstep step_load >> cstep step_binop >> cstep step_addi >>
  cstep step_mul >> cstep step_test_rdx >> jstep >- fall_tac >> cstep step_load >> cstep step_add_rcx >> jstep >- fall_tac >>
  cstep step_movi_rcx >> cstep step_add_rcx >> jstep >- fall_tac >> cstep step_cmp_lim >> jstep >- fall_tac >> pass_tac >>
  sfin_tac `F` `binop_val Zsub (s.regs l.ln) (s.regs l.li) + 0xFFFFFFFFFFFFFFFFw` ffact
QED

Theorem plen_append:
  plen (A ++ B) = plen A + plen B
Proof
  simp [plen_def, listTheory.SUM_APPEND]
QED

(* The access checks one after another: they fall back to f, or pass knowing every access is in bounds on every trip. *)
Theorem chks_run:
  !cks a ms.
    x64_rel vloc cx p s ms /\ ms.RIP = at base a /\
    bytes_at ms.MEM ms.RIP (lay a f (FLAT (MAP (g_chk vloc l) cks) ++ ps)) /\
    a + plen (FLAT (MAP (g_chk vloc l) cks)) < 2 ** 31 /\ f < 2 ** 31 /\ EVERY ck_ok cks /\
    l.li < 16 /\ l.ln < 16 /\ s.regs l.li <+ s.regs l.ln /\
    (!v. x64_same ms v /\ v.RIP = at base f ==> reach v P) /\
    (!v. x64_same ms v /\ v.RIP = at base (a + plen (FLAT (MAP (g_chk vloc l) cks))) /\
         range_ok p s.regs (w2n (s.regs l.ln) - w2n (s.regs l.li)) cks ==> reach v P) ==> reach ms P
Proof
  Induct
  >- (rw [range_ok_def, plen_def] >> first_x_assum irule >> fs [] >> irule same_refl >> fs [x64_rel_def, x64_st_def])
  >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `EVERY ck_ok (_ :: _)` (strip_assume_tac o REWRITE_RULE [listTheory.EVERY_DEF]) >>
  qabbrev_tac `X = FLAT (MAP (g_chk vloc l) cks)` >>
  qabbrev_tac `a1 = a + plen (g_chk vloc l h)` >>
  `FLAT (MAP (g_chk vloc l) (h :: cks)) = g_chk vloc l h ++ X` by simp [Abbr `X`] >>
  `plen (FLAT (MAP (g_chk vloc l) (h :: cks))) = plen (g_chk vloc l h) + plen X` by asm_rewrite_tac [plen_append] >>
  `bytes_at ms.MEM (at base a1) (lay a1 f (X ++ ps))` by
    (qpat_x_assum `bytes_at _ _ (lay a f _)` mp_tac >> asm_rewrite_tac [GSYM listTheory.APPEND_ASSOC] >>
     rewrite_tac [Q.SPECL [`g_chk vloc l h`, `X ++ ps`, `a`] lay_append, bytes_at_append, lay_len, at_add] >>
     simp_tac std_ss [Abbr `a1`] >> rpt strip_tac >> asm_rewrite_tac [] >> NO_TAC) >>
  mp_tac (Q.INST [`ck` |-> `h`, `ps` |-> `X ++ ps`] chk_run) >> impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (qpat_x_assum `bytes_at _ _ (lay a f _)` mp_tac >> asm_rewrite_tac [listTheory.APPEND_ASSOC])
      >- (qpat_x_assum `a + plen _ < _` mp_tac >> asm_rewrite_tac [] >> decide_tac)
      >> rpt strip_tac >> first_x_assum (qspecl_then [`a1`, `v`] mp_tac) >> impl_tac
      >- (rpt conj_tac
          >- (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac [])
          >- (qpat_x_assum `v.RIP = _` SUBST1_TAC >> simp [Abbr `a1`])
          >- (`v.MEM = ms.MEM` by fs [x64_same_def] >> pop_assum SUBST1_TAC >> qpat_x_assum `v.RIP = _` SUBST1_TAC >>
              fs [Abbr `a1`])
          >- (qpat_x_assum `a + plen _ < _` mp_tac >> qpat_x_assum `plen (FLAT _) = _` SUBST1_TAC >> simp [Abbr `a1`])
          >> TRY (first_assum ACCEPT_TAC)
          >- (rpt strip_tac >> qpat_x_assum `!v. x64_same ms v /\ v.RIP = at base f ==> _` irule >> asm_rewrite_tac [] >>
              irule same_trans >> qexists_tac `v` >> asm_rewrite_tac [])
          >> rpt strip_tac >> qpat_x_assum `!v. _ /\ _ /\ range_ok _ _ _ (h::cks) ==> _` (qspec_then `v'` mp_tac) >> impl_tac
          >- (rpt conj_tac
              >- (irule same_trans >> qexists_tac `v` >> asm_rewrite_tac [])
              >- (asm_rewrite_tac [] >> simp [Abbr `a1`])
              >> fs [range_ok_def])
          >> simp [])
      >> simp [])
  >> simp []
QED

val trs = GSYM (CONJUNCT2 trips_def);

(* k trips of the loop's code at q, each its fast code then the bnz back to q: the last leaves by the jmp d2. *)
Theorem fast_loop:
  !k s ms.
    fc = FLAT (MAP (fcode vloc) (MAP (ins_at p) qs)) /\
    bc = branch_code vloc c (rel (q + LENGTH fc + LENGTH (test_code vloc c) + 6) q) d2 /\
    EVERY fok (MAP (ins_at p) qs) /\ c < 16 /\ x64_rel vloc cx p s ms /\ ms.RIP = at base q /\
    bytes_at ms.MEM (at base q) (fc ++ bc) /\ code_safe cx p (at base q) (fc ++ bc) /\
    q + LENGTH fc + LENGTH (test_code vloc c) + 11 < 2 ** 31 /\
    0 < k /\ (!j. j < k ==> trip_ok p qs (trips p qs j (s.regs, s.mem))) /\
    (!j. 0 < j /\ j < k ==> FST (trips p qs j (s.regs, s.mem)) c <> 0w) /\ FST (trips p qs k (s.regs, s.mem)) c = 0w ==>
    ?ms'. RTC x64_next ms ms' /\ out cx p ms ms' /\ x64_rel vloc cx p (with_rm s (trips p qs k (s.regs, s.mem))) ms' /\
          ms'.RIP = at base (q + LENGTH fc + LENGTH (test_code vloc c) + 11) + sw2sw d2
Proof
  Induct >- simp [] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `fc = _` (assume_tac o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  qpat_x_assum `bc = _` (assume_tac o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  `trip_ok p qs (s.regs, s.mem)` by
    qpat_assum `!j. j < SUC k ==> _` (fn th => ACCEPT_TAC (SIMP_RULE arith_ss [trips_def] (Q.SPEC `0` th))) >>
  `okl p (MAP (ins_at p) qs) (s.regs, s.mem)` by
    qpat_assum `trip_ok p qs (s.regs, s.mem)` (ACCEPT_TAC o REWRITE_RULE [trip_ok_okl]) >>
  `bytes_at ms.MEM ms.RIP fc /\ bytes_at ms.MEM (at base q + n2w (LENGTH fc)) bc` by
    (qpat_assum `bytes_at _ (at base q) _` (strip_assume_tac o REWRITE_RULE [bytes_at_append]) >> asm_rewrite_tac []) >>
  `code_safe cx p ms.RIP fc` by
    (qpat_assum `code_safe _ _ _ (_ ++ _)` (strip_assume_tac o MATCH_MP code_safe_app) >> asm_rewrite_tac []) >>
  qspecl_then [`MAP (ins_at p) qs`, `s`, `ms`] mp_tac fast_seq >> impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs [Abbr `fc`]) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  qabbrev_tac `s1 = with_rm s (trip p qs (s.regs, s.mem))` >>
  `with_rm s (FOLDL eff (s.regs, s.mem) (MAP (ins_at p) qs)) = s1` by (qunabbrev_tac `s1` >> rewrite_tac [trip_foldl]) >>
  `x64_rel vloc cx p s1 ms1` by (qpat_x_assum `x64_rel _ _ _ (with_rm _ _) ms1` mp_tac >> asm_rewrite_tac []) >>
  `(s1.regs, s1.mem) = trip p qs (s.regs, s.mem)` by simp [Abbr `s1`, with_rm_def] >>
  `ms1.RIP = at base (q + LENGTH fc)` by (qpat_x_assum `ms1.RIP = _` mp_tac >> asm_rewrite_tac [GSYM at_add] >> simp [Abbr `fc`]) >>
  `bytes_at ms1.MEM (at base q) (fc ++ bc)` by (irule bytes_out >> qexistsl_tac [`cx`, `ms`, `p`] >> asm_rewrite_tac []) >>
  `bytes_at ms1.MEM ms1.RIP bc` by
    (qpat_x_assum `bytes_at ms1.MEM _ (_ ++ _)` mp_tac >> asm_rewrite_tac [bytes_at_append, at_add] >> simp []) >>
  mp_tac (Q.INST [`a` |-> `c`, `s` |-> `s1`, `ms` |-> `ms1`,
                  `d1` |-> `rel (q + LENGTH (fc : word8 list) + LENGTH (test_code vloc c) + 6) q`] branch_correct) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qpat_x_assum `bytes_at ms1.MEM ms1.RIP bc` mp_tac >>
               qunabbrev_tac `bc` >> rewrite_tac []) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `!d1 d2. LENGTH (branch_code vloc c d1 d2) = LENGTH (test_code vloc c) + 11` by simp [branch_code_def, jcc_len] >>
  `RTC x64_next ms ms2 /\ out cx p ms ms2` by
    (conj_tac >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac []) >>
     irule out_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule out_same >> asm_rewrite_tac []) >>
  `FST (trip p qs (s.regs, s.mem)) = s1.regs` by (qpat_x_assum `(s1.regs, s1.mem) = _` (fn th => rewrite_tac [GSYM th])) >>
  Cases_on `k`
  >- (`s1.regs c = 0w` by (qpat_x_assum `FST (trips _ _ _ _) c = 0w` mp_tac >> asm_rewrite_tac [trips_def]) >>
      qexists_tac `ms2` >> asm_rewrite_tac [] >> conj_tac
      >- (qpat_x_assum `x64_rel _ _ _ s1 ms2` mp_tac >> qunabbrev_tac `s1` >> rewrite_tac [trips_def])
      >> asm_rewrite_tac [at_add, arithmeticTheory.ADD_ASSOC]) >>
  `s1.regs c <> 0w` by
    (qpat_assum `!j. 0 < j /\ j < SUC (SUC n) ==> _`
       (fn th => mp_tac (SIMP_RULE arith_ss [trips_def] (REWRITE_RULE [arithmeticTheory.ONE] (Q.SPEC `1` th)))) >>
     asm_rewrite_tac []) >>
  `ms2.RIP = at base q` by
    (asm_rewrite_tac [] >> rewrite_tac [at_add] >> rewrite_tac [arithmeticTheory.ADD_ASSOC] >> irule at_rel >>
     qpat_x_assum `q + LENGTH fc + _ + 11 < _` mp_tac >> simp_tac arith_ss []) >>
  `bytes_at ms2.MEM (at base q) (fc ++ bc)` by asm_rewrite_tac [] >>
  qpat_x_assum `!s ms. _` (qspecl_then [`s1`, `ms2`] mp_tac) >> impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (qpat_assum `Abbrev (fc = _)` (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def]))
      >- (qpat_assum `Abbrev (bc = _)` (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def]))
      >- simp_tac arith_ss []
      >- (asm_rewrite_tac [trs] >> rpt strip_tac >> qpat_assum `!j. j < SUC (SUC n) ==> _` irule >> simp_tac arith_ss [] >>
          first_assum ACCEPT_TAC)
      >- (rpt strip_tac >>
          qpat_assum `!j. 0 < j /\ j < SUC (SUC n) ==> _` (qspec_then `SUC j` mp_tac) >>
          impl_tac >- (qpat_x_assum `j < SUC n` mp_tac >> simp_tac arith_ss []) >> asm_rewrite_tac [] >>
          qpat_x_assum `FST _ c = 0w` mp_tac >> asm_rewrite_tac [trs])
      >> qpat_assum `FST (trips _ _ (SUC (SUC n)) _) c = 0w` mp_tac >> asm_rewrite_tac [trs]) >>
  disch_then (qx_choose_then `ms3` strip_assume_tac) >> qexists_tac `ms3` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms2` >> asm_rewrite_tac [])
  >- (irule out_trans >> qexists_tac `ms2` >> asm_rewrite_tac [])
  >- (qpat_x_assum `x64_rel _ _ _ (with_rm s1 _) ms3` mp_tac >> asm_rewrite_tac [trs] >> qunabbrev_tac `s1` >>
      rewrite_tac [with_rm_rm])
  >> asm_rewrite_tac []
QED

Theorem fuel_fin:
  (b : word64) <+ a /\ L < 2 ** 31 /\ f < dimword (:64) /\
  n2w (w2n (a - b) * w2n (sw2sw (n2w L : word32) : word64) DIV 18446744073709551616) = (0w : word64) /\
  ~(n2w f <+ (a - b) * sw2sw (n2w L : word32)) ==>
  (w2n a - w2n b) * L <= f /\ n2w f - (a - b) * sw2sw (n2w L : word32) = n2w (f - (w2n a - w2n b) * L)
Proof
  strip_tac >>
  `w2n (sw2sw (n2w L : word32) : word64) = L` by (irule sw_small >> first_assum ACCEPT_TAC) >>
  `w2n (a - b) = w2n a - w2n b` by (irule sub_lo >> first_assum ACCEPT_TAC) >>
  `w2n (sw2sw (n2w L : word32) * (a - b) : word64) = w2n (sw2sw (n2w L : word32) : word64) * w2n (a - b)` by
    (irule mul_hi1 >> qpat_x_assum `n2w _ = 0w` (ACCEPT_TAC o SIMP_RULE arith_ss [wordsTheory.n2w_11, wordsTheory.dimword_64])) >>
  `(a - b) * sw2sw (n2w L : word32) = sw2sw (n2w L : word32) * (a - b) : word64` by MATCH_ACCEPT_TAC wordsTheory.WORD_MULT_COMM >>
  `w2n ((a - b) * sw2sw (n2w L : word32) : word64) = (w2n a - w2n b) * L` by
    (asm_rewrite_tac [] >> MATCH_ACCEPT_TAC arithmeticTheory.MULT_COMM) >>
  `(a - b) * sw2sw (n2w L : word32) = n2w ((w2n a - w2n b) * L) : word64` by
    (qpat_x_assum `w2n ((a - b) * _) = (_ - _) * L` (SUBST1_TAC o GSYM) >> rewrite_tac [wordsTheory.n2w_w2n]) >>
  `w2n (n2w f : word64) = f` by (rewrite_tac [wordsTheory.w2n_n2w] >> irule arithmeticTheory.LESS_MOD >> first_assum ACCEPT_TAC) >>
  `(w2n a - w2n b) * L <= f` by
    (qpat_x_assum `~(_ <+ _)` mp_tac >> rewrite_tac [wordsTheory.WORD_LO] >> asm_rewrite_tac [] >>
     rewrite_tac [arithmeticTheory.NOT_LESS]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `(a - b) * _ = n2w _` SUBST1_TAC >> asm_simp_tac std_ss [wordsTheory.n2w_sub]
QED


(* The fuel for nt trips of L instructions: falls back to f, or takes it all at once. *)
Theorem neg1[local]:
  !x y : word64. -1w * x + y = y - x
Proof
  rpt gen_tac >> wordsLib.WORD_DECIDE_TAC
QED

Theorem st_fuel_s[local]:
  x64_st vloc cx p (s with fuel := f) ms = x64_st vloc cx p s ms
Proof
  simp [x64_st_def, x64_regs_def, x64_mem_def]
QED

(* A step whose state is a record update of the last one: it keeps the update rather than naming the new state. *)
fun cstep0 th : tactic = fn (asl, w) =>
  let val X = rand (rator w)
      val rip = mk_icomb (rip_c, X)
      val have = exists (fn a => is_bytes_at a andalso aconv (rand (rator a)) rip) asl orelse
                 exists (fn a => is_code_at a andalso aconv (rand (rator a)) rip) asl
  in ((if have then ALL_TAC else bring_tac X) >>
      TRY (PAT_X_ASSUM ``code_at (mm : word64 -> word8) ^rip (ii :: iis)`` (strip_assume_tac o REWRITE_RULE [code_at_def, glens, mem_lens])) >>
      (fn (asl, w) =>
         let val fact = first (fn a => is_bytes_at a andalso aconv (rand (rator a)) rip) asl
             val rl = rl_of X asl
         in (mp_tac (inst_by th fact) >> impl_tac >- (rpt conj_tac >> asm_simp_tac (srw_ss()) [x64_ok_def, rl])) (asl, w) end) >>
      strip_tac >> qpat_x_assum `NextStateX64 _ = SOME _` (fn t => irule (MATCH_MP reach_next t))) (asl, w)
  end;

fun rec_base t = (if String.isSuffix "_fupd" (fst (dest_const (fst (strip_comb t)))) then rec_base (rand t) else t)
                 handle HOL_ERR _ => t;
fun lhs_head t = (fst (dest_const (fst (strip_comb (lhs t))))) handle HOL_ERR _ => "";
fun reg_eqs asl = map ASSUME (filter (fn t => is_eq t andalso
                    (String.isSuffix "seldef.REG" (lhs_head t) orelse lhs_head t = "loc_val")) asl);
fun not_taken g asl = ASSUME (first (fn t => is_neg t andalso can (find_term (aconv g)) t andalso
                                             can (find_term (fn x => aconv x ``gtaken``)) t) asl);

val flatf_tac : tactic =
  qpat_x_assum `bytes_at _ _ (lay _ _ _)`
    (assume_tac o REWRITE_RULE [listTheory.APPEND, listTheory.APPEND_NIL] o REWRITE_RULE [g_fuel_def, nt_code_def]);

(* After the sub: the fuel register holds the old fuel less the trips' cost. *)
val fuel_fin_tac : tactic = fn (asl, w) =>
  let val X = rec_base (rand (rator w))
      val eqs = reg_eqs asl
      val hi = REWRITE_RULE (eqs @ [binop_val_def, gtaken_def]) (not_taken ``GNE`` asl)
      val cf = REWRITE_RULE (eqs @ [binop_val_def, gtaken_def]) (not_taken ``GBL`` asl)
      val rax = REWRITE_CONV (eqs @ [binop_val_def]) ``(^X).REG RAX``
      val r10 = REWRITE_CONV eqs ``(^X).REG zR10``
  in (assume_tac rax >> assume_tac r10 >> assume_tac hi >> assume_tac cf >>
      `ms.REG zR10 = n2w s.fuel /\ s.fuel < dimword (:64)` by
        (qpat_x_assum `x64_rel vloc cx p s ms` mp_tac >> rewrite_tac [x64_rel_def] >> rpt strip_tac >> asm_rewrite_tac []) >>
      qpat_x_assum `~(ms.REG zR10 <+ _)` mp_tac >> qpat_assum `ms.REG zR10 = _` SUBST1_TAC >> strip_tac >>
      mp_tac (Q.INST [`a` |-> `s.regs l.ln`, `b` |-> `s.regs l.li`, `f` |-> `s.fuel`] fuel_fin) >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >> strip_tac >>
      qpat_x_assum `!v. (_ - _) * L <= s.fuel /\ _ ==> _` irule >> rpt conj_tac
      >- first_assum ACCEPT_TAC
      >- (asm_rewrite_tac [] >> simp [plen_def, g_fuel_def, glen_def, enc_all_def, ld_def, nt_code_def, movc_def, testd_def,
                                      glens, mem_lens] >> rewrite_tac [at_add] >> simp [])
      >- asm_simp_tac (srw_ss()) [] >>
      rewrite_tac [x64_rel_def] >> simp_tac (srw_ss()) [st_fuel_s, combinTheory.UPDATE_APPLY] >> rpt conj_tac
      >- (irule st_fuel >> conj_tac
          >- (qpat_assum `x64_rel vloc cx p s ^X` (strip_assume_tac o REWRITE_RULE [x64_rel_def, x64_st_def]) >>
              qpat_x_assum `x64_ok ^X` mp_tac >> simp_tac (srw_ss()) [x64_ok_def]) >>
          EXISTS_TAC X >> rpt conj_tac
          >- simp_tac (srw_ss()) [combinTheory.UPDATE_APPLY]
          >- simp_tac (srw_ss()) [] >>
          qpat_assum `x64_rel vloc cx p s ^X` (strip_assume_tac o REWRITE_RULE [x64_rel_def]))
      >- (qpat_x_assum `s.fuel < dimword _` mp_tac >> CONV_TAC (DEPTH_CONV wordsLib.SIZES_CONV) >> decide_tac) >>
      rewrite_tac [rax, r10, neg1] >> qpat_assum `ms.REG zR10 = n2w _` SUBST1_TAC >>
      qpat_x_assum `n2w s.fuel - _ = _` ACCEPT_TAC) (asl, w)
  end;

Theorem fuel_run:
  x64_rel vloc cx p s ms /\ ms.RIP = at base a /\ bytes_at ms.MEM ms.RIP (lay a f (g_fuel vloc l L ++ ps)) /\
  a + plen (g_fuel vloc l L) < 2 ** 31 /\ f < 2 ** 31 /\ L < 2 ** 31 /\ l.li < 16 /\ l.ln < 16 /\ s.regs l.li <+ s.regs l.ln /\
  (!v. x64_same ms v /\ v.RIP = at base f ==> reach v P) /\
  (!v. (w2n (s.regs l.ln) - w2n (s.regs l.li)) * L <= s.fuel /\
       x64_rel vloc cx p (s with fuel := s.fuel - (w2n (s.regs l.ln) - w2n (s.regs l.li)) * L) v /\
       v.MEM = ms.MEM /\ v.RIP = at base (a + plen (g_fuel vloc l L)) ==> reach v P) ==> reach ms P
Proof
  strip_tac >> flatf_tac >> gprep [g_fuel_def] >>
  cstep step_load >> cstep step_binop >> cstep step_movi_rcx >> cstep step_mul_rcx >> cstep step_test_rdx >> jstep >- fall_tac >>
  cstep step_cmp_r10 >> jstep >- fall_tac >> cstep0 step_sub_r10 >> imp_res_tac rel_loc >> fuel_fin_tac
QED

Definition lp_ok_def:
  lp_ok p qs i l <=>
    ntlLoop$chain p qs i l.lc /\ HD qs = i /\ loop_ok (MAP (ins_at p) qs) l /\ EVERY fok (MAP (ins_at p) qs) /\
    l.li < 16 /\ l.ls < 16 /\ l.ln < 16 /\ l.lc < 16 /\ LENGTH qs < 2 ** 31 /\
    EVERY ck_ok (checks l.lind [] (MAP (ins_at p) qs))
End

(* The loop at pc i, if the block's path is one: it ends in a bnz back to i. *)
Definition loop_at_def:
  loop_at p cov i =
    let qs = path p (MIN (cov i) 4095) i in
      if qs = [] then NONE
      else case fetch p (LAST qs) of
           | SOME (Bnz c t) =>
               if t <> i then NONE
               else (case find_lp (MAP (ins_at p) qs) c of
                     | SOME l => if lp_ok p qs i l then SOME (qs, l) else NONE
                     | NONE => NONE)
           | _ => NONE
End

(* ---- The block ---- *)

(* At h: the guard, falling back to f; the trips, from q; the ordinary block at f. *)
Definition lblock_def:
  lblock vloc loc cov p h i =
    case loop_at p cov i of
    | NONE => block vloc loc cov p h i
    | SOME (qs, l) =>
        let is = MAP (ins_at p) qs in
        let g = guard_ps vloc l (checks l.lind [] is) (LENGTH qs) in
        let q = h + plen g in
        let fcs = FLAT (MAP (fcode vloc) is) in
        let tl = LENGTH (test_code vloc l.lc) in
        let f = q + LENGTH fcs + tl + 11 in
          lay h f g ++ fcs ++ branch_code vloc l.lc (rel (q + LENGTH fcs + tl + 6) q) (rel f (loc (LAST qs + 1))) ++
          block vloc loc cov p f i
End

(* ---- Its correctness ---- *)

Theorem trip_cost_len:
  trip_cost p qs = LENGTH qs
Proof
  `!i. step_cost p i = 1` by (rw [step_cost_def] >> CASE_TAC >> simp [cost_def, opcode_cost_def]) >>
  simp [trip_cost_def] >> Induct_on `qs` >> simp []
QED

Theorem chain_last:
  !p qs h c. chain p qs h c ==> LAST qs + 1 < p.code_len
Proof
  ho_match_mp_tac ntlLoopTheory.chain_ind >> rw [ntlLoopTheory.chain_def] >> fs [listTheory.LAST_DEF]
QED

Theorem loop_at_ok:
  loop_at p cov i = SOME (qs, l) ==> lp_ok p qs i l
Proof
  rw [loop_at_def] >> gvs [AllCaseEqs ()]
QED

Theorem lblock_none:
  loop_at p cov i = NONE ==> lblock vloc loc cov p h i = block vloc loc cov p h i
Proof
  simp [lblock_def]
QED

Theorem lblock_len:
  LENGTH (lblock vloc loc cov p h i) = LENGTH (lblock vloc (K 0) cov p 0 i)
Proof
  simp [lblock_def] >> CASE_TAC >- MATCH_ACCEPT_TAC block_len >>
  PairCases_on `x` >> simp [lay_len, branch_code_def, jcc_len] >> ONCE_REWRITE_TAC [block_len] >> REFL_TAC
QED

Theorem rel_pc[local]:
  x64_rel vloc cx p (s with pc := n) ms = x64_rel vloc cx p s ms
Proof
  simp [x64_rel_def, x64_st_def, x64_regs_def, x64_mem_def]
QED

(* From a state the guard reached with the memory untouched, a post there is a post here. *)
Theorem post_reach:
  reach ms (\v. out cx p ms v /\ path_post fo host vloc cx p base loc s w v) ==>
  path_post fo host vloc cx p base loc s w ms
Proof
  rewrite_tac [reach_def, path_post_def] >> BETA_TAC >> strip_tac >> qexistsl_tac [`j`, `s'`, `ms''`] >>
  asm_rewrite_tac [] >> conj_tac
  >> TRY (irule relationTheory.RTC_RTC >> qexists_tac `ms'` >> asm_rewrite_tac [] >> NO_TAC)
  >> irule out_trans >> qexists_tac `ms'` >> asm_rewrite_tac []
QED

val q_bound_tac : tactic =
  qpat_x_assum `q < _` mp_tac >> qunabbrev_tac `q` >> qpat_assum `plen g = _` SUBST1_TAC >> decide_tac;

(* The guard's state x64_same as ms with rip at f: the ordinary block runs. *)
val fall_to_tac : term quotation -> tactic = fn v =>
  rpt strip_tac >> qpat_assum `!v. x64_same ms v /\ v.RIP = at base f ==> _` irule >> asm_rewrite_tac [] >>
  irule same_trans >> qexists_tac v >> asm_rewrite_tac [];

val rel_ms_tac : tactic = irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac [];

(* block_at_correct for the blocks of lblock. *)
Theorem lblock_at_correct:
  s.stat = Running /\ s.pc < p.code_len /\ x64_rel vloc cx p s ms /\ ms.RIP = at base h /\
  bytes_at ms.MEM base bs /\ code_safe cx p base bs /\
  sub_at bs h (lblock vloc loc cov p h s.pc) /\
  h + LENGTH (lblock vloc (K 0) cov p 0 s.pc) < 2 ** 31 /\
  p.code_len < 2 ** 31 /\ (!i. i < p.code_len ==> loc i < 2 ** 31) ==>
  path_post fo host vloc cx p base loc s w ms
Proof
  strip_tac >> `h + LENGTH (lblock vloc loc cov p h s.pc) < 2 ** 31` by (ONCE_REWRITE_TAC [lblock_len] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `h + LENGTH (lblock vloc (K 0) _ _ _ _) < _` kall_tac >>
  Cases_on `loop_at p cov s.pc`
  >- (irule block_at_correct >> imp_res_tac lblock_none >>
      asm_rewrite_tac [] >> qexistsl_tac [`bs`, `cov`, `h`] >> fs [] >> ONCE_REWRITE_TAC [GSYM block_len] >> fs []) >>
  (* The parts: the guard at h, the trips at q, the ordinary block at f. *)
  PairCases_on `x` >> rename1 `SOME (qs, l)` >> imp_res_tac loop_at_ok >>
  qabbrev_tac `is = MAP (ins_at p) qs` >> qabbrev_tac `cks = checks l.lind [] is` >>
  qabbrev_tac `g = guard_ps vloc l cks (LENGTH qs)` >> qabbrev_tac `fcs = FLAT (MAP (fcode vloc) is)` >>
  qabbrev_tac `tl = LENGTH (test_code vloc l.lc)` >> qabbrev_tac `q = h + plen g` >>
  qabbrev_tac `f = q + LENGTH fcs + tl + 11` >> qabbrev_tac `blk = block vloc loc cov p f s.pc` >>
  qabbrev_tac `bc = branch_code vloc l.lc (rel (q + LENGTH fcs + tl + 6) q) (rel f (loc (LAST qs + 1)))` >>
  `lblock vloc loc cov p h s.pc = lay h f g ++ (fcs ++ bc) ++ blk` by
    (qpat_x_assum `loop_at _ _ _ = _` mp_tac >> simp [lblock_def, Abbr `is`, Abbr `cks`, Abbr `g`, Abbr `fcs`, Abbr `tl`,
       Abbr `q`, Abbr `f`, Abbr `blk`, Abbr `bc`]) >>
  `LENGTH bc = tl + 11` by simp [Abbr `bc`, branch_code_def, jcc_len] >>
  qpat_x_assum `lblock _ _ _ _ _ _ = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  qpat_x_assum `sub_at _ _ _` (strip_assume_tac o MATCH_MP sub_split) >>
  qpat_x_assum `sub_at _ _ (_ ++ _)` (strip_assume_tac o MATCH_MP sub_split) >>
  fs [lay_len] >>
  `h + (LENGTH bc + (LENGTH fcs + plen g)) = f` by simp [Abbr `f`, Abbr `q`] >>
  qpat_x_assum `sub_at _ (h + _) blk` mp_tac >> qpat_assum `_ = f` SUBST1_TAC >> strip_tac >>
  qpat_x_assum `lp_ok _ _ _ _` (strip_assume_tac o REWRITE_RULE [lp_ok_def]) >>
  (* Falling back. *)
  `!v. x64_same ms v /\ v.RIP = at base f ==> reach v (\v. out cx p ms v /\ path_post fo host vloc cx p base loc s w v)` by
    (rpt strip_tac >> irule reach_now >> BETA_TAC >> conj_tac
     >- (irule out_same >> fs [x64_same_def])
     >> irule block_at_correct >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (fs [] >> NO_TAC)
     >- (qexistsl_tac [`bs`, `cov`, `f`] >>
         `LENGTH (block vloc (K 0) cov p 0 s.pc) = LENGTH blk` by
           (qunabbrev_tac `blk` >> MATCH_ACCEPT_TAC (GSYM block_len)) >>
         fs [x64_same_def] >> qunabbrev_tac `f` >> qunabbrev_tac `q` >> fs [])
     >> rel_ms_tac) >>
  (* The guard's three parts. *)
  `g = g_head vloc l ++ (FLAT (MAP (g_chk vloc l) cks) ++ g_fuel vloc l (LENGTH qs))` by simp [Abbr `g`, guard_ps_def] >>
  `bytes_at ms.MEM (at base h) (lay h f g)` by (irule code_of_sub >> qexists_tac `bs` >> asm_rewrite_tac []) >>
  `plen g = plen (g_head vloc l) + (plen (FLAT (MAP (g_chk vloc l) cks)) + plen (g_fuel vloc l (LENGTH qs)))` by
    asm_rewrite_tac [plen_append] >>
  `f < 2 ** 31 /\ q < 2 ** 31` by (qunabbrev_tac `f` >> qunabbrev_tac `q` >> fs []) >>
  irule post_reach >> irule head_run >>
  qexistsl_tac [`h`, `base`, `cx`, `f`, `l`, `p`, `FLAT (MAP (g_chk vloc l) cks) ++ g_fuel vloc l (LENGTH qs)`, `s`, `vloc`] >>
  qpat_assum `bytes_at _ _ (lay h f g)` mp_tac >> qpat_assum `g = _` (fn th => rewrite_tac [th]) >> strip_tac >>
  asm_rewrite_tac [] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (q_bound_tac >> NO_TAC) >>
  (* After the head: the checks. *)
  rpt strip_tac >> irule chks_run >>
  qexistsl_tac [`h + plen (g_head vloc l)`, `base`, `cks`, `cx`, `f`, `l`, `p`, `g_fuel vloc l (LENGTH qs)`, `s`, `vloc`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (fall_to_tac `v` >> NO_TAC) >> TRY (q_bound_tac >> NO_TAC) >>
  TRY (fs [Abbr `cks`, Abbr `is`] >> NO_TAC) >> TRY (rel_ms_tac >> NO_TAC) >>
  TRY (qpat_x_assum `bytes_at ms.MEM (at base h) (lay h f (_ ++ _))` mp_tac >>
       rewrite_tac [lay_append, bytes_at_append, lay_len] >> rewrite_tac [at_add] >> strip_tac >>
       `v.MEM = ms.MEM` by fs [x64_same_def] >> asm_rewrite_tac [] >> rewrite_tac [at_add] >> asm_rewrite_tac [] >> NO_TAC) >>
  (* After the checks: the fuel. *)
  rpt strip_tac >> irule fuel_run >>
  qexistsl_tac [`LENGTH qs`, `h + plen (g_head vloc l) + plen (FLAT (MAP (g_chk vloc l) cks))`, `base`, `cx`, `f`, `l`, `p`,
                `[]`, `s`, `vloc`] >>
  `x64_same ms v'` by (irule same_trans >> qexists_tac `v` >> asm_rewrite_tac []) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (fall_to_tac `v'` >> NO_TAC) >> TRY (q_bound_tac >> NO_TAC) >>
  TRY (rel_ms_tac >> NO_TAC) >>
  TRY (qpat_assum `bytes_at ms.MEM (at base h) (lay h f (_ ++ _))` mp_tac >>
       rewrite_tac [lay_append, bytes_at_append, lay_len, listTheory.APPEND_NIL] >> rewrite_tac [at_add] >> strip_tac >>
       `v'.MEM = ms.MEM` by fs [x64_same_def] >> asm_rewrite_tac [arithmeticTheory.ADD_ASSOC] >>
       rewrite_tac [lay_def, bytes_at_def] >> NO_TAC) >>
  (* After the guard: the trips, then the jmp to the exit's block. *)
  rpt strip_tac >> qabbrev_tac `nt = w2n (s.regs l.ln) - w2n (s.regs l.li)` >>
  `v''.MEM = ms.MEM` by fs [x64_same_def] >>
  mp_tac (Q.INST [`r` |-> `s.regs`, `m` |-> `s.mem`, `nt` |-> `w2n (s.regs l.ln) - w2n (s.regs l.li)`] ntlLoopTheory.guard_ok) >>
  impl_tac >- (asm_rewrite_tac [] >> fs [Abbr `cks`, Abbr `is`]) >>
  rewrite_tac [GSYM (ASSUME ``Abbrev (nt = w2n (s.regs l.ln) - w2n (s.regs l.li))`` |> REWRITE_RULE [markerTheory.Abbrev_def])] >>
  strip_tac >>
  qspecl_then [`fcs`, `bc`, `l.lc`, `q`, `rel f (loc (LAST qs + 1))`, `nt`, `s with fuel := s.fuel - nt * LENGTH qs`, `v''`]
    mp_tac (Q.GENL [`fc`, `bc`, `c`, `q`, `d2`] fast_loop) >>
  PURE_REWRITE_TAC [state_accfupds, combinTheory.K_THM] >> impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- simp [Abbr `fcs`, Abbr `is`]
      >- simp [Abbr `bc`, Abbr `tl`]
      >- (qunabbrev_tac `q` >> asm_rewrite_tac [] >> qpat_assum `plen g = _` (fn th => rewrite_tac [th]) >> simp [])
      >- (qpat_assum `v''.MEM = ms.MEM` SUBST1_TAC >> qunabbrev_tac `q` >> irule code_of_sub >> qexists_tac `bs` >>
          asm_rewrite_tac [])
      >- (qunabbrev_tac `q` >> irule code_safe_sub >> qexists_tac `bs` >> asm_rewrite_tac [])
      >> qpat_assum `f < _` mp_tac >> simp [Abbr `f`, Abbr `tl`]) >>
  strip_tac >> rewrite_tac [reach_def] >> qexists_tac `ms'` >> BETA_TAC >> asm_rewrite_tac [] >> conj_tac
  >- (irule out_trans >> qexists_tac `v''` >> asm_rewrite_tac [] >> irule out_same >> asm_rewrite_tac []) >>
  rewrite_tac [path_post_def] >>
  qexistsl_tac [`nt * LENGTH qs`,
    `s with <| regs := FST (trips p qs nt (s.regs, s.mem)) ; mem := SND (trips p qs nt (s.regs, s.mem)) ;
               fuel := s.fuel - nt * trip_cost p qs ; pc := LAST qs + 1 |>`, `ms'`] >>
  rewrite_tac [relationTheory.RTC_REFL] >> conj_tac >- (irule out_same >> rewrite_tac []) >> conj_tac
  >- (irule ntlLoopTheory.guard_run >> rewrite_tac [trip_cost_len] >> asm_rewrite_tac [] >>
      qexistsl_tac [`l.lc`, `s.pc`, `l`] >> asm_rewrite_tac [] >> fs [Abbr `nt`, Abbr `cks`, Abbr `is`]) >>
  disj1_tac >> `qs <> []` by (strip_tac >> fs [ntlLoopTheory.chain_def]) >>
  `LAST qs + 1 < p.code_len` by (irule chain_last >> qexistsl_tac [`l.lc`, `s.pc`] >> asm_rewrite_tac []) >>
  conj_tac >- (Cases_on `qs` >> fs []) >>
  rewrite_tac [arrive_def, trip_cost_len] >> simp_tac (srw_ss()) [] >> rpt conj_tac
  >- (qpat_x_assum `x64_rel _ _ _ (with_rm _ _) ms'` mp_tac >>
      rewrite_tac [x64_rel_def, x64_st_def, x64_regs_def, x64_mem_def, with_rm_def] >> simp_tac (srw_ss()) [] >>
      rpt strip_tac >> fs [])
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC >>
  disj1_tac >> asm_rewrite_tac [] >>
  `q + LENGTH fcs + LENGTH (test_code vloc l.lc) + 11 = f` by simp [Abbr `f`, Abbr `tl`] >>
  pop_assum SUBST1_TAC >> irule at_rel >> conj_tac >- first_assum ACCEPT_TAC >> fs []
QED

Theorem lblock_correct:
  s.stat = Running /\ s.pc < p.code_len /\ x64_rel vloc cx p s ms /\ ms.RIP = at base (loc s.pc) /\
  bytes_at ms.MEM base bs /\ code_safe cx p base bs /\
  sub_at bs (loc s.pc) (lblock vloc loc cov p (loc s.pc) s.pc) /\
  loc s.pc + LENGTH (lblock vloc (K 0) cov p 0 s.pc) < 2 ** 31 /\
  p.code_len < 2 ** 31 /\ (!i. i < p.code_len ==> loc i < 2 ** 31) ==>
  path_post fo host vloc cx p base loc s w ms
Proof
  strip_tac >> mp_tac (Q.INST [`h` |-> `(loc : num -> num) s.pc`] lblock_at_correct) >> impl_tac >- asm_rewrite_tac [] >>
  rewrite_tac []
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("imm64_bytes", imm64_bytes), ("step_movi_rcx", step_movi_rcx), ("step_add_rcx", step_add_rcx),
           ("step_mul_rcx", step_mul_rcx), ("step_test_rdx", step_test_rdx), ("step_cmp_r10", step_cmp_r10),
           ("step_sub_r10", step_sub_r10), ("with_rm_same", with_rm_same), ("with_rm_set", with_rm_set),
           ("with_rm_rm", with_rm_rm), ("fast_ins", fast_ins), ("code_safe_app", code_safe_app),
           ("code_safe_sub", code_safe_sub), ("fast_seq", fast_seq), ("lay_len", lay_len), ("lay_append", lay_append),
           ("reach_next", reach_next), ("reach_now", reach_now), ("glens", glens), ("lay_gb", lay_gb), ("lay_j", lay_j),
           ("rel_loc", rel_loc), ("same_refl", same_refl), ("rel_loc2", rel_loc2), ("jmp_tgt", jmp_tgt),
           ("reach_jmp", reach_jmp), ("reach_name", reach_name), ("same_rip", same_rip), ("head_run", head_run),
           ("add_nc", add_nc), ("lim_lo", lim_lo), ("wd_of_width", wd_of_width), ("sub_lo", sub_lo), ("dec_w2n", dec_w2n),
           ("sw_small", sw_small), ("mul_hi1", mul_hi1), ("chk_tail", chk_tail), ("chk_none", chk_none),
           ("chk_some_g", chk_some_g), ("chk_run", chk_run), ("plen_append", plen_append), ("chks_run", chks_run),
           ("fast_loop", fast_loop), ("fuel_fin", fuel_fin), ("neg1", neg1), ("st_fuel_s", st_fuel_s),
           ("fuel_run", fuel_run), ("trip_cost_len", trip_cost_len), ("chain_last", chain_last),
           ("loop_at_ok", loop_at_ok), ("lblock_none", lblock_none), ("lblock_len", lblock_len), ("rel_pc", rel_pc),
           ("post_reach", post_reach), ("lblock_at_correct", lblock_at_correct), ("lblock_correct", lblock_correct)];
