(* Opcode 65, the byte call. The evaluation runs as for the word call up to the code after the checks, which hostio_seg_correct
   covers in one piece; then the machine's step, decided by the same checks and the same answer from the host, and rep. *)
Theory vmOpT65
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStep hostFuns vmHost vmHostIo
Libs
  preamble vmOpsLib vmHostLib

(* vm_step's body with the code after the checks folded to hostio_seg, so the evaluation stops there. *)
val body65 = REWRITE_RULE [GSYM hostio_seg_def] vm_step_body_def;

fun has_c nm w = can (find_term (fn t => is_const t andalso fst (dest_const t) = nm)) w;
fun goal_var (asl, w) nm = hd (List.filter (fn v => fst (dest_var v) = nm) (free_varsl (w :: asl)));
fun inst_named th prs =
  let fun var th nm = hd (List.filter (fn v => fst (dest_var v) = nm) (free_vars (concl th)))
      val tys = List.foldl (fn ((nm, tm), s) => match_type (type_of (Term.inst s (var th nm))) (type_of tm) @ s) [] prs
      val th1 = INST_TYPE tys th
  in INST (map (fn (nm, tm) => var th1 nm |-> tm) prs) th1 end;

(* hostio_pre, taken while rep and layout are still whole: the setup unfolds them. *)
fun pre_tac (g as (asl, w)) =
  let val gv = goal_var g
      val tv = gv "t" val sv = gv "s"
      val th = inst_named hostio_pre [("M", ``(^tv).memory``), ("dm", ``(^tv).memaddrs``), ("be", ``(^tv).be``),
                 ("fv", ``n2w ((^sv).fuel - 1) : word64``), ("k", gv "k"), ("r", gv "r"), ("m", gv "m"), ("c", gv "c"), ("h", gv "h"),
                 ("p", gv "p"), ("s", sv)]
  in (mp_tac th >> impl_tac >- simp[] >> disch_then strip_assume_tac) g end;

val setup65 =
  rpt strip_tac >> drule_then assume_tac sb_ob_apart >>
  `!j. j < 8 ==> mem_load_byte t.memory t.memaddrs t.be (c + (n2w s.pc << 3) + n2w j) = SOME (p.code_byte (8 * s.pc + j)) /\
                 ~MEM (byte_align (c + (n2w s.pc << 3) + n2w j)) (ctrl k) /\
                 (!i. i < 16 ==> byte_align (c + (n2w s.pc << 3) + n2w j) <> r + (n2w i << 3))` by metis_tac[code_bytes] >>
  qpat_x_assum `!j. j < 8 ==> _` (fn th =>
    map_every (fn j => mp_tac (Q.SPEC j th) >> simp_tac (srw_ss()) [] >> strip_tac) [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`]) >>
  fs[rep_def, layout_def, ctrl_def, stat_code_def] >>
  qpat_assum `!i. i < 16 ==> t.memory (r + (n2w i << 3)) = _` (mp_tac o Q.SPEC `0`) >> simp_tac (srw_ss()) [] >> strip_tac >>
  qpat_assum `!i. i < 16 ==> r + (n2w i << 3) IN _ /\ _` (mp_tac o Q.SPEC `0`) >> simp_tac (srw_ss()) [] >> strip_tac >>
  (* A host call names r1 to r5 as constants, which simp turns into r + 8w, ..., before the general fact can match. *)
  map_every (fn i => qpat_assum `!i. i < 16 ==> t.memory (r + (n2w i << 3)) = _` (mp_tac o Q.SPEC i) >> simp_tac (srw_ss()) [] >>
                     strip_tac >>
                     qpat_assum `!i. i < 16 ==> r + (n2w i << 3) IN _ /\ _` (mp_tac o Q.SPEC i) >> simp_tac (srw_ss()) [] >> strip_tac)
    [`1`, `2`, `3`, `4`, `5`] >>
  `p.code_len < 2 ** 64` by fs[] >>
  `n2w s.fuel <> (0w : word64) /\ (n2w s.pc : word64) <+ n2w p.code_len` by simp[nums] >>
  (* The scratch bytes the word stores write, at offsets 8 and 16, in the form the evaluation leaves their addresses. *)
  map_every (fn off => `!k. k < 8 ==> mem_load_byte t.memory t.memaddrs t.be (h.sb + n2w ^(numSyntax.term_of_int off) + n2w k) <> NONE` by
     (match_mp_tac (Q.INST [`N` |-> `p.io_cap + 24`] scratch_off) >> simp[]) >>
     pop_assum (assume_tac o SIMP_RULE (srw_ss()) [])) [8, 16] >>
  fs[scratch_apart_def] >>
  simp[body65] >> host_run_tac host_lems mem_ss;

(* hostio_seg_correct for the state the evaluation reached, with the VM's words named by the machine's. *)
fun seg_th (g as (asl, w)) =
  let val ev = find_term (fn t => (let val (f, args) = strip_comb t in fst (dest_const f) = "evaluate" andalso
                                   has_c "hostio_seg" (hd args) end) handle _ => false) w
      val st = snd (pairSyntax.dest_pair (rand ev))
      val gv = goal_var g
      val sv = gv "s" val pv = gv "p" val hv = gv "h"
      val immv = SIMP_CONV (srw_ss()) [finite_mapTheory.FLOOKUP_UPDATE] ``FLOOKUP (^st).locals «imm»`` |> concl |> rhs
                 |> optionSyntax.dest_some |> rand |> rand
  in inst_named hostio_seg_correct [("t", st), ("k", gv "k"), ("pc", ``n2w (^sv).pc : word64``), ("imm", immv),
       ("xa", ``(^sv).regs 1``), ("xl", ``(^sv).regs 2``), ("ya", ``(^sv).regs 3``), ("yl", ``(^sv).regs 4``), ("x5", ``(^sv).regs 5``),
       ("sb", ``(^hv).sb``), ("ob", ``(^hv).ob``), ("mb", gv "m"), ("msz", ``(^pv).mem_size``), ("sm", ``(^sv).mem``),
       ("cap", ``(^pv).io_cap``), ("r", gv "r"), ("clen", ``n2w (^pv).code_len : word64``)] end;

val hostio_step_i = INST [mk_var ("cap", ``:num``) |-> cap_tm] hostio_step;

(* rep after the call: the code bytes through the call's frame, and registers 0 and 1 apart from everything rep reads. *)
val code_fr = `!j. j < 8 * p.code_len ==> mem_load_byte M5 t.memaddrs t.be (c + n2w j) =
                    mem_load_byte ((k + 8w =+ Word (n2w (s.fuel - 1))) t.memory) t.memaddrs t.be (c + n2w j)` by
  (rw[] >> irule mlb_word >> qpat_assum `!x. _ ==> M5 x = _` irule >> rw[] >> res_tac >> fs[]);
val reg01b_tac = rw[] >> res_tac >> rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  rpt (qpat_x_assum `!i. i < 16 ==> _` (fn th => assume_tac (SIMP_RULE (srw_ss()) [WORD_MUL_LSL] (Q.SPEC `0` th)) >>
                                                 assume_tac (SIMP_RULE (srw_ss()) [WORD_MUL_LSL] (Q.SPEC `1` th)))) >> fs[WORD_MUL_LSL];
val r01_fr = `(!j. j < 8 * p.code_len ==> byte_align (c + n2w j) <> r /\ byte_align (c + n2w j) <> r + 8w) /\
              (!j. j < p.mem_size ==> byte_align (m + n2w j) <> r /\ byte_align (m + n2w j) <> r + 8w) /\
              (!i. i < LENGTH h.caps ==> h.tb + (n2w i << 3) <> r /\ h.tb + (n2w i << 3) <> r + 8w)` by (rpt conj_tac >> reg01b_tac);
val rep65_tac = rw[] >> simp[combinTheory.APPLY_UPDATE_THM, addr_ne, mlb_upd, stat_code_def, ctrl_def] >> fs[] >> TRY frame_tac;
val ok65_tac = code_fr >> r01_fr >>
  simp[goto_def, set_reg_def, goto_mem_def, WORD_LO, w2n_n2w, n2w_w2n, arithmeticTheory.LESS_MOD] >>
  TRY (`s.pc + 1 < 2 ** 64` by fs[]) >> TRY (simp[word_add_n2w, nums]) >> rw[] >>
  simp[combinTheory.APPLY_UPDATE_THM, addr_ne, stat_code_def, mlb_upd, reg_eq, reg0_eq, reg0_ne, reg1_eq, ctrl_def] >>
  rw[] >> fs[reg0_eq, reg1_eq] >> TRY frame_tac;

(* A call that passed its checks: hostio_seg_correct, then the machine's step, its answer the oracle's, then rep either way. *)
val seg_close =
  `p.io_cap < 18446744073709551616` by fs[] >>
  (fn g => mp_tac (seg_th g) g) >> impl_tac >- (simp[finite_mapTheory.FLOOKUP_UPDATE] >> rpt conj_tac >> fs[WORD_LO]) >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >> asm_rewrite_tac[] >> simp[] >>
  `fetch p s.pc = SOME (HostIo ^cap_tm)` by (irule fetch_hostio >> simp[]) >>
  DEP_REWRITE_TAC [hostio_step_i] >> conj_tac >- simp[] >>
  simp[imm64, imm32_lt, ffi_hosts_def, read_bytes_genlist, WORD_LO] >> fs[WORD_LO] >>
  Cases_on `w2n (s.regs 4) < w2n (load_le (λi. EL i bs') 8 8)` >> asm_rewrite_tac[] >>
  simp[panSemTheory.state_component_equality, PULL_EXISTS]
  >- (code_fr >> rep65_tac) >> ok65_tac;

(* A call refused before the host runs: the machine refuses it for the same reason. *)
val trap_close =
  `fetch p s.pc = SOME (HostIo ^cap_tm)` by (irule fetch_hostio >> simp[]) >>
  DEP_REWRITE_TAC [hostio_step_i] >> conj_tac >- simp[] >>
  `p.io_cap < 18446744073709551616` by fs[] >>
  simp[imm64, imm32_lt, WORD_LO] >> fs[WORD_LO] >>
  simp[panSemTheory.state_component_equality, PULL_EXISTS] >> rep65_tac;

Theorem vm_step_op65 = prove (``^(host_hyp 65) ==> ^host_concl``,
  rpt strip_tac >> pre_tac >> setup65 >>
  FIRST [seg_close >> NO_TAC, trap_close >> NO_TAC, leaf_tac >> NO_TAC]);
