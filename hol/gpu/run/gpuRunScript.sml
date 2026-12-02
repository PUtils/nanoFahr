(* The GPU runner: one pass of vm_gpu_step, in vm/gpurun.pnk, against one machine step with gpu_hosts. rep says the memory holds the
   machine and chan_rep its GPU, on blocks apart. A call on the GPU capability the machine does not refuse is gpu_chan's, through
   gpu_chan_correct; every other step is vm_step's, through vm_step_correct and step_lift_gen. *)
Theory gpuRun
Ancestors
  panSem panLang panProps vmProg vmFloatProg machine theorems arith helpers calls funs hostFuns vmStep vmLoop vmStepAll vmHost vmHostIo
  vmGpuProg vmGpuStep vmSys gpuProg gpuRep gpuLoad gpuLoadProg gpuChannel gpuSys chanProg chanRep chanOps chanCall
Libs
  preamble wordsLib vmTacsLib vmLookupLib

(* The GPU's theories have facts of these names too. *)
val layout_def = vmStepTheory.layout_def;
val mlb_word = vmHostIoTheory.mlb_word;

(* ---- Where things are ---- *)

(* What the instance needs of its GPU's block, which does not change: the block laid out, the io limit within its staging words, and no
   word vm_step reads or writes a cell of it. *)
Definition gpu_layout_def:
  gpu_layout gr ly gb dm k r m c h p <=>
    gpu_geom gr ly gb dm /\ gr.max_words < 2 ** 32 /\ p.io_cap <= 4 * ly.nsw /\ p.mem_size < 2 ** 62 /\
    !a. rd k r m c h p a ==> ~in_gpu gr ly gb a
End

(* The channel, the loader and the interpreter are in the program. *)
Definition gpu_code_in_def:
  gpu_code_in c <=> chan_in c /\ load_in c /\ gpu_in c /\ ops_in c
End

Theorem wr_rd:
  wr k r m h p a ==> rd k r m c h p a
Proof
  rw[wr_def, rd_def] >> metis_tac[]
QED

Theorem chan_rep_frame:
  chan_rep gr g M gb ly /\ gpu_geom gr ly gb dm /\ (!a. in_gpu gr ly gb a ==> M' a = M a) ==> chan_rep gr g M' gb ly
Proof
  strip_tac >> irule chan_rep_agree >> conj_tac >- metis_tac[] >> qexists_tac `M` >> simp[]
QED

(* The instance's memory is the host's bytes. *)
Theorem rep_host:
  rep k r m c h M dm be p s /\ gpu_layout gr ly gb dm k r m c h p ==>
  host_rep gr ly gb M dm be m <|mem := s.mem; size := p.mem_size|>
Proof
  rw[rep_def, gpu_layout_def, host_rep_def] >> first_x_assum irule >> simp[rd_def] >> metis_tac[]
QED

(* ---- The machine's step on the GPU capability, through gchan ---- *)

(* A byte call on the GPU capability that the machine does not refuse. *)
Definition gpu_call_def:
  gpu_call gc p s <=>
    s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\ fetch p s.pc = SOME (HostIo gc) /\ p.granted gc /\
    in_bounds p (w2n (s.regs 1)) (w2n (s.regs 2)) /\ in_bounds p (w2n (s.regs 3)) (w2n (s.regs 4)) /\
    w2n (s.regs 2) <= p.io_cap /\ w2n (s.regs 4) <= p.io_cap
End

(* What gchan answers for a call, its registers' words and the instance's memory. *)
Definition gcall_def:
  gcall gr p s g = gchan gr (s.regs 5) (w2n (s.regs 1)) (w2n (s.regs 2)) (w2n (s.regs 3)) (w2n (s.regs 4))
                     (<|mem := s.mem; size := p.mem_size|>, g)
End

Definition gcall_out_def:
  gcall_out gr p s g = gout gr (s.regs 5) (w2n (s.regs 1)) (w2n (s.regs 2)) (w2n (s.regs 3)) (w2n (s.regs 4))
                         (<|mem := s.mem; size := p.mem_size|>, g)
End

Theorem chan_step_size[local]:
  (FST (SND (chan_step gr op (h, g)))).size = h.size
Proof
  Cases_on `op` >> rw[chan_step_def] >> every_case_tac >> simp[]
QED

Theorem gcall_size:
  (FST (SND (gcall gr p s g))).size = p.mem_size
Proof
  rw[gcall_def, gchan_def] >> CASE_TAC >> simp[chan_step_size]
QED

Theorem step_gcall:
  gpu_call gc p s ==>
  step fo (gpu_hosts gc gr hst) p s (w, g) =
    (goto p (set_reg (set_reg s.regs 0 (reply_word (FST (gcall gr p s g)))) 1 (n2w (gcall_out gr p s g)))
       (FST (SND (gcall gr p s g))).mem (s with fuel := s.fuel - 1) (s.pc + 1), (w, SND (SND (gcall gr p s g))))
Proof
  strip_tac >> fs[gpu_call_def] >> DEP_REWRITE_TAC [gpu_hostio] >> conj_tac >- simp[step_cost_1] >>
  simp[step_cost_1, gcall_def, gcall_out_def, gchan_def, gout_def, vm_op_def] >> CASE_TAC >> simp[] >>
  pairarg_tac >> simp[]
QED

(* ---- rep after a call that goes on to the next instruction ---- *)

(* The control block, a register, a word of code: each apart from what else a step writes. *)
Theorem ctrl_apart:
  layout k r m c h dm p /\ MEM a (ctrl k) ==>
  rd k r m c h p a /\ (!i. i < 16 ==> a <> r + (n2w i << 3)) /\ (!j. j < p.mem_size ==> a <> byte_align (m + n2w j))
Proof
  rewrite_tac [layout_def, rd_def] >> rpt strip_tac >> metis_tac[]
QED

Theorem code_small:
  layout k r m c h dm p ==> 8 * p.code_len < 2 ** 64
Proof
  rewrite_tac [layout_def] >> strip_tac >> first_assum ACCEPT_TAC
QED

Theorem rep_goto:
  rep k r m c h M dm be p s /\ layout k r m c h dm p /\ s.pc < p.code_len /\ s.stat = Running /\ f < 2 ** 64 /\
  M' k = Word (if s.pc + 1 < p.code_len then n2w (s.pc + 1) else n2w s.pc) /\ M' (k + 8w) = Word (n2w f) /\
  M' (k + 16w) = Word (if s.pc + 1 < p.code_len then 0w else 2w) /\
  (!i. i < 16 ==> M' (r + (n2w i << 3)) = Word (rs i)) /\
  (!j. j < p.mem_size ==> mem_load_byte M' dm be (m + n2w j) = SOME (sm j)) /\
  (!a. rd k r m c h p a /\ a <> k /\ a <> k + 8w /\ a <> k + 16w /\ (!i. i < 16 ==> a <> r + (n2w i << 3)) /\
       (!j. j < p.mem_size ==> a <> byte_align (m + n2w j)) ==> M' a = M a) ==>
  rep k r m c h M' dm be p (goto p rs sm (s with fuel := f) (s.pc + 1))
Proof
  strip_tac >>
  `!a. MEM a (ctrl k) /\ a <> k /\ a <> k + 8w /\ a <> k + 16w ==> M' a = M a` by
    (rpt strip_tac >> drule_all ctrl_apart >> strip_tac >> first_x_assum irule >> asm_rewrite_tac []) >>
  `!u. rd k r m c h p (byte_align u) /\ ~MEM (byte_align u) (ctrl k) /\ (!i. i < 16 ==> byte_align u <> r + (n2w i << 3)) /\
       (!j. j < p.mem_size ==> byte_align u <> byte_align (m + n2w j)) ==>
       mem_load_byte M' dm be u = mem_load_byte M dm be u` by
    (rpt strip_tac >> irule mlb_word >> qpat_x_assum `!a. rd _ _ _ _ _ _ _ /\ _ ==> _` irule >> fs[ctrl_def]) >>
  `!j. j < 8 * p.code_len ==> mem_load_byte M' dm be (c + n2w j) = mem_load_byte M dm be (c + n2w j)` by
    (rpt strip_tac >> first_x_assum irule >> fs[layout_def] >> simp[rd_def] >> metis_tac[]) >>
  `!j. j < 24 + p.io_cap ==> mem_load_byte M' dm be (h.sb + n2w j) = mem_load_byte M dm be (h.sb + n2w j)` by
    (rpt strip_tac >> first_x_assum irule >> fs[layout_def, scratch_apart_def] >> simp[rd_def] >> metis_tac[]) >>
  `!j. j < 16 + p.io_cap ==> mem_load_byte M' dm be (h.ob + n2w j) = mem_load_byte M dm be (h.ob + n2w j)` by
    (rpt strip_tac >> first_x_assum irule >> fs[layout_def, scratch_apart_def] >> simp[rd_def] >> metis_tac[]) >>
  `!i. i < LENGTH h.caps ==> M' (h.tb + (n2w i << 3)) = M (h.tb + (n2w i << 3))` by
    (rpt strip_tac >> qpat_x_assum `!a. rd _ _ _ _ _ _ _ /\ _ ==> _` irule >> fs[layout_def] >> simp[rd_def] >> metis_tac[]) >>
  `!a. MEM a [k + 24w; k + 32w; k + 40w; k + 48w; k + 56w; k + 64w; k + 72w; k + 80w; k + 88w; k + 96w; k + 104w; k + 112w] ==>
       M' a = M a` by (rpt strip_tac >> first_x_assum irule >> fs[ctrl_def]) >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [DISJ_IMP_THM, FORALL_AND_THM]) >>
  imp_res_tac code_small >> qpat_x_assum `layout _ _ _ _ _ _ _` kall_tac >>
  fs[rep_def] >> rw[goto_def, stat_code_def] >> fs[]
QED

(* ---- gpu_chan, called ---- *)

(* gpu_chan takes no more than gchan_clk, however much clock it is given: it ends the same with more. *)
Theorem gpu_chan_bounded:
  chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ gr.max_words < 2 ** 32 /\ gpu_code_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  t.locals = FEMPTY |+ («g», ValWord gb) |+ («x5», ValWord x) |+ («m», ValWord pa) |+ («xa», ValWord (n2w xa)) |+
             («xl», ValWord (n2w xl)) |+ («ya», ValWord (n2w ya)) |+ («yl», ValWord (n2w yl)) /\
  xa + xl <= h.size /\ ya + yl <= h.size /\ xl <= 4 * ly.nsw /\ xl < 2 ** 32 /\ gchan_clk gr g h x xa xl yl <= t.clock ==>
  ?ck M'. evaluate (gpu_chan_body, (t : (64, 'ffi) panSem$state)) =
            (SOME (Return (ValWord (reply_word (FST (gchan gr x xa xl ya yl (h, g)))))),
             t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
          t.clock <= ck + gchan_clk gr g h x xa xl yl /\ ck <= t.clock /\
          chan_rep gr (SND (SND (gchan gr x xa xl ya yl (h, g)))) M' gb ly /\
          host_rep gr ly gb M' t.memaddrs t.be pa (FST (SND (gchan gr x xa xl ya yl (h, g)))) /\
          M' (ix gb 0) = Word (n2w (gout gr x xa xl ya yl (h, g))) /\
          !y. ~in_gpu gr ly gb y /\ (!j. j < h.size ==> y <> byte_align (pa + n2w j)) ==> M' y = t.memory y
Proof
  strip_tac >>
  mp_tac (ISPEC ``(t : (64, 'ffi) panSem$state) with clock := gchan_clk gr g h x xa xl yl`` (Q.GEN `t` gpu_chan_correct)) >>
  impl_tac >- fs[gpu_code_in_def] >> strip_tac >>
  drule evaluate_add_clock_eq >> disch_then (qspec_then `t.clock - gchan_clk gr g h x xa xl yl` mp_tac) >> simp[] >>
  `t with clock := t.clock = t` by simp[panSemTheory.state_component_equality] >> fs[] >> strip_tac >>
  drule evaluate_clock >> strip_tac >>
  qexistsl_tac [`t.clock + ck - gchan_clk gr g h x xa xl yl`, `M'`] >> fs[]
QED

(* ---- What the runner writes ---- *)

Theorem geom_gb[local]:
  gpu_geom gr ly gb dm ==> gb IN dm
Proof
  rw[gpu_geom_def] >> `MEM (gb, 26n) (regions gr ly gb)` by simp[regions_def] >> res_tac >>
  first_x_assum (qspec_then `0` mp_tac) >> simp[ix_def]
QED

val add_ne = prove(``((a : word64) = a + c <=> c = 0w) /\ (a + c = a <=> c = 0w)``, metis_tac[WORD_ADD_INV_0_EQ]);

Theorem goto_mem_at[local]:
  (a <> k /\ a <> k + 16w ==> goto_mem k tt clen M a = M a) /\
  (pc + 1 < 2 ** 64 /\ cl < 2 ** 64 ==>
   goto_mem k (n2w (pc + 1)) (n2w cl) M k = (if pc + 1 < cl then Word (n2w (pc + 1)) else M k) /\
   goto_mem k (n2w (pc + 1)) (n2w cl) M (k + 16w) = (if pc + 1 < cl then M (k + 16w) else Word 2w))
Proof
  rw[goto_mem_def, combinTheory.APPLY_UPDATE_THM, word_lo_n2w, add_ne] >> fs[]
QED

Theorem reg_inj[local]:
  i < 16 /\ j < 16 ==> ((r + (n2w i << 3) = r + (n2w j << 3) : word64) <=> i = j)
Proof
  rw[WORD_EQ_ADD_LCANCEL, WORD_MUL_LSL, word_mul_n2w]
QED

Theorem reg_01[local]:
  i < 16 ==> ((r + (n2w i << 3) = (r : word64)) <=> i = 0) /\ ((r + (n2w i << 3) = r + 8w) <=> i = 1) /\
             ((r = r + (n2w i << 3)) <=> i = 0) /\ ((r + 8w = r + (n2w i << 3)) <=> i = 1)
Proof
  strip_tac >> `((r + (n2w i << 3) = (r : word64)) <=> i = 0) /\ ((r + (n2w i << 3) = r + 8w) <=> i = 1)` by
    (mp_tac (Q.INST [`j` |-> `0`] reg_inj) >> mp_tac (Q.INST [`j` |-> `1`] reg_inj) >> simp[]) >>
  metis_tac[]
QED

(* Registers 0 and 1 written, and register 0 alone. *)
Theorem regs_set[local]:
  (!i. i < 16 ==> (M : word64 -> 64 word_lab) (r + (n2w i << 3)) = Word (rs i)) ==>
  (!i. i < 16 ==> ((r =+ Word a) M) (r + (n2w i << 3)) = Word (set_reg rs 0 a i)) /\
  (!x. (!i. i < 16 ==> x <> r + (n2w i << 3)) ==> ((r =+ Word a) M) x = M x) /\
  (!i. i < 16 ==> ((r + 8w =+ Word b) ((r =+ Word a) M)) (r + (n2w i << 3)) = Word (set_reg (set_reg rs 0 a) 1 b i)) /\
  (!x. (!i. i < 16 ==> x <> r + (n2w i << 3)) ==> ((r + 8w =+ Word b) ((r =+ Word a) M)) x = M x)
Proof
  strip_tac >> rpt conj_tac >> rpt strip_tac
  >- (imp_res_tac reg_01 >> asm_rewrite_tac [set_reg_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> fs[])
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp[combinTheory.APPLY_UPDATE_THM])
  >- (imp_res_tac reg_01 >> asm_rewrite_tac [set_reg_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> fs[])
  >> first_assum (qspec_then `0` mp_tac) >> first_x_assum (qspec_then `1` mp_tac) >> simp[combinTheory.APPLY_UPDATE_THM]
QED

(* A lemma used on the goal, the variables its conclusion does not name given: its hypotheses come out in its own order. A state in it
   takes its type, which the FFI's is part of, from the goal's t. *)
fun inst_vars subs (asl, w) th0 =
  let val fvs = free_varsl (w :: asl)
      fun tvar vs = List.find (fn v => fst (dest_var v) = "t") vs
      val th = case (tvar (free_vars (concl th0)), tvar fvs) of
                 (SOME v, SOME v') => INST_TYPE (match_type (type_of v) (type_of v')) th0
               | _ => th0
      fun var nm = hd (List.filter (fn v => fst (dest_var v) = nm) (free_vars (concl th)))
  in INST (map (fn (nm, q) => let val v = var nm in v |-> Parse.typed_parse_in_context (type_of v) fvs q end) subs) th end;
fun apply_tac th subs (g as (asl, w)) =
  let val th1 = inst_vars subs g th
      val (s1, ty) = match_term (snd (dest_imp (concl th1))) w
  in MATCH_MP_TAC (INST s1 (INST_TYPE ty th1)) g end;

fun use_tac th subs g = mp_tac (inst_vars subs g th) g;

(* rep after the fuel is spent, M1; the instance's memory changed, M2; registers written, M3; and the pc moved on. *)
Theorem rep_after[local]:
  rep k r m c h M dm be p s /\ layout k r m c h dm p /\ s.stat = Running /\ s.pc < p.code_len /\
  (!a. rd k r m c h p a /\ (!j. j < p.mem_size ==> a <> byte_align (m + n2w j)) ==>
       M2 a = (k + 8w =+ Word (n2w (s.fuel - 1))) M a) /\
  (!j. j < p.mem_size ==> mem_load_byte M2 dm be (m + n2w j) = SOME (sm j)) /\
  (!i. i < 16 ==> M3 (r + (n2w i << 3)) = Word (rs i)) /\ (!a. (!i. i < 16 ==> a <> r + (n2w i << 3)) ==> M3 a = M2 a) ==>
  rep k r m c h (goto_mem k (n2w (s.pc + 1)) (n2w p.code_len) M3) dm be p (goto p rs sm (s with fuel := s.fuel - 1) (s.pc + 1))
Proof
  strip_tac >> apply_tac rep_goto [("M", `M`)] >> asm_rewrite_tac [] >>
  `s.fuel < 2 ** 64 /\ s.pc < 2 ** 64 /\ 8 * p.code_len < 2 ** 64` by (imp_res_tac code_small >> fs[rep_def]) >>
  `s.pc + 1 < 2 ** 64 /\ p.code_len < 2 ** 64 /\ s.fuel - 1 < 2 ** 64` by fs[] >>
  `!a. MEM a (ctrl k) ==> rd k r m c h p a /\ (!j. j < p.mem_size ==> a <> byte_align (m + n2w j)) /\
                          (!i. i < 16 ==> a <> r + (n2w i << 3))` by metis_tac[ctrl_apart] >>
  `!a. MEM a (ctrl k) ==> M3 a = (k + 8w =+ Word (n2w (s.fuel - 1))) M a` by metis_tac[] >>
  `M3 k = M k /\ M3 (k + 8w) = Word (n2w (s.fuel - 1)) /\ M3 (k + 16w) = M (k + 16w)` by
    (rpt conj_tac >> first_x_assum (fn th => DEP_REWRITE_TAC [th]) >>
     simp[ctrl_def, combinTheory.APPLY_UPDATE_THM, add_ne]) >>
  `M k = Word (n2w s.pc) /\ M (k + 16w) = Word 0w` by fs[rep_def, stat_code_def] >>
  `!i. i < 16 ==> r + (n2w i << 3) <> k /\ r + (n2w i << 3) <> k + 16w` by
    (rpt strip_tac >> `~MEM (r + (n2w i << 3)) (ctrl k)` by fs[layout_def] >> fs[ctrl_def]) >>
  `!j. j < p.mem_size ==> byte_align (m + n2w j) <> k /\ byte_align (m + n2w j) <> k + 16w /\
                          !i. i < 16 ==> byte_align (m + n2w j) <> r + (n2w i << 3)` by
    (rpt strip_tac >> `~MEM (byte_align (m + n2w j)) (ctrl k)` by fs[layout_def] >> fs[ctrl_def, layout_def] >> metis_tac[]) >>
  `k + 8w <> k /\ k + 8w <> k + 16w` by simp[add_ne] >> rpt conj_tac
  >- fs[]
  >- (simp[goto_mem_at] >> rw[])
  >- simp[goto_mem_at]
  >- (simp[goto_mem_at] >> rw[])
  >- (rpt strip_tac >> simp[goto_mem_at])
  >- (rpt strip_tac >>
      `mem_load_byte (goto_mem k (n2w (s.pc + 1)) (n2w p.code_len) M3) dm be (m + n2w j) = mem_load_byte M2 dm be (m + n2w j)`
        suffices_by simp[] >>
      irule mlb_word >> simp[goto_mem_at])
  >> (rpt strip_tac >> simp[goto_mem_at] >>
      `M3 a = M2 a` by metis_tac[] >> simp[combinTheory.APPLY_UPDATE_THM])
QED

(* ---- One pass ---- *)

(* What one pass may cost: what vm_step may, the table's scan once more, and for a call of the channel what that takes. *)
Definition gstep_clk_def:
  gstep_clk h gc gr p s g = step_clock h p + LENGTH h.caps + 20 +
    (if gpu_call gc p s then gchan_clk gr g <|mem := s.mem; size := p.mem_size|> (s.regs 5) (w2n (s.regs 1)) (w2n (s.regs 2)) (w2n (s.regs 4))
     else 0)
End

val lookup_gpu_chan = save_thm ("lookup_gpu_chan", lookup_from chan_in_def chan_code_def "gpu_chan");

val step_hyp = ``rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
  chan_rep gr g t.memory gb ly /\ gpu_layout gr ly gb t.memaddrs k r m c h p /\ gc < 2 ** 64 /\
  core_in t.code /\ float_in t.code /\ gpu_code_in t.code /\ host_ok t.ffi.oracle /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («gc», ValWord (n2w gc)) |+ («g», ValWord gb) /\ gstep_clk h gc gr p s g <= t.clock``;
val step_concl = ``?ck M'. evaluate (vm_gpu_step_body, (t : (64, 'ffi) panSem$state)) =
      (SOME (Return (ValWord 0w)),
       t with <| locals := FEMPTY; clock := ck; memory := M';
                 ffi := FST (SND (step ieee_ops (gpu_hosts gc gr ffi_hosts) p s (t.ffi, g))) |>) /\
    (!a. ~wr k r m h p a /\ ~in_gpu gr ly gb a ==> M' a = t.memory a) /\
    t.clock <= ck + gstep_clk h gc gr p s g /\ ck <= t.clock /\
    rep k r m c h M' t.memaddrs t.be p (FST (step ieee_ops (gpu_hosts gc gr ffi_hosts) p s (t.ffi, g))) /\
    chan_rep gr (SND (SND (step ieee_ops (gpu_hosts gc gr ffi_hosts) p s (t.ffi, g)))) M' gb ly``;

(* The instance's words are none of the GPU's cells, in the forms the proof meets. *)
Theorem apart[local]:
  gpu_layout gr ly gb dm k r m c h p /\ in_gpu gr ly gb a ==>
  ~MEM a (ctrl k) /\ (!i. i < 16 ==> a <> r + (n2w i << 3)) /\ (!j. j < p.mem_size ==> a <> byte_align (m + n2w j)) /\
  a <> r /\ a <> r + 8w
Proof
  rewrite_tac [gpu_layout_def] >> strip_tac >> `~rd k r m c h p a` by metis_tac[] >> pop_assum mp_tac >>
  rewrite_tac [rd_def, DE_MORGAN_THM] >> strip_tac >>
  `!i. i < 16 ==> a <> r + (n2w i << 3)` by metis_tac[] >>
  `!j. j < p.mem_size ==> a <> byte_align (m + n2w j)` by metis_tac[] >> asm_rewrite_tac [] >>
  qpat_x_assum `!i. i < 16 ==> a <> _` (fn th => mp_tac (Q.SPEC `0` th) >> mp_tac (Q.SPEC `1` th)) >> simp[]
QED

Theorem wr_apart[local]:
  ~wr k r m h p a ==>
  ~MEM a (ctrl k) /\ (!i. i < 16 ==> a <> r + (n2w i << 3)) /\ (!j. j < p.mem_size ==> a <> byte_align (m + n2w j)) /\
  a <> r /\ a <> r + 8w
Proof
  rewrite_tac [wr_def, DE_MORGAN_THM] >> strip_tac >>
  `!i. i < 16 ==> a <> r + (n2w i << 3)` by metis_tac[] >>
  `!j. j < p.mem_size ==> a <> byte_align (m + n2w j)` by metis_tac[] >> asm_rewrite_tac [] >>
  qpat_x_assum `!i. i < 16 ==> a <> _` (fn th => mp_tac (Q.SPEC `0` th) >> mp_tac (Q.SPEC `1` th)) >> simp[]
QED

(* A word that is neither the control block's nor register 0 or 1 is as it was when the pc and those registers are written. *)
Theorem goto_other[local]:
  ~MEM a (ctrl k) /\ a <> r /\ a <> r + 8w ==>
  goto_mem k tt clen ((r + 8w =+ v) ((r =+ w) M)) a = M a /\ goto_mem k tt clen ((r =+ w) M) a = M a
Proof
  strip_tac >> fs[ctrl_def] >> simp[goto_mem_at, combinTheory.APPLY_UPDATE_THM]
QED

(* The GPU and the instance's bytes are still there when the fuel is spent. *)
Theorem spent[local]:
  rep k r m c h M dm be p s /\ layout k r m c h dm p /\ chan_rep gr g M gb ly /\ gpu_layout gr ly gb dm k r m c h p ==>
  chan_rep gr g ((k + 8w =+ v) M) gb ly /\ host_rep gr ly gb ((k + 8w =+ v) M) dm be m <|mem := s.mem; size := p.mem_size|>
Proof
  strip_tac >> conj_tac
  >- (apply_tac chan_rep_frame [("M", `M`), ("dm", `dm`)] >> asm_rewrite_tac [] >> conj_tac >- fs[gpu_layout_def] >>
      rpt strip_tac >> drule_all apart >> simp[ctrl_def, combinTheory.APPLY_UPDATE_THM]) >>
  drule_all rep_host >> rw[host_rep_def] >> res_tac >>
  `mem_load_byte ((k + 8w =+ v) M) dm be (m + n2w j) = mem_load_byte M dm be (m + n2w j)` by
    (irule mlb_word >> `~MEM (byte_align (m + n2w j)) (ctrl k)` by fs[layout_def] >> fs[ctrl_def, combinTheory.APPLY_UPDATE_THM]) >>
  simp[]
QED

Theorem reg_apart[local]:
  layout k r m c h dm p /\ gpu_layout gr ly gb dm k r m c h p /\ i < 16 ==>
  ~in_gpu gr ly gb (r + (n2w i << 3)) /\ !j. j < p.mem_size ==> r + (n2w i << 3) <> byte_align (m + n2w j)
Proof
  rpt strip_tac >- (drule_all apart >> strip_tac >> res_tac >> fs[]) >>
  qpat_x_assum `layout _ _ _ _ _ _ _` mp_tac >> rewrite_tac [layout_def] >> strip_tac >> res_tac >> fs[]
QED

Theorem rd_apart[local]:
  gpu_layout gr ly gb dm k r m c h p /\ rd k r m c h p a ==> ~in_gpu gr ly gb a
Proof
  rewrite_tac [gpu_layout_def] >> rpt strip_tac >> res_tac
QED

(* A byte call the machine does not refuse: the channel's. *)
Theorem step_call[local]:
  ^step_hyp /\ gpu_call gc p s ==> ^step_concl
Proof
  strip_tac >> drule_all step_reads >> strip_tac >>
  use_tac spent [("M", `t.memory`), ("dm", `t.memaddrs`), ("be", `t.be`), ("v", `Word (n2w (s.fuel - 1))`)] >>
  (impl_tac >- asm_rewrite_tac []) >> strip_tac >>
  qabbrev_tac `M1 = (k + 8w =+ Word (n2w (s.fuel - 1))) t.memory` >>
  `gstep_clk h gc gr p s g = step_clock h p + LENGTH h.caps + 20 + gchan_clk gr g <|mem := s.mem; size := p.mem_size|> (s.regs 5)
     (w2n (s.regs 1)) (w2n (s.regs 2)) (w2n (s.regs 4))` by simp[gstep_clk_def] >>
  qabbrev_tac `GC = gchan_clk gr g <|mem := s.mem; size := p.mem_size|> (s.regs 5) (w2n (s.regs 1)) (w2n (s.regs 2)) (w2n (s.regs 4))` >>
  fs[gpu_call_def] >>
  `gpu_call gc p s` by simp[gpu_call_def] >>
  `gpu_geom gr ly gb t.memaddrs /\ gr.max_words < 2 ** 32 /\ p.io_cap <= 4 * ly.nsw` by fs[gpu_layout_def] >>
  `p.io_cap < 2 ** 32` by fs[rep_def] >>
  `chan_in t.code` by fs[gpu_code_in_def] >>
  use_tac (gpu_chan_bounded)
    [("t", `t with <|locals := FEMPTY |+ («g», ValWord gb) |+ («x5», ValWord (s.regs 5)) |+
             («m», ValWord m) |+ («xa», ValWord (s.regs 1)) |+ («xl», ValWord (s.regs 2)) |+ («ya», ValWord (s.regs 3)) |+
             («yl», ValWord (s.regs 4)); memory := M1; clock := t.clock - (LENGTH h.caps + 9)|>`),
     ("xa", `w2n (s.regs 1)`), ("xl", `w2n (s.regs 2)`), ("ya", `w2n (s.regs 3)`), ("yl", `w2n (s.regs 4)`), ("x", `s.regs 5`),
     ("pa", `m`), ("h", `<|mem := s.mem; size := p.mem_size|>`)] >>
  (impl_tac >- (simp[] >> fs[in_bounds_def])) >> strip_tac >>
  fs[GSYM gcall_def, GSYM gcall_out_def] >>
  `1 <= ck /\ t.clock <= ck + (GC + LENGTH h.caps + 9)` by (qunabbrev_tac `GC` >> decide_tac) >>
  `!a. ~in_gpu gr ly gb a /\ (!j. j < p.mem_size ==> a <> byte_align (m + n2w j)) ==> M' a = M1 a` by fs[] >>
  `!a. MEM a (ctrl k) ==> M' a = M1 a` by
    (rpt strip_tac >> drule_all ctrl_apart >> strip_tac >> first_x_assum irule >> asm_rewrite_tac [] >> metis_tac[apart]) >>
  `M' (k + 32w) = Word r /\ M' (k + 64w) = Word (n2w p.code_len)` by
    (conj_tac >> first_x_assum (fn th => DEP_REWRITE_TAC [th]) >> simp[ctrl_def, Abbr `M1`, combinTheory.APPLY_UPDATE_THM]) >>
  `gb IN t.memaddrs /\ M' gb = Word (n2w (gcall_out gr p s g))` by
    (drule geom_gb >> simp[] >> fs[ix_def]) >>
  use_tac vm_gpu_step_call
    [("body", `gpu_chan_body`), ("M2", `M'`), ("ret", `reply_word (FST (gcall gr p s g))`), ("len", `n2w (gcall_out gr p s g)`),
     ("nl", `FEMPTY |+ («g», ValWord gb) |+ («x5», ValWord (s.regs 5)) |+ («m», ValWord m) |+ («xa», ValWord (s.regs 1)) |+
             («xl», ValWord (s.regs 2)) |+ («ya», ValWord (s.regs 3)) |+ («yl», ValWord (s.regs 4))`)] >>
  (impl_tac >- (simp[lookup_gpu_chan] >> fs[])) >> strip_tac >>
  simp[step_gcall] >>
  qexistsl_tac [`ck - 1`, `goto_mem k (n2w (s.pc + 1)) (n2w p.code_len)
     ((r + 8w =+ Word (n2w (gcall_out gr p s g))) ((r =+ Word (reply_word (FST (gcall gr p s g)))) M'))`] >>
  rpt conj_tac
  >- simp[panSemTheory.state_component_equality]
  >- (rpt strip_tac >> drule wr_apart >> strip_tac >> asm_simp_tac bool_ss [goto_other] >>
      `M' a = M1 a` by (qpat_assum `!a. ~in_gpu _ _ _ _ /\ _ ==> _` irule >> asm_rewrite_tac []) >>
      pop_assum SUBST1_TAC >> fs[ctrl_def, Abbr `M1`, combinTheory.APPLY_UPDATE_THM])
  >- fs[]
  >- fs[]
  >- (apply_tac rep_after [("M", `t.memory`), ("M2", `M'`)] >> asm_rewrite_tac [] >>
      `!i. i < 16 ==> M' (r + (n2w i << 3)) = Word (s.regs i)` by
        (rpt strip_tac >> `M' (r + (n2w i << 3)) = M1 (r + (n2w i << 3))` by
           (qpat_assum `!a. ~in_gpu _ _ _ _ /\ _ ==> _` irule >> drule_all reg_apart >> simp[]) >>
         pop_assum SUBST1_TAC >> `~MEM (r + (n2w i << 3)) (ctrl k)` by fs[layout_def] >>
         fs[ctrl_def, Abbr `M1`, combinTheory.APPLY_UPDATE_THM, rep_def]) >>
      use_tac regs_set [("M", `M'`), ("rs", `s.regs`), ("a", `reply_word (FST (gcall gr p s g))`), ("b", `n2w (gcall_out gr p s g)`)] >>
      (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >> rpt conj_tac
      >- (rpt strip_tac >> `M' a = M1 a` suffices_by simp[Abbr `M1`] >> qpat_assum `!a. ~in_gpu _ _ _ _ /\ _ ==> _` irule >>
          drule_all rd_apart >> asm_rewrite_tac [])
      >- (rpt strip_tac >> fs[host_rep_def, gcall_size])
      >> first_assum ACCEPT_TAC)
  >> (apply_tac (Q.INST [`M'` |-> `M1`] chan_rep_frame) [("M", `M'`), ("dm", `t.memaddrs`)] >> asm_rewrite_tac [] >> rpt strip_tac >> drule_all apart >>
      strip_tac >> asm_simp_tac bool_ss [goto_other])
QED

(* A word call: 0 in register 0. *)
Theorem step_host[local]:
  ^step_hyp /\ s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\ p.granted gc /\ fetch p s.pc = SOME (Host gc) ==> ^step_concl
Proof
  strip_tac >> drule_all step_reads >> strip_tac >>
  use_tac spent [("M", `t.memory`), ("dm", `t.memaddrs`), ("be", `t.be`), ("v", `Word (n2w (s.fuel - 1))`)] >>
  (impl_tac >- asm_rewrite_tac []) >> strip_tac >>
  `step_clock h p + LENGTH h.caps + 20 <= gstep_clk h gc gr p s g` by simp[gstep_clk_def] >>
  mp_tac vm_gpu_step_host >> impl_tac >- (simp[] >> fs[]) >> strip_tac >>
  `step ieee_ops (gpu_hosts gc gr ffi_hosts) p s (t.ffi, g) =
     (goto p (set_reg s.regs 0 0w) s.mem (s with fuel := s.fuel - 1) (s.pc + 1), (t.ffi, g))` by
    (DEP_REWRITE_TAC [gpu_host_word] >> simp[step_cost_1]) >>
  simp[] >>
  qexistsl_tac [`t.clock - (LENGTH h.caps + 3)`, `goto_mem k (n2w (s.pc + 1)) (n2w p.code_len)
     ((r =+ Word 0w) ((k + 8w =+ Word (n2w (s.fuel - 1))) t.memory))`] >> rpt conj_tac
  >- simp[panSemTheory.state_component_equality]
  >- (rpt strip_tac >> drule wr_apart >> strip_tac >> asm_simp_tac bool_ss [goto_other] >>
      fs[ctrl_def, combinTheory.APPLY_UPDATE_THM])
  >- fs[]
  >- fs[]
  >- (apply_tac rep_after [("M", `t.memory`), ("M2", `(k + 8w =+ Word (n2w (s.fuel - 1))) t.memory`)] >> asm_rewrite_tac [] >>
      `!i. i < 16 ==> ((k + 8w =+ Word (n2w (s.fuel - 1))) t.memory) (r + (n2w i << 3)) = Word (s.regs i)` by
        (rpt strip_tac >> `~MEM (r + (n2w i << 3)) (ctrl k)` by fs[layout_def] >>
         fs[ctrl_def, combinTheory.APPLY_UPDATE_THM, rep_def]) >>
      use_tac regs_set [("M", `(k + 8w =+ Word (n2w (s.fuel - 1))) t.memory`), ("rs", `s.regs`), ("a", `0w`), ("b", `0w`)] >>
      (impl_tac >- first_assum ACCEPT_TAC) >> strip_tac >> rpt conj_tac
      >- (rpt strip_tac >> fs[host_rep_def])
      >> first_assum ACCEPT_TAC)
  >> (apply_tac chan_rep_frame [("M", `(k + 8w =+ Word (n2w (s.fuel - 1))) t.memory`), ("dm", `t.memaddrs`)] >> asm_rewrite_tac [] >>
      conj_tac >- fs[gpu_layout_def] >> rpt strip_tac >> drule_all apart >> strip_tac >> asm_simp_tac bool_ss [goto_other])
QED

(* One pass of vm_gpu_step is one machine step with gpu_hosts: memory after it represents the machine and the GPU after, the FFI state
   the rest of the world, and only the words vm_step may write and the GPU's cells have changed. *)
Theorem vm_gpu_step_correct:
  ^step_hyp ==> ^step_concl
Proof
  strip_tac >> Cases_on `gpu_call gc p s` >- (irule step_call >> simp[]) >>
  Cases_on `s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\ p.granted gc /\ fetch p s.pc = SOME (Host gc)`
  >- (irule step_host >> simp[]) >>
  `~(s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\ p.granted gc /\
     (fetch p s.pc = SOME (Host gc) \/
      fetch p s.pc = SOME (HostIo gc) /\ in_bounds p (w2n (s.regs 1)) (w2n (s.regs 2)) /\
      in_bounds p (w2n (s.regs 3)) (w2n (s.regs 4)) /\ w2n (s.regs 2) <= p.io_cap /\ w2n (s.regs 4) <= p.io_cap))` by
    (fs[gpu_call_def] >> metis_tac[]) >>
  `step_clock h p + LENGTH h.caps + 20 <= gstep_clk h gc gr p s g` by simp[gstep_clk_def] >>
  mp_tac vm_gpu_step_other >> impl_tac >- (simp[] >> fs[]) >> strip_tac >>
  `step ieee_ops (gpu_hosts gc gr ffi_hosts) p s (t.ffi, g) =
     (let (s', w') = step ieee_ops ffi_hosts p s t.ffi in (s', (w', g)))` by
    (irule step_lift_gen >> simp[step_cost_1] >> metis_tac[DECIDE ``1 <= n <=> n <> 0n``]) >>
  Cases_on `step ieee_ops ffi_hosts p s t.ffi` >> fs[] >>
  qexistsl_tac [`ck`, `M'`] >> simp[] >> conj_tac >- fs[frame_def] >>
  apply_tac chan_rep_frame [("M", `t.memory`), ("dm", `t.memaddrs`)] >> asm_rewrite_tac [] >> conj_tac >- fs[gpu_layout_def] >>
  rpt strip_tac >> fs[frame_def] >> first_x_assum irule >> strip_tac >> imp_res_tac wr_rd >> metis_tac[rd_apart]
QED

(* ---- The loops ---- *)

(* The hosts never change the oracle, the GPU's included. *)
Theorem gstep_oracle:
  (FST (SND (step fo (gpu_hosts gc gr ffi_hosts) p s (w, g)))).oracle = w.oracle
Proof
  Cases_on `gpu_call gc p s` >- simp[step_gcall] >>
  Cases_on `s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\ p.granted gc /\ fetch p s.pc = SOME (Host gc)`
  >- (DEP_REWRITE_TAC [gpu_host_word] >> simp[step_cost_1]) >>
  DEP_REWRITE_TAC [step_lift_gen] >> conj_tac
  >- (qpat_x_assum `~gpu_call _ _ _` mp_tac >> rewrite_tac [gpu_call_def, step_cost_1, DECIDE ``1 <= n <=> n <> 0n``] >> metis_tac[]) >>
  Cases_on `step fo ffi_hosts p s w` >> simp[] >> mp_tac step_oracle >> simp[]
QED

val lookup_vm_gpu_step = save_thm ("lookup_vm_gpu_step", lookup_from gpu_run_in_def gpu_run_code_def "vm_gpu_step");

Theorem call_vm_gpu_step:
  rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
  chan_rep gr g t.memory gb ly /\ gpu_layout gr ly gb t.memaddrs k r m c h p /\ gc < 2 ** 64 /\
  core_in t.code /\ float_in t.code /\ gpu_code_in t.code /\ gpu_run_in t.code /\ host_ok t.ffi.oracle /\
  FLOOKUP t.locals «k» = SOME (ValWord k) /\ FLOOKUP t.locals «gc» = SOME (ValWord (n2w gc)) /\
  FLOOKUP t.locals «g» = SOME (ValWord gb) /\ gstep_clk h gc gr p s g + 1 <= t.clock ==>
  ?ck M'. evaluate (DecCall rt One «vm_gpu_step» [Var Local «k»; Var Local «gc»; Var Local «g»] p1, t) =
      (\(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord 0w) (t with <| clock := ck; memory := M';
           ffi := FST (SND (step ieee_ops (gpu_hosts gc gr ffi_hosts) p s (t.ffi, g))) |>))) /\
    (!a. ~wr k r m h p a /\ ~in_gpu gr ly gb a ==> M' a = t.memory a) /\
    t.clock <= ck + (gstep_clk h gc gr p s g + 1) /\ ck < t.clock /\
    rep k r m c h M' t.memaddrs t.be p (FST (step ieee_ops (gpu_hosts gc gr ffi_hosts) p s (t.ffi, g))) /\
    chan_rep gr (SND (SND (step ieee_ops (gpu_hosts gc gr ffi_hosts) p s (t.ffi, g)))) M' gb ly
Proof
  strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («k», ValWord k) |+ («gc», ValWord (n2w gc)) |+ («g», ValWord gb)`]
            vm_gpu_step_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >> qexistsl_tac [`ck`, `M'`] >> fs[dec_clock_def] >>
  irule EQ_TRANS >> irule_at Any deccall_word >>
  simp[OPT_MMAP_def, eval_def, lookup_vm_gpu_step, dec_clock_def] >>
  qmatch_goalsub_abbrev_tac `t with <|locals := _; memory := _; clock := _; ffi := F1|>` >>
  `t with <|locals := t.locals; memory := M'; clock := ck; ffi := F1|> = t with <|memory := M'; clock := ck; ffi := F1|>`
     by simp[panSemTheory.state_component_equality] >> simp[]
QED

Theorem res_var_other[local]:
  x <> y ==> FLOOKUP (res_var l (x, v)) y = FLOOKUP l y
Proof
  Cases_on `v` >> rw[res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]
QED

Theorem seq_annot[local]:
  evaluate (Seq (Annot a b) X, s) = evaluate (X, s)
Proof
  simp[evaluate_def]
QED

val is_con = fn c => fn t => (fst (dest_const (fst (strip_comb t))) = c) handle _ => false;
val mem_ss1 = [mem_load_def, mem_stores_def, mem_store_def, flatten_def, combinTheory.APPLY_UPDATE_THM, flag];
val cgs = Q.INST [`rt` |-> `«z»`] (SPEC_ALL call_vm_gpu_step);
fun cont_of W = rand (find_term (is_con "DecCall") W);
fun with_cont W = INST [valOf (List.find (fn v => fst (dest_var v) = "p1") (free_vars (concl cgs))) |-> cont_of W] cgs;

(* The clock a run takes: what each step takes from where the run has got to, and three ticks for the loop and the calls. *)
Definition grun_clk_def:
  grun_clk h gc gr p 0 s w g = 0 /\
  grun_clk h gc gr p (SUC n) s (w : 'ffi ffi_state) g =
    if s.stat <> Running then 0
    else let (s', (w', g')) = step ieee_ops (gpu_hosts gc gr ffi_hosts) p s (w, g) in
         gstep_clk h gc gr p s g + 3 + grun_clk h gc gr p n s' w' g'
End

val RW = find_term (is_con "While") (rhs (concl vm_gpu_run_body_def));

(* The loop of vm_gpu_run, with steps enough for the fuel. *)
Theorem run_loop[local]:
  !n s (t : (64, 'ffi) panSem$state) g.
    rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
    chan_rep gr g t.memory gb ly /\ gpu_layout gr ly gb t.memaddrs k r m c h p /\ gc < 2 ** 64 /\
    core_in t.code /\ float_in t.code /\ gpu_code_in t.code /\ gpu_run_in t.code /\ host_ok t.ffi.oracle /\
    FLOOKUP t.locals «k» = SOME (ValWord k) /\ FLOOKUP t.locals «gc» = SOME (ValWord (n2w gc)) /\
    FLOOKUP t.locals «g» = SOME (ValWord gb) /\ FLOOKUP t.locals «s» = SOME (ValWord (stat_code s.stat)) /\
    (s.stat = Running ==> s.fuel < n) /\ grun_clk h gc gr p n s t.ffi g <= t.clock ==>
    ?ck M' lcs. evaluate (^RW, t) =
        (NONE, t with <|locals := lcs; clock := ck; memory := M';
                        ffi := FST (SND (run ieee_ops (gpu_hosts gc gr ffi_hosts) n p s (t.ffi, g)))|>) /\
      FLOOKUP lcs «s» = SOME (ValWord (stat_code (FST (run ieee_ops (gpu_hosts gc gr ffi_hosts) n p s (t.ffi, g))).stat)) /\
      (!a. ~wr k r m h p a /\ ~in_gpu gr ly gb a ==> M' a = t.memory a) /\
      (FST (run ieee_ops (gpu_hosts gc gr ffi_hosts) n p s (t.ffi, g))).stat <> Running /\
      rep k r m c h M' t.memaddrs t.be p (FST (run ieee_ops (gpu_hosts gc gr ffi_hosts) n p s (t.ffi, g))) /\
      chan_rep gr (SND (SND (run ieee_ops (gpu_hosts gc gr ffi_hosts) n p s (t.ffi, g)))) M' gb ly
Proof
  Induct >> rpt strip_tac >> Cases_on `s.stat = Running` >> fs[] >>
  TRY (ONCE_REWRITE_TAC [evaluate_def] >> simp[eval_def, asmTheory.word_cmp_def, stat_code_0, run_stopped] >>
       qexistsl_tac [`t.clock`, `t.memory`, `t.locals`] >> simp[panSemTheory.state_component_equality] >> NO_TAC) >>
  qpat_x_assum `grun_clk _ _ _ _ _ _ _ _ <= _` mp_tac >> simp[grun_clk_def] >> pairarg_tac >> simp[] >> strip_tac >>
  ONCE_REWRITE_TAC [evaluate_def] >> simp[eval_def, asmTheory.word_cmp_def, stat_code_def] >> simp[seq_annot] >>
  qmatch_goalsub_abbrev_tac `evaluate (DecCall _ _ _ _ _, T1)` >>
  mp_tac (Q.INST [`t` |-> `T1`] (with_cont RW)) >> (impl_tac >- simp[Abbr `T1`, dec_clock_def]) >>
  qunabbrev_tac `T1` >> asm_simp_tac (srw_ss()) [dec_clock_def] >> strip_tac >> asm_simp_tac (srw_ss()) [] >>
  `k + 16w IN t.memaddrs /\ M' (k + 16w) = Word (stat_code s'.stat)` by fs[layout_def, ctrl_def, rep_def] >>
  simp (mem_ss1 @ run_ss @ [seq_annot]) >>
  qmatch_goalsub_abbrev_tac `evaluate (_, st2)` >>
  `w'.oracle = t.ffi.oracle` by metis_tac[gstep_oracle, pairTheory.FST, pairTheory.SND] >>
  first_x_assum (qspecl_then [`s'`, `st2`, `g'`] mp_tac) >>
  impl_tac
  >- (simp[Abbr `st2`, res_var_other, FLOOKUP_UPDATE] >>
      qspecl_then [`ieee_ops`, `gpu_hosts gc gr ffi_hosts`, `p`, `s`, `(t.ffi, g)`] mp_tac step_progress >> simp[] >>
      rpt strip_tac >> res_tac >> decide_tac) >>
  strip_tac >> qexistsl_tac [`ck'`, `M''`, `lcs`] >> fs[Abbr `st2`, panSemTheory.state_component_equality, run_def]
QED

(* vm_gpu_run against run: from a running machine and its GPU, with the clock its steps take, it returns the status of the stopped
   machine run gives with gpu_hosts, memory representing that machine and its GPU, and the FFI state the rest of the world. *)
Theorem vm_gpu_run_correct:
  rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ s.stat = Running /\
  chan_rep gr g t.memory gb ly /\ gpu_layout gr ly gb t.memaddrs k r m c h p /\ gc < 2 ** 64 /\
  core_in t.code /\ float_in t.code /\ gpu_code_in t.code /\ gpu_run_in t.code /\ host_ok t.ffi.oracle /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («gc», ValWord (n2w gc)) |+ («g», ValWord gb) /\
  grun_clk h gc gr p (SUC s.fuel) s t.ffi g <= t.clock /\
  run ieee_ops (gpu_hosts gc gr ffi_hosts) (SUC s.fuel) p s (t.ffi, g) = (s', (w', g')) ==>
  ?ck M'. evaluate (vm_gpu_run_body, t) =
      (SOME (Return (ValWord (stat_code s'.stat))), t with <|locals := FEMPTY; clock := ck; memory := M'; ffi := w'|>) /\
    (!a. ~wr k r m h p a /\ ~in_gpu gr ly gb a ==> M' a = t.memory a) /\ s'.stat <> Running /\
    rep k r m c h M' t.memaddrs t.be p s' /\ chan_rep gr g' M' gb ly
Proof
  rpt strip_tac >> simp (vm_gpu_run_body_def :: seq_annot :: run_ss) >>
  qspecl_then [`SUC s.fuel`, `s`, `t with locals := t.locals |+ («s», ValWord 0w)`, `g`] mp_tac run_loop >>
  simp[FLOOKUP_UPDATE, stat_code_def] >> strip_tac >>
  simp (run_ss @ [size_of_shape_def, seq_annot]) >> qexistsl_tac [`ck`, `M'`] >> simp[panSemTheory.state_component_equality]
QED

(* ---- Several instances, each with its GPU ---- *)

(* As sys_rep, with instance i's GPU capability and GPU block named by word i of their arrays, and its GPU in that block. *)
Definition gsys_rep_def:
  gsys_rep ks gcs gks (n:num) kf rf mf cf hf gc gr gbf lyf (M : word64 -> 64 word_lab) dm be progs ss gs <=>
    sys_rep ks n kf rf mf cf hf M dm be progs ss /\
    !i. i < n ==> M (gcs + (n2w i << 3)) = Word (n2w (gc i)) /\ M (gks + (n2w i << 3)) = Word (gbf i) /\
                  chan_rep (gr i) (gs i) M (gbf i) (lyf i)
End

(* The words some instance's step may write, its GPU's cells included. *)
Definition gsys_wr_def:
  gsys_wr (n:num) kf rf mf hf progs gr lyf gbf a <=>
    sys_wr n kf rf mf hf progs a \/ ?i:num. i < n /\ in_gpu (gr i) (lyf i) (gbf i) a
End

(* As sys_layout, each instance laid out with its GPU; no GPU has a cell another instance reads or another GPU has; and the arrays are
   addressable and written by none. *)
Definition gsys_layout_def:
  gsys_layout ks gcs gks (n:num) kf rf mf cf hf gc gr gbf lyf dm progs sp (len:num) <=>
    sys_layout ks n kf rf mf cf hf dm progs sp len /\
    (!i. i < n ==> (gc i : num) < 2 ** 64 /\ gpu_layout (gr i) (lyf i) (gbf i) dm (kf i) (rf i) (mf i) (cf i) (hf i) (progs i)) /\
    (!i j a. i < n /\ j < n /\ i <> j /\ in_gpu (gr i) (lyf i) (gbf i) a ==>
             ~rd (kf j) (rf j) (mf j) (cf j) (hf j) (progs j) a /\ ~in_gpu (gr j) (lyf j) (gbf j) a) /\
    (!i. i < n ==> gcs + (n2w i << 3) IN dm /\ gks + (n2w i << 3) IN dm /\
                   ~gsys_wr n kf rf mf hf progs gr lyf gbf (ks + (n2w i << 3)) /\
                   ~gsys_wr n kf rf mf hf progs gr lyf gbf (gcs + (n2w i << 3)) /\
                   ~gsys_wr n kf rf mf hf progs gr lyf gbf (gks + (n2w i << 3))) /\
    (!j. j < len ==> ~gsys_wr n kf rf mf hf progs gr lyf gbf (sp + (n2w j << 3)))
End

(* The clock a schedule takes, each entry's from the state the entries before it leave. *)
Definition gsys_clk_def:
  gsys_clk hf progs gc gr [] ss gs w = 0 /\
  gsys_clk hf progs gc gr (i :: rest) ss gs (w : 'ffi ffi_state) =
    let (ss', gs', w') = gsys_step ieee_ops ffi_hosts progs gc gr ss gs w i in
    gstep_clk (hf i) (gc i) (gr i) (progs i) (ss i) (gs i) + 3 + gsys_clk hf progs gc gr rest ss' gs' w'
End

val SW = find_term (is_con "While") (rhs (concl vm_gpu_sys_run_body_def));

(* One entry leaves every other instance and its GPU where they were. *)
Theorem gsys_rep_step[local]:
  gsys_rep ks gcs gks n kf rf mf cf hf gc gr gbf lyf M dm be progs ss gs /\
  gsys_layout ks gcs gks n kf rf mf cf hf gc gr gbf lyf dm progs sp len /\ e < n /\
  (!a. ~wr (kf e) (rf e) (mf e) (hf e) (progs e) a /\ ~in_gpu (gr e) (lyf e) (gbf e) a ==> M' a = M a) /\
  rep (kf e) (rf e) (mf e) (cf e) (hf e) M' dm be (progs e) s1 /\ chan_rep (gr e) g1 M' (gbf e) (lyf e) ==>
  gsys_rep ks gcs gks n kf rf mf cf hf gc gr gbf lyf M' dm be progs ((e =+ s1) ss) ((e =+ g1) gs)
Proof
  strip_tac >>
  `!a. ~gsys_wr n kf rf mf hf progs gr lyf gbf a ==> M' a = M a` by (rw[gsys_wr_def, sys_wr_def] >> metis_tac[]) >>
  `!j. j < n /\ j <> e ==> (!a. rd (kf j) (rf j) (mf j) (cf j) (hf j) (progs j) a ==> M' a = M a) /\
                           !a. in_gpu (gr j) (lyf j) (gbf j) a ==> M' a = M a` by
    (rpt strip_tac >> qpat_assum `!a. ~wr _ _ _ _ _ a /\ _ ==> _` irule >>
     qpat_x_assum `gsys_layout _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >> rewrite_tac [gsys_layout_def, sys_layout_def] >>
     strip_tac >> metis_tac[wr_rd]) >>
  fs[gsys_rep_def, sys_rep_def] >> rpt strip_tac >>
  `~gsys_wr n kf rf mf hf progs gr lyf gbf (ks + (n2w i << 3)) /\ ~gsys_wr n kf rf mf hf progs gr lyf gbf (gcs + (n2w i << 3)) /\
   ~gsys_wr n kf rf mf hf progs gr lyf gbf (gks + (n2w i << 3))` by fs[gsys_layout_def] >>
  TRY (metis_tac[]) >> rw[combinTheory.APPLY_UPDATE_THM] >> Cases_on `e = i` >> fs[]
  >- (irule rep_frame >> qexists_tac `M` >> metis_tac[]) >>
  irule chan_rep_frame >> `gpu_geom (gr i) (lyf i) (gbf i) dm` by fs[gsys_layout_def, gpu_layout_def] >> metis_tac[]
QED

Theorem gsys_loop[local]:
  !d j ss gs (t : (64, 'ffi) panSem$state). j + d = LENGTH sched /\
    gsys_rep ks gcs gks n kf rf mf cf hf gc gr gbf lyf t.memory t.memaddrs t.be progs ss gs /\
    gsys_layout ks gcs gks n kf rf mf cf hf gc gr gbf lyf t.memaddrs progs sp (LENGTH sched) /\
    sched_at t.memory sp sched /\ EVERY (\i. i < n) sched /\
    core_in t.code /\ float_in t.code /\ gpu_code_in t.code /\ gpu_run_in t.code /\ host_ok t.ffi.oracle /\
    FLOOKUP t.locals «j» = SOME (ValWord (n2w j)) /\ FLOOKUP t.locals «len» = SOME (ValWord (n2w (LENGTH sched))) /\
    FLOOKUP t.locals «sp» = SOME (ValWord sp) /\ FLOOKUP t.locals «ks» = SOME (ValWord ks) /\
    FLOOKUP t.locals «gcs» = SOME (ValWord gcs) /\ FLOOKUP t.locals «gs» = SOME (ValWord gks) /\
    FLOOKUP t.locals «n» = SOME (ValWord (n2w n)) /\ gsys_clk hf progs gc gr (DROP j sched) ss gs t.ffi <= t.clock ==>
    ?ck M' lcs. evaluate (^SW, t) =
        (NONE, t with <|locals := lcs; clock := ck; memory := M';
                        ffi := SND (SND (gsys_run ieee_ops ffi_hosts progs gc gr (DROP j sched) ss gs t.ffi))|>) /\
      (!a. ~gsys_wr n kf rf mf hf progs gr lyf gbf a ==> M' a = t.memory a) /\
      gsys_rep ks gcs gks n kf rf mf cf hf gc gr gbf lyf M' t.memaddrs t.be progs
        (FST (gsys_run ieee_ops ffi_hosts progs gc gr (DROP j sched) ss gs t.ffi))
        (FST (SND (gsys_run ieee_ops ffi_hosts progs gc gr (DROP j sched) ss gs t.ffi)))
Proof
  Induct >> rpt strip_tac
  >- (ONCE_REWRITE_TAC [evaluate_def] >> fs[eval_def, asmTheory.word_cmp_def] >> rpt BasicProvers.VAR_EQ_TAC >> simp[] >>
      qexistsl_tac [`t.clock`, `t.memory`, `t.locals`] >>
      simp[panSemTheory.state_component_equality, gsys_run_def, rich_listTheory.DROP_LENGTH_NIL]) >>
  `j < LENGTH sched /\ LENGTH sched < 2 ** 64 /\ n < 2 ** 64` by fs[gsys_layout_def, sys_layout_def] >>
  `DROP j sched = EL j sched :: DROP (SUC j) sched` by simp[rich_listTheory.DROP_EL_CONS, arithmeticTheory.ADD1] >>
  `EL j sched < n` by fs[listTheory.EVERY_EL] >>
  qabbrev_tac `e = EL j sched` >> fs[] >>
  `sp + (n2w j << 3) IN t.memaddrs /\ ks + (n2w e << 3) IN t.memaddrs /\ gcs + (n2w e << 3) IN t.memaddrs /\
   gks + (n2w e << 3) IN t.memaddrs` by fs[gsys_layout_def, sys_layout_def] >>
  `t.memory (sp + (n2w j << 3)) = Word (n2w e) /\ t.memory (ks + (n2w e << 3)) = Word (kf e) /\
   t.memory (gcs + (n2w e << 3)) = Word (n2w (gc e)) /\ t.memory (gks + (n2w e << 3)) = Word (gbf e)`
     by fs[sched_at_def, gsys_rep_def, sys_rep_def, Abbr `e`] >>
  qpat_x_assum `gsys_clk _ _ _ _ _ _ _ _ <= _` mp_tac >> simp[gsys_clk_def] >> pairarg_tac >> simp[] >> strip_tac >>
  ONCE_REWRITE_TAC [evaluate_def] >> simp[eval_def, asmTheory.word_cmp_def, wordsTheory.word_lo_n2w] >>
  simp (mem_ss1 @ run_ss @ [wordsTheory.word_lo_n2w, dec_clock_def]) >>
  simp[seq_annot] >> qmatch_goalsub_abbrev_tac `evaluate (DecCall _ _ _ _ _, T1)` >>
  use_tac (with_cont SW) [("t", `T1`), ("k", `kf e`), ("r", `rf e`), ("m", `mf e`), ("c", `cf e`), ("h", `hf e`), ("p", `progs e`),
    ("s", `ss e`), ("gc", `gc e`), ("gr", `gr e`), ("g", `gs e`), ("gb", `gbf e`), ("ly", `lyf e`)] >>
  (impl_tac >- (simp[Abbr `T1`, FLOOKUP_UPDATE] >> fs[gsys_rep_def, sys_rep_def, gsys_layout_def, sys_layout_def])) >>
  qpat_x_assum `gsys_step _ _ _ _ _ _ _ _ _ = _` mp_tac >> simp[gsys_step_def] >> pairarg_tac >> simp[] >> strip_tac >>
  rpt BasicProvers.VAR_EQ_TAC >>
  qunabbrev_tac `T1` >> asm_simp_tac (srw_ss()) [] >> strip_tac >> asm_simp_tac (srw_ss()) [] >>
  simp (run_ss @ mem_ss1 @ [seq_annot]) >> simp[gsys_run_def, gsys_step_def] >>
  qmatch_goalsub_abbrev_tac `evaluate (_, st2)` >>
  `w'.oracle = t.ffi.oracle` by metis_tac[gstep_oracle, pairTheory.FST, pairTheory.SND] >>
  `!a. ~gsys_wr n kf rf mf hf progs gr lyf gbf a ==> M' a = t.memory a` by (rw[gsys_wr_def, sys_wr_def] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`SUC j`, `(e =+ s') ss`, `(e =+ g') gs`, `st2`] mp_tac) >>
  impl_tac
  >- (simp[Abbr `st2`, res_var_other, FLOOKUP_UPDATE, arithmeticTheory.ADD1, wordsTheory.word_add_n2w] >> rpt conj_tac
      >- (irule gsys_rep_step >> metis_tac[])
      >- (rw[sched_at_def] >> `~gsys_wr n kf rf mf hf progs gr lyf gbf (sp + (n2w j' << 3))` by fs[gsys_layout_def] >> fs[sched_at_def])
      >> fs[arithmeticTheory.ADD1]) >>
  strip_tac >> qexistsl_tac [`ck'`, `M''`, `lcs`] >> fs[Abbr `st2`, panSemTheory.state_component_equality]
QED

(* vm_gpu_sys_run against gsys_run: from instances and GPUs the memory represents, laid out apart, with a schedule naming only
   instances and the clock its entries take, it returns 0 with memory representing the instances and GPUs gsys_run gives, the FFI state
   the rest of the world, and every word no instance nor GPU may write unchanged. *)
Theorem vm_gpu_sys_run_correct:
  gsys_rep ks gcs gks n kf rf mf cf hf gc gr gbf lyf (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be progs ss gs /\
  gsys_layout ks gcs gks n kf rf mf cf hf gc gr gbf lyf t.memaddrs progs sp (LENGTH sched) /\
  sched_at t.memory sp sched /\ EVERY (\i. i < n) sched /\
  core_in t.code /\ float_in t.code /\ gpu_code_in t.code /\ gpu_run_in t.code /\ host_ok t.ffi.oracle /\
  t.locals = FEMPTY |+ («ks», ValWord ks) |+ («gcs», ValWord gcs) |+ («gs», ValWord gks) |+ («n», ValWord (n2w n)) |+
             («sp», ValWord sp) |+ («len», ValWord (n2w (LENGTH sched))) /\
  gsys_clk hf progs gc gr sched ss gs t.ffi <= t.clock /\
  gsys_run ieee_ops ffi_hosts progs gc gr sched ss gs t.ffi = (ss', gs', w') ==>
  ?ck M'. evaluate (vm_gpu_sys_run_body, t) =
      (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; clock := ck; memory := M'; ffi := w'|>) /\
    (!a. ~gsys_wr n kf rf mf hf progs gr lyf gbf a ==> M' a = t.memory a) /\
    gsys_rep ks gcs gks n kf rf mf cf hf gc gr gbf lyf M' t.memaddrs t.be progs ss' gs'
Proof
  rpt strip_tac >> simp (vm_gpu_sys_run_body_def :: seq_annot :: run_ss) >>
  qspecl_then [`LENGTH sched`, `0`, `ss`, `gs`, `t with locals := t.locals |+ («j», ValWord 0w)`] mp_tac
    (Q.GENL [`d`, `j`, `ss`, `gs`, `t`] (SPEC_ALL gsys_loop)) >>
  simp[FLOOKUP_UPDATE] >> strip_tac >>
  simp (run_ss @ [size_of_shape_def, seq_annot]) >> qexistsl_tac [`ck`, `M'`] >> simp[panSemTheory.state_component_equality]
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "gpuRun");
