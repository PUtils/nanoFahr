(* Backend W, NTL to WebAssembly (docs/design/translator-wasm.md): the code of one instruction, and one lemma for all of them.

   The function's locals past wasmLower's: 20 is the pc, as the dispatch reads it and the hand-over writes it; 21 the instance's
   memory's base address; 22 to 25 the bounds limits for 1, 2, 4 and 8 bytes; 26 the register block's address (i32).

   ins_code is the code of an instruction the backend translates, less its fuel charge and its exit. Its zero test and bounds
   check each end in an `if` whose arm is the hand-over of the instruction: the pc into local 20, the fuel of the instructions
   not yet run given back, and a br to the label after which the hand-over's code starts, dh labels out. ins_correct: the code
   ends at the code after it with the state the operations leave, or at the hand-over with the state it started from. *)
Theory wasmIns
Ancestors
  machine ntl theorems wasmCore wasmStep wasmLower wasmCtx list rich_list arithmetic words integer_word
Libs
  wordsLib

(* ---- Locals ---- *)

Definition l_pc_def:
  l_pc = 20n
End

Definition l_base_def:
  l_base = 21n
End

Definition l_lim_def:
  l_lim W8 = 22n /\ l_lim W16 = 23n /\ l_lim W32 = 24n /\ l_lim W64 = 25n
End

Definition l_rb_def:
  l_rb = 26n
End

(* Where the control block, the register block and the instance's memory are in the linear memory. *)
Datatype: wlay = <| wk : num ; wr : num ; wm : num |>
End

(* The limit for an access of d + 1 bytes: an address below it is in bounds. *)
Definition lim_val_def:
  lim_val (sz : num) (d : num) = if d <= sz then sz - d else 0
End

Definition wd_d_def:
  wd_d W8 = 0n /\ wd_d W16 = 1 /\ wd_d W32 = 3 /\ wd_d W64 = 7
End

(* The locals and the memory hold the machine state s, but for its pc. *)
Definition wrel_def:
  wrel cx (p : prog) (s : state) (c : 'h cfg) <=>
    regs_rel s c.locals /\ LENGTH c.locals = 27 /\
    EL 0 c.locals = I32 (n2w cx.wk) /\ EL l_fuel c.locals = I64 (n2w s.fuel) /\ s.fuel < 2 ** 64 /\
    EL l_base c.locals = I64 (n2w cx.wm) /\
    EL 22 c.locals = I64 (n2w (lim_val p.mem_size 0)) /\ EL 23 c.locals = I64 (n2w (lim_val p.mem_size 1)) /\
    EL 24 c.locals = I64 (n2w (lim_val p.mem_size 3)) /\ EL 25 c.locals = I64 (n2w (lim_val p.mem_size 7)) /\
    EL l_rb c.locals = I32 (n2w cx.wr) /\
    cx.wm + p.mem_size <= LENGTH c.mem /\ LENGTH c.mem <= 2 ** 32 /\
    !j. j < p.mem_size ==> EL (cx.wm + j) c.mem = s.mem j
End

(* What the code may change: the instance's memory. The host's state is kept. *)
Definition out_def:
  out cx (p : prog) (c : 'h cfg) (c' : 'h cfg) <=>
    LENGTH c'.mem = LENGTH c.mem /\ c'.host = c.host /\
    !x. x < LENGTH c.mem /\ ~in_rng cx.wm p.mem_size x ==> EL x c'.mem = EL x c.mem
End

Theorem out_refl:
  out cx p c c
Proof
  rw [out_def]
QED

Theorem out_trans:
  out cx p c c1 /\ out cx p c1 c2 ==> out cx p c c2
Proof
  rw [out_def]
QED

Theorem out_mem:
  c'.mem = c.mem /\ c'.host = c.host ==> out cx p c c'
Proof
  rw [out_def]
QED

(* ---- The code ---- *)

(* The hand-over of the instruction at pc i, with r units of fuel to give back, from inside d labels of the hand-over's. *)
Definition stub_def:
  stub (i : num) (r : num) d =
    [Const (I64 (n2w i)); LocalSet l_pc; LocalGet l_fuel; Const (I64 (n2w r)); Binop T_i64 Add; LocalSet l_fuel; Br d]
End

Definition zero_code_def:
  zero_code d i r dh = [LocalGet (lreg d); Eqz T_i64; If BNone (stub i r (dh + 1)) []]
End

(* The address rb + imm into scratch local 18, then out unless it is below the limit for the width. *)
Definition check_code_def:
  check_code wd b (imm : word32) i r dh =
    [LocalGet (lreg b); Const (I64 (sw2sw imm)); Binop T_i64 Add; LocalTee l_t0; LocalGet (l_lim wd); Relop T_i64 GeU;
     If BNone (stub i r (dh + 1)) []]
End

Definition mem_ins_def:
  mem_ins ld wd =
    case wd of
    | W64 => if ld then Load T_i64 0 else Store T_i64 0
    | _ => if ld then LoadN T_i64 (8 * width_bytes wd) U 0 else StoreN T_i64 (8 * width_bytes wd) 0
End

Definition load_code_def:
  load_code wd a = [LocalGet l_t0; LocalGet l_base; Binop T_i64 Add; Cvt WrapI64; mem_ins T wd; LocalSet (lreg a)]
End

Definition store_code_def:
  store_code wd a = [LocalGet l_t0; LocalGet l_base; Binop T_i64 Add; Cvt WrapI64; LocalGet (lreg a); mem_ins F wd]
End

(* n is the code's length, i the pc. The last instruction, when it would fall off the end, and a jump to outside the code are handed
   over, and so is everything that stops, calls the host or uses floats, and the checked cadd, csub and cmul. *)
Definition ok_ins_def:
  ok_ins n i ins <=>
    case ins of
    | Li a imm => a < 16 /\ i + 1 < n
    | Mov a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Ext f a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Alu f a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n /\ f <> Cadd /\ f <> Csub /\ f <> Cmul
    | Sel a b c d => a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ i + 1 < n
    | Divu a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Remu a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Divs a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Rems a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Load wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Store wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Jmp t => t < n
    | Bnz a t => a < 16 /\ t < n /\ i + 1 < n
    | Jal a t => a < 16 /\ t < n
    | Jr a => a < 16
    | _ => F
End

Definition ins_code_def:
  ins_code (i : num) (r : num) (dh : num) ins =
    case ins of
    | Li a imm => op_code (NLi a imm)
    | Mov a b => op_code (NMov a b)
    | Ext f a b => op_code (NExt f a b)
    | Alu f a b d => op_code (NAlu f a b d)
    | Sel a b c d => op_code (NSel a b c d)
    | Divu a b d => zero_code d i r dh ++ op_code (NDivu a b d)
    | Remu a b d => zero_code d i r dh ++ op_code (NRemu a b d)
    | Divs a b d => zero_code d i r dh ++ op_code (NDivs a b d)
    | Rems a b d => zero_code d i r dh ++ op_code (NRems a b d)
    | Load wd a b imm => check_code wd b imm i r dh ++ load_code wd a
    | Store wd a b imm => check_code wd b imm i r dh ++ store_code wd a
    | Jal a t => op_code (NSetReg a (n2w (i + 1)))
    | _ => []
End

(* ---- Runs of the pieces ---- *)

Theorem rrun_seq:
  rrun imports hf m x = SOME y /\ rrun imports hf n y = SOME z ==> rrun imports hf (m + n) x = SOME z
Proof
  metis_tac [rrun_add]
QED

Theorem wrel_len:
  wrel cx p s c ==> l_t0 < LENGTH c.locals /\ l_t1 < LENGTH c.locals /\ l_pc < LENGTH c.locals /\ l_fuel < LENGTH c.locals /\
                    l_base < LENGTH c.locals /\ l_rb < LENGTH c.locals /\ 0 < LENGTH c.locals /\
                    !wd. l_lim wd < LENGTH c.locals
Proof
  rw [wrel_def, l_t0_def, l_t1_def, l_pc_def, l_fuel_def, l_base_def, l_rb_def] >> Cases_on `wd` >> simp [l_lim_def]
QED

Theorem wrel_regs:
  wrel cx p s c /\ j < 16 ==> EL (lreg j) c.locals = I64 (s.regs j) /\ lreg j < LENGTH c.locals
Proof
  rw [wrel_def, regs_rel_def, lreg_def]
QED

val run_ss = [rrun_bind, rstep_def, red_def, step_instr_def, binop_def, ibinop_def, relop_def, cvt_def, extend_def, eqz_def,
              bt_arity_def, is_val_def, EVERY_DEF, irelop_def, EL_LUPDATE, b32_def, stub_def];

(* The If around a hand-over: through, when its condition is 0; else to the br, with the pc and fuel set. *)
Theorem guard_skip:
  rrun imports hf 3 (c, Const (I32 0w) :: If BNone st [] :: rest) = SOME (c, rest)
Proof
  simp run_ss
QED

Theorem guard_take:
  x <> 0w /\ l_pc < LENGTH c.locals /\ l_fuel < LENGTH c.locals /\ EL l_fuel c.locals = I64 f ==>
  rrun imports hf 6 (c, Const (I32 x) :: If BNone (stub i r d) [] :: rest) =
  SOME (c with locals := LUPDATE (I64 (f + n2w r)) l_fuel (LUPDATE (I64 (n2w i)) l_pc c.locals), Label 0 [] [Br d] :: rest)
Proof
  simp (l_pc_def :: l_fuel_def :: run_ss) >> rw [] >> gvs [l_pc_def, l_fuel_def, EL_LUPDATE]
QED

Theorem red_out:
  red imports hf c [] (Label 0 [] [Br (SUC d)] :: rest) = RBreak d []
Proof
  simp [red_def, step_instr_def, is_val_def]
QED

(* The hand-over taken: from the If's label to the label dh out, with the state given back its fuel. *)
Theorem take_post:
  RTC (rnext imports hf) (c, plug fs es) (c1, plug fs (Label 0 [] [Br (dh + 1)] :: rest)) /\
  zeros fs /\ dh < LENGTH fs /\ EL dh fs = (0, [], hc) ==>
  RTC (rnext imports hf) (c, plug fs es) (c1, plug (DROP (SUC dh) fs) hc)
Proof
  rw [] >> irule rtc_rnext_snoc >> goal_assum (first_assum o mp_then Any mp_tac) >>
  `hc = [] ++ hc` by simp [] >> pop_assum SUBST1_TAC >> irule rnext_break >> simp [GSYM ADD1, red_out]
QED

(* The state given back r units of fuel, with the pc in local 20, is the state the hand-over needs. *)
Theorem wrel_give:
  wrel cx p s c /\ s.fuel + r < 2 ** 64 ==>
  wrel cx p (s with fuel := s.fuel + r)
       (c with locals := LUPDATE (I64 (n2w s.fuel + n2w r)) l_fuel (LUPDATE (I64 (n2w i)) l_pc c.locals))
Proof
  simp [wrel_def, regs_rel_def, EL_LUPDATE, word_add_n2w, l_fuel_def, l_pc_def, l_base_def, l_rb_def, lreg_def, n_locals_def]
QED

(* ---- One lemma for all ---- *)

Definition ins_post_def:
  ins_post fo host imports (hf : 'w hostfn) cx p s (w : 'w) ops i r fs es rest dh hc (c : 'w cfg) <=>
    ?c'. out cx p c c' /\
         ((?s1. nops_eval fo host p ops s w = (INL s1, w) /\ wrel cx p s1 c' /\
                RTC (rnext imports hf) (c, plug fs es) (c', plug fs rest)) \/
          (wrel cx p (s with fuel := s.fuel + r) c' /\ EL l_pc c'.locals = I64 (n2w i) /\
           RTC (rnext imports hf) (c, plug fs es) (c', plug (DROP (SUC dh) fs) hc)))
End

Theorem wrel_keeps[local]:
  wrel cx p s c /\ keeps c c' /\ regs_rel s' c'.locals /\ s'.fuel = s.fuel /\ s'.mem = s.mem ==> wrel cx p s' c'
Proof
  rw [wrel_def, keeps_def] >>
  first_x_assum (fn th => map_every (fn i => qspec_then [QUOTE (Int.toString i)] mp_tac th) [0, 17, 21, 22, 23, 24, 25, 26]) >>
  gvs [l_fuel_def, n_locals_def, l_base_def, l_rb_def]
QED

(* The integer operations, through int_op_correct. *)
Theorem op_post[local]:
  int_op op /\ op_pre op s /\ wrel cx p s c /\ nop_eval fo host p op s w = (INL s', w') /\ s'.fuel = s.fuel /\ s'.mem = s.mem ==>
  ?c'. out cx p c c' /\ wrel cx p s' c' /\ w' = w /\ RTC (rnext imports hf) (c, plug fs (op_code op ++ rest)) (c', plug fs rest)
Proof
  strip_tac >> `regs_rel s c.locals` by fs [wrel_def] >>
  drule_all int_op_correct >> disch_then (qspecl_then [`rest`, `imports`, `hf`] strip_assume_tac) >>
  qexists_tac `c'` >> rpt conj_tac
  >- (irule out_mem >> fs [keeps_def])
  >- (irule wrel_keeps >> metis_tac [])
  >- simp []
  >> irule rtc_plug_pair >> simp []
QED

Theorem nops1[local]:
  nops_eval fo host p [op] s w = nop_eval fo host p op s w
Proof
  simp [nops_eval_def] >> Cases_on `nop_eval fo host p op s w` >> Cases_on `q` >> simp []
QED

Theorem single_post[local]:
  int_op op /\ wrel cx p s c /\ nop_eval fo host p op s w = (INL s', w) /\ s'.fuel = s.fuel /\ s'.mem = s.mem /\
  (!v. op_pre op v) ==>
  ins_post fo host imports hf cx p s w [op] i r fs (op_code op ++ rest) rest dh hc c
Proof
  strip_tac >> `op_pre op s` by simp [] >> drule_all op_post >> strip_tac >>
  first_x_assum (qspecl_then [`rest`, `imports`, `hf`, `fs`] strip_assume_tac) >>
  rw [ins_post_def] >> qexists_tac `c'` >> simp [nops1]
QED

(* The guard taken: the stub's hand-over, whatever came before it. *)
Theorem hand_post[local]:
  wrel cx p s c1 /\ out cx p c c1 /\ s.fuel + r < 2 ** 64 /\ zeros fs /\ dh < LENGTH fs /\ EL dh fs = (0, [], hc) /\
  rrun imports hf n (c, es) = SOME (c1, Const (I32 x) :: If BNone (stub i r (dh + 1)) [] :: rest0) /\ x <> 0w ==>
  ins_post fo host imports hf cx p s w ops i r fs es rest dh hc c
Proof
  strip_tac >> imp_res_tac wrel_len >> `EL l_fuel c1.locals = I64 (n2w s.fuel)` by fs [wrel_def] >>
  mp_tac (Q.INST [`c` |-> `c1`, `f` |-> `n2w s.fuel`, `d` |-> `dh + 1`, `rest` |-> `rest0`] guard_take) >>
  impl_tac >- simp [] >> strip_tac >>
  drule_all rrun_seq >> strip_tac >> rw [ins_post_def] >>
  qexists_tac `c1 with locals := LUPDATE (I64 (n2w s.fuel + n2w r)) l_fuel (LUPDATE (I64 (n2w i)) l_pc c1.locals)` >>
  conj_tac >- (irule out_trans >> qexists_tac `c1` >> simp [] >> irule out_mem >> simp []) >> disj2_tac >> rpt conj_tac
  >- (`r + s.fuel = s.fuel + r` by simp [] >> pop_assum SUBST1_TAC >> mp_tac (Q.INST [`c` |-> `c1`] wrel_give) >> simp [])
  >- simp [EL_LUPDATE, l_pc_def, l_fuel_def]
  >> irule take_post >> simp [] >> qexists_tac `rest0` >> irule rtc_plug_pair >> irule rrun_rtc >> qexists_tac `n + 6` >>
  `(n2w r + n2w s.fuel) : word64 = n2w s.fuel + n2w r` by simp [WORD_ADD_COMM] >> asm_rewrite_tac [] >> first_assum ACCEPT_TAC
QED

(* The zero test before a division. *)
Theorem zero_post[local]:
  wrel cx p s c /\ d < 16 /\ s.fuel + r < 2 ** 64 /\ zeros fs /\ dh < LENGTH fs /\ EL dh fs = (0, [], hc) /\
  (s.regs d <> 0w ==> ?c'. out cx p c c' /\ (?s1. nops_eval fo host p ops s w = (INL s1, w) /\ wrel cx p s1 c' /\
                           RTC (rnext imports hf) (c, plug fs rest0) (c', plug fs rest))) ==>
  ins_post fo host imports hf cx p s w ops i r fs (zero_code d i r dh ++ rest0) rest dh hc c
Proof
  strip_tac >> imp_res_tac wrel_len >> drule_all wrel_regs >> strip_tac >>
  `rrun imports hf 2 (c, zero_code d i r dh ++ rest0) =
   SOME (c, Const (I32 (b32 (s.regs d = 0w))) :: If BNone (stub i r (dh + 1)) [] :: rest0)`
    by simp ([zero_code_def] @ run_ss) >>
  Cases_on `s.regs d = 0w` >> fs [b32_def]
  >- (mp_tac (Q.INST [`c1` |-> `c`, `n` |-> `2`, `x` |-> `1w`, `es` |-> `zero_code d i r dh ++ rest0`] hand_post) >>
      impl_tac >- simp [out_refl] >> simp []) >>
  assume_tac (Q.INST [`st` |-> `stub i r (dh + 1)`, `rest` |-> `rest0`] guard_skip) >>
  drule_all rrun_seq >> strip_tac >> rw [ins_post_def] >> qexists_tac `c'` >> simp [] >> disj1_tac >>
  irule rtc_rnext_trans >> qexists_tac `(c, plug fs rest0)` >> simp [] >>
  irule rtc_plug_pair >> irule rrun_rtc >> metis_tac []
QED

(* The bounds check: the limit for the width, against the address as a number. *)
Theorem width_d[local]:
  width_bytes wd = wd_d wd + 1
Proof
  Cases_on `wd` >> simp [width_bytes_def, wd_d_def]
QED

Theorem lim_lt[local]:
  sz <= 2 ** 32 ==> lim_val sz d < 2 ** 64
Proof
  rw [lim_val_def]
QED

Theorem lim_test[local]:
  sz <= 2 ** 32 ==>
  (w2n (e : word64) >= w2n (n2w (lim_val sz (wd_d wd)) : word64) <=> ~(w2n e + width_bytes wd <= sz))
Proof
  strip_tac >> `lim_val sz (wd_d wd) < 2 ** 64` by simp [lim_lt] >> simp [width_d, lim_val_def] >> rw [] >>
  `sz - wd_d wd < 18446744073709551616` by (fs [] >> decide_tac) >> simp [LESS_MOD] >> decide_tac
QED

Theorem lim_local[local]:
  wrel cx p s c ==> EL (l_lim wd) c.locals = I64 (n2w (lim_val p.mem_size (wd_d wd)))
Proof
  Cases_on `wd` >> rw [wrel_def, l_lim_def, wd_d_def]
QED

(* The address the engine sees: no wrap, since the instance ends inside the linear memory, below 2^32. *)
Theorem addr_eq[local]:
  w2n (e : word64) + k <= sz /\ 0 < k /\ wm + sz <= L /\ L <= 2 ** 32 ==>
  w2n (n2w (w2n (e + n2w wm) MOD 2 ** 32) : word32) = wm + w2n e
Proof
  strip_tac >> `wm + w2n e < 2 ** 32` by decide_tac >>
  `w2n (e + n2w wm) = wm + w2n e` by (Cases_on `e` >> fs [word_add_n2w] >> simp [dimword_def]) >>
  asm_rewrite_tac [] >> `(wm + w2n e) MOD 2 ** 32 = wm + w2n e` by simp [LESS_MOD] >>
  asm_rewrite_tac [] >> fs [w2n_n2w, dimword_def]
QED

Theorem wrel_scratch[local]:
  wrel cx p s c ==> wrel cx p s (c with locals := LUPDATE v l_t0 c.locals)
Proof
  simp [wrel_def, EL_LUPDATE, l_t0_def, l_fuel_def, l_base_def, l_rb_def] >> rpt strip_tac >>
  `regs_rel s (LUPDATE v l_t0 c.locals)` by (irule regs_rel_scratch >> simp []) >> fs [l_t0_def]
QED

Theorem check_run[local]:
  wrel cx p s c /\ b < 16 ==>
  rrun imports hf 6 (c, check_code wd b imm i r dh ++ rest) =
  SOME (c with locals := LUPDATE (I64 (s.regs b + sw2sw imm)) l_t0 c.locals,
        Const (I32 (b32 (~(w2n (s.regs b + sw2sw imm) + width_bytes wd <= p.mem_size)))) ::
        If BNone (stub i r (dh + 1)) [] :: rest)
Proof
  strip_tac >> imp_res_tac wrel_len >> drule_all wrel_regs >> strip_tac >> drule lim_local >> strip_tac >>
  `p.mem_size <= 2 ** 32` by fs [wrel_def] >>
  `l_lim wd <> l_t0` by (Cases_on `wd` >> simp [l_lim_def, l_t0_def]) >>
  simp ([check_code_def, EL_LUPDATE] @ run_ss) >>
  mp_tac (Q.INST [`sz` |-> `p.mem_size`, `e` |-> `sw2sw (imm:word32) + s.regs b`] (SPEC_ALL lim_test)) >> simp []
QED

(* Loads: the bytes at the address, as machine$load_le reads them. *)
Theorem load_bytes[local]:
  wrel cx p s c /\ w2n e + width_bytes wd <= p.mem_size ==>
  load_le s.mem (w2n e) (width_bytes wd) = n2w (le_num (TAKE (width_bytes wd) (DROP (cx.wm + w2n e) c.mem)))
Proof
  rw [wrel_def] >> irule le_num_take >> rw [] >> first_x_assum (qspec_then `w2n e + j` mp_tac) >> simp []
QED

(* The facts about the address that the load and store runs use. *)
Theorem addr_facts[local]:
  wrel cx p s c /\ w2n (e : word64) + width_bytes wd <= p.mem_size ==>
  w2n (e + n2w cx.wm) MOD 4294967296 = cx.wm + w2n e /\ (cx.wm + w2n e) MOD 4294967296 = cx.wm + w2n e /\
  cx.wm + w2n e + width_bytes wd <= LENGTH c.mem /\ EL l_base c.locals = I64 (n2w cx.wm)
Proof
  strip_tac >> `0 < width_bytes wd` by (Cases_on `wd` >> simp [width_bytes_def]) >>
  `w2n (n2w (w2n (e + n2w cx.wm) MOD 2 ** 32) : word32) = cx.wm + w2n e`
    by (irule addr_eq >> qexistsl_tac [`LENGTH c.mem`, `width_bytes wd`, `p.mem_size`] >> fs [wrel_def]) >>
  fs [w2n_n2w, wrel_def] >> irule LESS_MOD >> decide_tac
QED

Theorem load_run[local]:
  wrel cx p s c /\ a < 16 /\ w2n e + width_bytes wd <= p.mem_size /\ EL l_t0 c.locals = I64 e ==>
  rrun imports hf 6 (c, load_code wd a ++ rest) =
  SOME (c with locals := LUPDATE (I64 (load_le s.mem (w2n e) (width_bytes wd))) (lreg a) c.locals, rest)
Proof
  strip_tac >> imp_res_tac wrel_len >> drule_all wrel_regs >> strip_tac >>
  drule_all load_bytes >> drule_all addr_facts >> rpt strip_tac >>
  Cases_on `wd` >> fs [width_bytes_def] >>
  simp ([load_code_def, mem_ins_def, width_bytes_def, load_ext_def, load_val_def, tbytes_def] @ run_ss)
QED

Theorem wrel_set[local]:
  wrel cx p s c /\ a < 16 ==> wrel cx p (set_r s a v) (c with locals := LUPDATE (I64 v) (lreg a) c.locals)
Proof
  strip_tac >> `regs_rel (set_r s a v) (LUPDATE (I64 v) (lreg a) c.locals)` by (irule regs_rel_set >> fs [wrel_def]) >>
  fs [wrel_def, EL_LUPDATE, lreg_def, l_fuel_def, l_base_def, l_rb_def] >> fs [set_r_def]
QED

Theorem load_post[local]:
  wrel cx p s c /\ a < 16 /\ b < 16 /\ s.fuel + r < 2 ** 64 /\ zeros fs /\ dh < LENGTH fs /\ EL dh fs = (0, [], hc) ==>
  ins_post fo host imports hf cx p s w [NCheck b imm (width_bytes wd) i; NLoad wd a b imm] i r fs
           (check_code wd b imm i r dh ++ load_code wd a ++ rest) rest dh hc c
Proof
  strip_tac >> mp_tac (Q.INST [`rest` |-> `load_code wd a ++ rest`] check_run) >> impl_tac >- fs [] >> strip_tac >>
  qabbrev_tac `e = s.regs b + sw2sw imm` >>
  qabbrev_tac `c1 = c with locals := LUPDATE (I64 e) l_t0 c.locals` >>
  `wrel cx p s c1` by (qunabbrev_tac `c1` >> irule wrel_scratch >> simp []) >>
  `out cx p c c1` by (irule out_mem >> simp [Abbr `c1`]) >>
  imp_res_tac wrel_len >>
  Cases_on `w2n e + width_bytes wd <= p.mem_size` >> fs [b32_def]
  >- (assume_tac (Q.INST [`c` |-> `c1`, `st` |-> `stub i r (dh + 1)`, `rest` |-> `load_code wd a ++ rest`] guard_skip) >>
      `EL l_t0 c1.locals = I64 e` by simp [Abbr `c1`, EL_LUPDATE] >>
      mp_tac (Q.INST [`c` |-> `c1`] load_run) >> impl_tac >- fs [] >> strip_tac >>
      `rrun imports hf (6 + 3 + 6) (c, check_code wd b imm i r dh ++ load_code wd a ++ rest) =
       SOME (c1 with locals := LUPDATE (I64 (load_le s.mem (w2n e) (width_bytes wd))) (lreg a) c1.locals, rest)`
        by (irule rrun_seq >> goal_assum (first_assum o mp_then Any mp_tac) >> irule rrun_seq >> metis_tac []) >>
      rw [ins_post_def] >> qexists_tac `c1 with locals := LUPDATE (I64 (load_le s.mem (w2n e) (width_bytes wd))) (lreg a) c1.locals` >>
      conj_tac >- (irule out_trans >> qexists_tac `c1` >> simp [] >> irule out_mem >> simp []) >> disj1_tac >>
      simp [nops_eval_def, nop_eval_def, in_bounds_def] >>
      `ea s b imm = w2n e` by simp [ea_def, Abbr `e`] >> simp [] >> conj_tac >- (irule wrel_set >> simp []) >>
      irule rtc_plug_pair >> irule rrun_rtc >> metis_tac []) >>
  mp_tac (Q.INST [`n` |-> `6`, `x` |-> `1w`, `rest0` |-> `load_code wd a ++ rest`, `ops` |-> `[NCheck b imm (width_bytes wd) i; NLoad wd a b imm]`,
                 `es` |-> `check_code wd b imm i r dh ++ load_code wd a ++ rest`] hand_post) >>
  impl_tac >- simp [] >> simp []
QED

(* Stores: the bytes the machine's mem_write writes, at the same place. *)
Theorem store_mem[local]:
  (!j. j < sz ==> EL (wm + j) M = f j) /\ wm + sz <= LENGTH M /\ ofs + k <= sz /\ k <= 8 ==>
  !j. j < sz ==> EL (wm + j) (write_mem (wm + ofs) (le_bytes k (w2n (v : word64) MOD 2 ** (8 * k))) M) = mem_write f ofs k v j
Proof
  rw [] >> `wm + ofs + LENGTH (le_bytes k (w2n v MOD 2 ** (8 * k))) <= LENGTH M` by simp [le_bytes_len] >>
  drule el_write >> disch_then (qspec_then `wm + j` mp_tac) >> simp [le_bytes_len, mem_write_def] >>
  rw [] >> fs [] >> irule bytes_byte_of >> simp []
QED

Theorem store_out[local]:
  wm + ofs + k <= wm + sz /\ wm + sz <= LENGTH M /\ x < LENGTH M /\ ~in_rng wm sz x ==>
  EL x (write_mem (wm + ofs) (le_bytes k n) M) = EL x M
Proof
  rw [in_rng_def] >> `wm + ofs + LENGTH (le_bytes k n) <= LENGTH M` by simp [le_bytes_len] >>
  drule el_write >> simp [le_bytes_len]
QED

Theorem store_bytes[local]:
  ?k. mem_ins F wd = (case wd of W64 => Store T_i64 0 | _ => StoreN T_i64 (8 * width_bytes wd) 0) /\
      k = width_bytes wd
Proof
  simp [mem_ins_def] >> Cases_on `wd` >> simp []
QED

Theorem store_run[local]:
  wrel cx p s c /\ a < 16 /\ w2n e + width_bytes wd <= p.mem_size /\ EL l_t0 c.locals = I64 e ==>
  rrun imports hf 6 (c, store_code wd a ++ rest) =
  SOME (c with mem := write_mem (cx.wm + w2n e)
                        (le_bytes (width_bytes wd) (w2n (s.regs a) MOD 2 ** (8 * width_bytes wd))) c.mem, rest)
Proof
  strip_tac >> imp_res_tac wrel_len >> drule_all wrel_regs >> strip_tac >>
  drule_all addr_facts >> rpt strip_tac >>
  `w2n (s.regs a) MOD 2 ** 64 = w2n (s.regs a)` by (irule LESS_MOD >> mp_tac (INST_TYPE [alpha |-> ``:64``] w2n_lt) >> simp []) >>
  Cases_on `wd` >> fs [width_bytes_def] >>
  simp ([store_code_def, mem_ins_def, width_bytes_def, tbytes_def, val_type_def, val_num_def] @ run_ss)
QED

Theorem store_post[local]:
  wrel cx p s c /\ a < 16 /\ b < 16 /\ s.fuel + r < 2 ** 64 /\ zeros fs /\ dh < LENGTH fs /\ EL dh fs = (0, [], hc) ==>
  ins_post fo host imports hf cx p s w [NCheck b imm (width_bytes wd) i; NStore wd a b imm] i r fs
           (check_code wd b imm i r dh ++ store_code wd a ++ rest) rest dh hc c
Proof
  strip_tac >> mp_tac (Q.INST [`rest` |-> `store_code wd a ++ rest`] check_run) >> impl_tac >- fs [] >> strip_tac >>
  qabbrev_tac `e = s.regs b + sw2sw imm` >>
  qabbrev_tac `c1 = c with locals := LUPDATE (I64 e) l_t0 c.locals` >>
  `wrel cx p s c1` by (qunabbrev_tac `c1` >> irule wrel_scratch >> simp []) >>
  `out cx p c c1` by (irule out_mem >> simp [Abbr `c1`]) >>
  imp_res_tac wrel_len >>
  Cases_on `w2n e + width_bytes wd <= p.mem_size` >> fs [b32_def]
  >- (assume_tac (Q.INST [`c` |-> `c1`, `st` |-> `stub i r (dh + 1)`, `rest` |-> `store_code wd a ++ rest`] guard_skip) >>
      `EL l_t0 c1.locals = I64 e` by simp [Abbr `c1`, EL_LUPDATE] >>
      mp_tac (Q.INST [`c` |-> `c1`] store_run) >> impl_tac >- fs [] >> strip_tac >>
      qabbrev_tac `bs = le_bytes (width_bytes wd) (w2n (s.regs a) MOD 2 ** (8 * width_bytes wd))` >>
      `rrun imports hf (6 + 3 + 6) (c, check_code wd b imm i r dh ++ store_code wd a ++ rest) =
       SOME (c1 with mem := write_mem (cx.wm + w2n e) bs c1.mem, rest)`
        by (irule rrun_seq >> goal_assum (first_assum o mp_then Any mp_tac) >> irule rrun_seq >> metis_tac []) >>
      `width_bytes wd <= 8` by (Cases_on `wd` >> simp [width_bytes_def]) >>
      rw [ins_post_def] >> qexists_tac `c1 with mem := write_mem (cx.wm + w2n e) bs c1.mem` >>
      conj_tac
      >- (irule out_trans >> qexists_tac `c1` >> simp [] >> rw [out_def]
          >- (irule write_len >> fs [wrel_def, Abbr `bs`, le_bytes_len]) >>
          qunabbrev_tac `bs` >> irule store_out >> fs [wrel_def, Abbr `c1`] >> qexists_tac `p.mem_size` >> simp []) >>
      disj1_tac >> simp [nops_eval_def, nop_eval_def, in_bounds_def] >>
      `ea s b imm = w2n e` by simp [ea_def, Abbr `e`] >> simp [] >> conj_tac
      >- (qpat_x_assum `wrel cx p s c1` mp_tac >> simp [wrel_def, regs_rel_def] >> strip_tac >>
          `LENGTH (write_mem (cx.wm + w2n e) bs c1.mem) = LENGTH c1.mem` by (irule write_len >> simp [Abbr `bs`, le_bytes_len]) >>
          simp [] >> qunabbrev_tac `bs` >> rpt strip_tac >>
          mp_tac (Q.INST [`wm` |-> `cx.wm`, `sz` |-> `p.mem_size`, `M` |-> `c1.mem`, `f` |-> `s.mem`, `ofs` |-> `w2n (e:word64)`,
                          `k` |-> `width_bytes wd`, `v` |-> `s.regs a`] store_mem) >>
          impl_tac >- simp [] >> disch_then (qspec_then `j` mp_tac) >> simp [])
      >> irule rtc_plug_pair >> irule rrun_rtc >> metis_tac []) >>
  mp_tac (Q.INST [`n` |-> `6`, `x` |-> `1w`, `rest0` |-> `store_code wd a ++ rest`, `ops` |-> `[NCheck b imm (width_bytes wd) i; NStore wd a b imm]`,
                 `es` |-> `check_code wd b imm i r dh ++ store_code wd a ++ rest`] hand_post) >>
  impl_tac >- simp [] >> simp []
QED

Theorem nil_post[local]:
  wrel cx p s c ==> ins_post fo host imports hf cx p s w [] i r fs rest rest dh hc c
Proof
  rw [ins_post_def, nops_eval_def] >> qexists_tac `c` >> simp [out_refl, relationTheory.RTC_REFL]
QED

Theorem div_post[local]:
  wrel cx p s c /\ int_op op /\ d < 16 /\ (!v. op_pre op v <=> v.regs d <> 0w) /\
  (!v. ?a v'. nop_eval fo host p op v w = (INL (set_r v a v'), w)) /\
  s.fuel + r < 2 ** 64 /\ zeros fs /\ dh < LENGTH fs /\ EL dh fs = (0, [], hc) ==>
  ins_post fo host imports hf cx p s w [NZero d i; op] i r fs (zero_code d i r dh ++ op_code op ++ rest) rest dh hc c
Proof
  strip_tac >> rewrite_tac [GSYM APPEND_ASSOC] >> irule zero_post >> simp [] >> strip_tac >>
  first_x_assum (qspec_then `s` strip_assume_tac) >>
  drule_at (Pos (el 4)) op_post >> simp [set_r_def] >>
  disch_then (qspecl_then [`rest`, `imports`, `hf`, `fs`, `cx`, `c`] mp_tac) >> simp [] >> strip_tac >>
  qexists_tac `c''` >> `nop_eval fo host p (NZero d i) s w = (INL s, w)` by simp [nop_eval_def] >>
  simp [nops_eval_def] >> fs [set_r_def]
QED

val ops_ss = [nops_eval_def, nop_eval_def, LET_THM, set_r_def];

(* Every instruction the backend translates, less its charge and its exit. *)
Theorem ins_correct:
  ok_ins n i ins /\ wrel cx p s c /\ s.fuel + r < 2 ** 64 /\ zeros fs /\ dh < LENGTH fs /\ EL dh fs = (0, [], hc) ==>
  ins_post fo host imports hf cx p s w (FST (tr_instr i ins)) i r fs (ins_code i r dh ins ++ rest) rest dh hc c
Proof
  strip_tac >> qpat_x_assum `ok_ins _ _ _` mp_tac >> Cases_on `ins` >>
  simp [ok_ins_def, tr_instr_def, ins_code_def] >> strip_tac >>
  TRY (irule load_post >> simp [] >> NO_TAC) >>
  TRY (irule store_post >> simp [] >> NO_TAC) >>
  TRY (irule nil_post >> simp [] >> NO_TAC) >>
  TRY (irule div_post >> simp [int_op_def, op_pre_def] >> simp ops_ss >> metis_tac [] >> NO_TAC) >>
  irule single_post >> simp [int_op_def, op_pre_def] >> simp ops_ss
QED
