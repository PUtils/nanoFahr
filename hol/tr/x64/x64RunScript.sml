(* Backend B on x86-64 (docs/design/translator.md): the whole function for a program, and what a call of it does.

   x64_bytes is the function: the shared code first, which saves the caller's registers, keeps the control block's address, the
   hand-over's and the bounds limits in its frame, finds the block for the pc and calls vm_step for a hand-over; then the table for jr;
   then the code that loads and stores the VM's registers, the call and the exit; then a block for every pc: with guarded loops
   (lblock) when gl holds, the plain block otherwise. A program too large for
   32-bit branches gets the shared code alone, with an empty table, which then runs every instruction by vm_step.

   x64_run_correct: a call of it, by the System V convention, with a control block that holds a machine state, returns with one that
   holds the state the machine stops in, the same world, and the caller's registers and stack as they were. It is for any program, any
   fuel, either kind of block (gl), any choice of blocks (cov) and any places for the VM's registers (vloc). The steps are the model's own, NextStateX64. The one
   thing assumed is vm_call_ok: that a call of the address in rsi runs one machine step on the control block, as vm_step does. *)
Theory x64Run
Ancestors
  list rich_list machine theorems ntl x64_step x64Step x64Ops x64Check x64Ins x64Block x64Mem x64Loop
Libs
  wordsLib blastLib x64ChainLib

val dtac = CONV_TAC (DEPTH_CONV reduceLib.EXP_CONV) >> RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV reduceLib.EXP_CONV)) >>
           decide_tac;

(* ---- The shared code ---- *)

(* The caller's six registers pushed, then 184 bytes of frame: the slots, k at 128, the hand-over's address at 136, the limits at 144
   to 168, and 8 bytes that keep the stack pointer a multiple of 16 at the call. *)
Definition enter_ins_def:
  enter_ins =
    MAP (\r. Zpush (Zrm (Zr r))) callee ++
    [Zlea (Z64, Zr_rm (RSP, Zm (NONE, ZregBase RSP, sw2sw (-184w : word32))));
     stm RSP 128w RDI; stm RSP 136w RSI]
End

(* The four bounds limits, constants of the program, into the frame. *)
Definition lims_ins_def:
  lims_ins p =
    FLAT (MAP (\wd. [Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RAX, n2w (lim p wd))); stm RSP (n2w (lim_off wd)) RAX]) [W8; W16; W32; W64])
End

Definition status_ins_def:
  status_ins = [ldm RCX RSP 128w; ldm RAX RCX 16w; test_ins]
End

(* A VM register, from the block at rdx into its place, or back. *)
Definition vload_def:
  vload (vloc : num -> loc) j =
    case vloc j of
    | LReg r => [ldm r RDX (n2w (8 * j))]
    | LSlot k => [ldm RAX RDX (n2w (8 * j)); stm RSP (n2w (8 * k)) RAX]
End

Definition vstore_def:
  vstore (vloc : num -> loc) j =
    case vloc j of
    | LReg r => [stm RDX (n2w (8 * j)) r]
    | LSlot k => [ldm RAX RSP (n2w (8 * k)); stm RDX (n2w (8 * j)) RAX]
End

(* The VM's registers, its fuel, the memory's base and the pc; then the pc against the code's length. *)
Definition reload_ins_def:
  reload_ins vloc n =
    [ldm RCX RSP 128w; ldm RDX RCX 32w] ++ FLAT (GENLIST (vload vloc) 16) ++
    [ldm zR10 RCX 8w; ldm zR11 RCX 40w; ldm RAX RCX 0w; cmpi n]
End

(* The pc (in rax), the fuel and the VM's registers back to the control block, and the call. *)
Definition step_ins_def:
  step_ins vloc =
    [ldm RCX RSP 128w; stm RCX 0w RAX; stm RCX 8w zR10; ldm RDX RCX 32w] ++ FLAT (GENLIST (vstore vloc) 16) ++
    [Zmov (Z_ALWAYS, Z64, Zr_rm (RDI, Zr RCX)); ldm RAX RSP 136w; Zcall (Zrm (Zr RAX))]
End

Definition leave_ins_def:
  leave_ins =
    [Zlea (Z64, Zr_rm (RSP, Zm (NONE, ZregBase RSP, sw2sw (184w : word32))))] ++ MAP (\r. Zpop (Zr r)) (REVERSE callee) ++
    [Zret 0w]
End

(* At p_jump, with a pc below the code's length in rax: the table's address, the entry's, and there. *)
Definition jump_ins_def:
  jump_ins = [Zlea (Z64, Zr_rm (RCX, Zm (NONE, ZripBase, sw2sw (6w : word32))));
              Zlea (Z64, Zr_rm (RAX, Zm (SOME (3w, RAX), ZregBase RCX, 0w))); Zjmp (Zr RAX)]
End

(* ---- Where things are ---- *)

(* The fixed part: the entry and the limits to 106, the status to 132, then p_step, a jump to the hand-over's code, and p_jump, the
   jump through the table, which starts at 150. The rest depends on the code's length n and on vloc. *)
Definition p_status_def:
  p_status = 106n
End

Definition t_pos_def:
  t_pos = 150n
End

Definition r_pos_def:
  r_pos n = t_pos + 8 * n
End

Definition s_pos_def:
  s_pos vloc n = r_pos n + LENGTH (enc_all (reload_ins vloc n)) + 11
End

Definition l_pos_def:
  l_pos vloc n = s_pos vloc n + LENGTH (enc_all (step_ins vloc)) + 5
End

Definition b_pos_def:
  b_pos vloc n = l_pos vloc n + LENGTH (enc_all leave_ins)
End

(* A table entry: a jmp, and three bytes never run. *)
Definition entry_def:
  entry h t = goto_at h t ++ [0w; 0w; 0w]
End

Definition shared_def:
  shared vloc p n bl =
    enc_all (enter_ins ++ lims_ins p ++ status_ins) ++
    jcc Z_NE (rel 127 (l_pos vloc n)) ++ goto_at 127 (r_pos n) ++ goto_at p_step (s_pos vloc n) ++
    enc_all jump_ins ++ FLAT (GENLIST (\i. entry (t_pos + 8 * i) (bl i)) n) ++
    enc_all (reload_ins vloc n) ++ jcc Z_NB (rel (s_pos vloc n - 5) p_step) ++ goto_at (s_pos vloc n - 5) p_jump ++
    enc_all (step_ins vloc) ++ goto_at (l_pos vloc n - 5) p_status ++
    enc_all leave_ins
End

(* ---- The function ---- *)

(* The block for pc i: with guarded loops (lblock) when gl holds, else the plain block. *)
Definition xblock_def:
  xblock gl vloc loc cov p h i = if gl then lblock vloc loc cov p h i else block vloc loc cov p h i
End

Theorem xblock_len:
  LENGTH (xblock gl vloc loc cov p h i) = LENGTH (xblock gl vloc (K 0) cov p 0 i)
Proof
  rw [xblock_def] >- MATCH_ACCEPT_TAC lblock_len >> MATCH_ACCEPT_TAC block_len
QED

Theorem xblock_correct:
  s.stat = Running /\ s.pc < p.code_len /\ x64_rel vloc cx p s ms /\ ms.RIP = at base (loc s.pc) /\
  bytes_at ms.MEM base bs /\ code_safe cx p base bs /\
  sub_at bs (loc s.pc) (xblock gl vloc loc cov p (loc s.pc) s.pc) /\
  loc s.pc + LENGTH (xblock gl vloc (K 0) cov p 0 s.pc) < 2 ** 31 /\
  p.code_len < 2 ** 31 /\ (!i. i < p.code_len ==> loc i < 2 ** 31) ==>
  path_post fo host vloc cx p base loc s w ms
Proof
  Cases_on `gl` >> rewrite_tac [xblock_def] >> strip_tac >- metis_tac [lblock_correct] >> metis_tac [block_at_correct]
QED

Definition blen_def:
  blen gl vloc cov p i = LENGTH (xblock gl vloc (K 0) cov p 0 i)
End

(* Where the block for pc i starts. *)
Definition bloc_def:
  bloc gl vloc cov p i = b_pos vloc p.code_len + SUM (GENLIST (blen gl vloc cov p) i)
End

(* Whether every branch reaches. *)
Definition fits_def:
  fits gl vloc cov p <=> bloc gl vloc cov p p.code_len < 2 ** 31
End

Definition blk_bytes_def:
  blk_bytes gl vloc cov p i = xblock gl vloc (bloc gl vloc cov p) cov p (bloc gl vloc cov p i) i
End

Definition x64_bytes_def:
  x64_bytes gl vloc cov p =
    if fits gl vloc cov p then
      shared vloc p p.code_len (bloc gl vloc cov p) ++ FLAT (GENLIST (blk_bytes gl vloc cov p) p.code_len)
    else shared vloc p 0 (K 0)
End

(* With plain blocks only, no guarded loops: what nftr-x64 writes. *)
Overload x64_bytes_plain = ``x64_bytes F``

(* ---- The control block, the layout, and the call of vm_step ---- *)

(* The machine state s, as hol/vm's rep has it: the pc, the fuel, the status by its code sc, the halt value, where the registers, the
   memory and its size are, and the registers and the memory themselves. *)
Definition cb_def:
  cb sc cx p (s : state) M <=>
    read_mem64 M cx.cx_k = n2w s.pc /\ read_mem64 M (cx.cx_k + 8w) = n2w s.fuel /\ read_mem64 M (cx.cx_k + 16w) = sc s.stat /\
    (!v. s.stat = Halted v ==> read_mem64 M (cx.cx_k + 24w) = v) /\
    read_mem64 M (cx.cx_k + 32w) = cx.cx_r /\ read_mem64 M (cx.cx_k + 40w) = cx.cx_m /\
    read_mem64 M (cx.cx_k + 48w) = n2w p.mem_size /\
    (!j. j < 16 ==> read_mem64 M (cx.cx_r + n2w (8 * j)) = s.regs j) /\
    (!j. j < p.mem_size ==> M (cx.cx_m + n2w j) = s.mem j) /\
    s.pc < dimword (:64) /\ s.fuel < dimword (:64)
End

(* What of it the blocks leave alone. *)
Definition ctl_def:
  ctl cx p M <=>
    read_mem64 M (cx.cx_k + 16w) = 0w /\ read_mem64 M (cx.cx_k + 32w) = cx.cx_r /\
    read_mem64 M (cx.cx_k + 40w) = cx.cx_m /\ read_mem64 M (cx.cx_k + 48w) = n2w p.mem_size
End

(* The stack this function uses, from the return address of its call of vm_step to its own: 248 bytes from cx_sp - 8. *)
Definition stk_def:
  stk cx = cx.cx_sp - 8w
End

(* Nothing overlaps: the control block, the registers, the memory, the stack and the code. *)
Definition lay_ok_def:
  lay_ok cx p base len <=>
    w2n cx.cx_m + p.mem_size <= dimword (:64) /\ p.mem_size + 1 < dimword (:64) /\ len < 2 ** 31 /\
    apart cx.cx_k 56 cx.cx_r 128 /\ apart cx.cx_k 56 cx.cx_m p.mem_size /\ apart cx.cx_k 56 (stk cx) 248 /\
    apart cx.cx_k 56 base len /\ apart cx.cx_r 128 cx.cx_m p.mem_size /\ apart cx.cx_r 128 (stk cx) 248 /\
    apart cx.cx_r 128 base len /\ apart cx.cx_m p.mem_size (stk cx) 248 /\ apart cx.cx_m p.mem_size base len /\
    apart (stk cx) 248 base len
End

(* What this function writes: the pc and fuel, the registers, the memory and its stack but the return address. Inv is whatever else
   vm_step needs of memory, and it holds of any memory that differs only there. *)
Definition own_def:
  own cx (p : prog) z <=>
    in_rng cx.cx_k 16 z \/ in_rng cx.cx_r 128 z \/ in_rng cx.cx_m p.mem_size z \/ in_rng (stk cx) 240 z
End

Definition inv_ok_def:
  inv_ok cx p Inv <=> !M M'. Inv M /\ (!z. ~own cx p z ==> M' z = M z) ==> Inv M'
End

(* What holds of memory all through the run: the code, Inv, the caller's registers where the pushes put them, and the return
   address. *)
Definition keep_def:
  keep cx base bs Inv sav ret M <=>
    bytes_at M base bs /\ Inv M /\ (!j. j < 6 ==> read_mem64 M (cx.cx_sp + n2w (224 - 8 * j)) = EL j sav) /\
    read_mem64 M (cx.cx_sp + 232w) = ret
End

(* The frame above the slots. *)
Definition frame_def:
  frame cx p M <=>
    read_mem64 M (cx.cx_sp + 128w) = cx.cx_k /\ read_mem64 M (cx.cx_sp + 136w) = cx.cx_stp /\
    !wd. read_mem64 M (cx.cx_sp + n2w (lim_off wd)) = n2w (lim p wd)
End

(* ---- Steps of the processor and of the host's world ---- *)

(* A step is the processor's, or ext's: whatever the host does to both when vm_step calls it. *)
Definition sys_def:
  sys ext (a : x64_state # 'w) (b : x64_state # 'w) <=> (x64_next (FST a) (FST b) /\ SND b = SND a) \/ ext a b
End

Theorem sys_lift:
  RTC x64_next ms ms' ==> !w. RTC (sys ext) (ms, w) (ms', w)
Proof
  qid_spec_tac `ms'` >> qid_spec_tac `ms` >> ho_match_mp_tac relationTheory.RTC_INDUCT >> rw [relationTheory.RTC_REFL] >>
  irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> qexists_tac `(ms', w)` >> simp [sys_def]
QED

Theorem sys_trans:
  RTC (sys ext) a b /\ RTC (sys ext) b c ==> RTC (sys ext) a c
Proof
  metis_tac [relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]
QED

(* The assumption. From a call, with the control block holding a running state s, the processor and the world reach the return with it
   holding the state one step leaves, and the world that step leaves; rbx, rbp, r12 to r15 and rsp as the convention keeps them, and this
   function's stack and code as they were. *)
Definition vm_call_ok_def:
  vm_call_ok ext sc fo host cx p base bs Inv <=>
    !ms s (w : 'w).
      cb sc cx p s ms.MEM /\ s.stat = Running /\ Inv ms.MEM /\ x64_ok ms /\ ms.RIP = cx.cx_stp /\ ms.REG RDI = cx.cx_k /\
      ms.REG RSP = cx.cx_sp - 8w ==>
      ?ms'. RTC (sys ext) (ms, w) (ms', SND (step fo host p s w)) /\ x64_ok ms' /\
            ms'.RIP = read_mem64 ms.MEM (cx.cx_sp - 8w) /\ ms'.REG RSP = cx.cx_sp /\
            (!r. MEM r callee ==> ms'.REG r = ms.REG r) /\
            cb sc cx p (FST (step fo host p s w)) ms'.MEM /\ Inv ms'.MEM /\
            !z. in_rng cx.cx_sp 240 z \/ in_rng base (LENGTH bs) z ==> ms'.MEM z = ms.MEM z
End

(* Where a call starts: rdi is the control block, rsi the address of vm_step, rsp the return address, and there is room below it. *)
Definition at_entry_def:
  at_entry sc cx p base bs Inv s ms <=>
    cb sc cx p s ms.MEM /\ bytes_at ms.MEM base bs /\ Inv ms.MEM /\ x64_ok ms /\ ms.RIP = base /\ ms.REG RDI = cx.cx_k /\
    ms.REG RSI = cx.cx_stp /\ ms.REG RSP = cx.cx_sp + 232w
End

(* ---- Lengths ---- *)

val more = List.mapPartial (fn ((_, n), (th, _)) =>
  if String.isPrefix "e_" n andalso String.isSuffix "_def" n then SOME th else NONE) (DB.thy "x64");
val () = computeLib.add_funs ([x64Theory.encode_def, x64Theory.rex_prefix_def, x64Theory.not_byte_def, x64Theory.is_rax_def,
  x64Theory.xmm_mem_to_rm_def, x64Theory.encode_sse_binop_def, x64Theory.encode_sse_def, x64Theory.Zsize_width_def] @ more);

Theorem mov64_len[local]:
  LENGTH (encode (Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RAX, w)))) = 10
Proof
  EVAL_TAC >> rw [] >> EVAL_TAC
QED

Theorem fixed_lens:
  LENGTH (enc_all enter_ins) = 34 /\ LENGTH (enc_all (lims_ins p)) = 72 /\ LENGTH (enc_all status_ins) = 15 /\
  LENGTH (enc_all jump_ins) = 13 /\ LENGTH (enc_all leave_ins) = 19
Proof
  rewrite_tac [lims_ins_def] >> simp_tac (srw_ss()) [enc_all_def, mov64_len] >> EVAL_TAC
QED

(* ---- Ranges and memory ---- *)

(* A range from an offset, by the distance from the base. *)
Theorem rng_base:
  d + n <= dimword (:64) ==> (in_rng (a + n2w d) n z <=> d <= w2n (z - a) /\ w2n (z - a) < d + n)
Proof
  strip_tac >> rewrite_tac [in_rng_def] >>
  `z - (a + n2w d) = (z - a) - n2w d` by rewrite_tac [wordsTheory.WORD_SUB_PLUS] >> pop_assum SUBST1_TAC >>
  Cases_on `z - a` >> simp_tac std_ss [wordsTheory.w2n_n2w] >> `d < dimword (:64) \/ n = 0` by decide_tac
  >- (Cases_on `d <= n'`
      >- (`n2w n' - n2w d = n2w (n' - d) : word64` by simp [wordsTheory.n2w_sub] >> asm_simp_tac std_ss [] >>
          `n' - d < dimword (:64)` by decide_tac >> asm_simp_tac std_ss [wordsTheory.w2n_n2w] >> decide_tac)
      >> `n2w n' - n2w d = n2w (dimword (:64) - (d - n')) : word64`
           by (rewrite_tac [wordsTheory.word_sub_def, wordsTheory.word_2comp_n2w, wordsTheory.word_add_n2w] >>
               `d MOD dimword (:64) = d` by simp [] >> asm_rewrite_tac [] >>
               `n' + (dimword (:64) - d) = dimword (:64) - (d - n')` by decide_tac >> asm_rewrite_tac []) >>
      asm_simp_tac std_ss [] >> `dimword (:64) - (d - n') < dimword (:64)` by decide_tac >>
      asm_simp_tac std_ss [wordsTheory.w2n_n2w] >> decide_tac)
  >> simp []
QED

Theorem rng_sub:
  in_rng (a + n2w d) k z /\ d + k <= n /\ n <= dimword (:64) ==> in_rng a n z
Proof
  strip_tac >> `d + k <= dimword (:64)` by decide_tac >> fs [rng_base] >> rw [in_rng_def] >> decide_tac
QED

Theorem rng_sub0:
  in_rng a k z /\ k <= n ==> in_rng a n z
Proof
  rw [in_rng_def]
QED

Theorem apart_in:
  apart a n b m /\ in_rng a n z ==> ~in_rng b m z
Proof
  rw [apart_def] >> metis_tac []
QED

Theorem apart_sym:
  apart a n b m ==> apart b m a n
Proof
  rw [apart_def] >> metis_tac []
QED

Theorem write_out:
  ~in_rng a 8 z ==> write_mem64 m a v z = m z
Proof
  strip_tac >> `!k. k < 8 ==> a + n2w k <> z`
    by (rpt strip_tac >> qpat_x_assum `~in_rng _ _ _` mp_tac >> rewrite_tac [in_rng_def] >>
        pop_assum (SUBST1_TAC o SYM) >> simp []) >>
  `a <> z` by (first_x_assum (qspec_then `0` mp_tac) >> simp []) >>
  MAP_EVERY (fn i => first_assum (mp_tac o Q.SPEC `^(numSyntax.term_of_int i)`)) [1, 2, 3, 4, 5, 6, 7] >>
  simp_tac std_ss [] >> rpt strip_tac >> asm_simp_tac std_ss [write_mem64_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem read_out:
  (!z. in_rng a 8 z ==> m' z = m z) ==> read_mem64 m' a = read_mem64 m a
Proof
  strip_tac >> irule read_mem64_same >> rpt strip_tac >> first_x_assum irule >> irule in_rng_at >> simp []
QED

Theorem bytes_keep:
  bytes_at m a bs /\ LENGTH bs <= dimword (:64) /\ (!z. in_rng a (LENGTH bs) z ==> m' z = m z) ==> bytes_at m' a bs
Proof
  rw [bytes_el] >> `m' (a + n2w i) = m (a + n2w i)` by (first_x_assum irule >> irule in_rng_at >> simp []) >>
  asm_simp_tac std_ss []
QED

(* A read of eight bytes after a write of eight others, both from one base. *)
Theorem rw_off:
  (d1 + 8 <= d2 \/ d2 + 8 <= d1) /\ d1 + 8 <= dimword (:64) /\ d2 + 8 <= dimword (:64) ==>
  read_mem64 (write_mem64 m (a + n2w d1) v) (a + n2w d2) = read_mem64 m (a + n2w d2)
Proof
  strip_tac >> irule read_out >> rpt strip_tac >> irule write_out >> rfs [rng_base] >> decide_tac
QED

Theorem write_in:
  (!z. in_rng a 8 z ==> P z) ==> !z. ~P z ==> write_mem64 m a v z = m z
Proof
  metis_tac [write_out]
QED

Theorem sp_stk:
  cx.cx_sp + n2w d = stk cx + n2w (d + 8) /\ cx.cx_sp - 8w = stk cx + n2w 0 /\ cx.cx_sp = stk cx + n2w 8
Proof
  rw [stk_def, GSYM wordsTheory.word_add_n2w] >> CONV_TAC wordsLib.WORD_ARITH_CONV
QED

(* ---- The shared code's parts, where they are ---- *)

Theorem entry_len[local]:
  LENGTH (entry h t) = 8
Proof
  simp [entry_def, goto_len]
QED

Theorem flat_len8[local]:
  (!i. LENGTH (f i) = 8) ==> !n. LENGTH (FLAT (GENLIST f n)) = 8 * n
Proof
  strip_tac >> Induct >> asm_simp_tac std_ss [GENLIST, SNOC_APPEND, FLAT_APPEND, LENGTH_APPEND, FLAT, LENGTH,
                                             arithmeticTheory.MULT_SUC] >> decide_tac
QED

Theorem flat_split[local]:
  !n i. i < n ==> ?rest. FLAT (GENLIST f n) = FLAT (GENLIST f i) ++ f i ++ rest
Proof
  Induct >> rw [GENLIST, SNOC_APPEND, FLAT_APPEND] >> Cases_on `i = n` >> fs [] >>
  `i < n` by decide_tac >> res_tac >> qexists_tac `rest ++ f n` >> simp []
QED

Theorem table_len[local]:
  LENGTH (FLAT (GENLIST (\i. entry (g i) (h i)) n)) = 8 * n
Proof
  qspec_tac (`n`, `n`) >> irule flat_len8 >> simp [entry_len]
QED

Theorem shared_len:
  LENGTH (shared vloc p n bl) = b_pos vloc n
Proof
  simp_tac std_ss [shared_def, enc_all_append, LENGTH_APPEND, fixed_lens, jcc_len, goto_len, b_pos_def, l_pos_def,
                   s_pos_def, r_pos_def, t_pos_def, table_len] >> decide_tac
QED

Definition parts_def:
  parts vloc p n bl M base <=>
    code_at M (at base 0) enter_ins /\ code_at M (at base 34) (lims_ins p) /\ code_at M (at base p_status) status_ins /\
    bytes_at M (at base 121) (jcc Z_NE (rel 127 (l_pos vloc n))) /\ bytes_at M (at base 127) (goto_at 127 (r_pos n)) /\
    bytes_at M (at base p_step) (goto_at p_step (s_pos vloc n)) /\ code_at M (at base p_jump) jump_ins /\
    (!i. i < n ==> bytes_at M (at base (t_pos + 8 * i)) (entry (t_pos + 8 * i) (bl i))) /\
    code_at M (at base (r_pos n)) (reload_ins vloc n) /\
    bytes_at M (at base (r_pos n + LENGTH (enc_all (reload_ins vloc n)))) (jcc Z_NB (rel (s_pos vloc n - 5) p_step)) /\
    bytes_at M (at base (s_pos vloc n - 5)) (goto_at (s_pos vloc n - 5) p_jump) /\
    code_at M (at base (s_pos vloc n)) (step_ins vloc) /\
    bytes_at M (at base (l_pos vloc n - 5)) (goto_at (l_pos vloc n - 5) p_status) /\
    code_at M (at base (l_pos vloc n)) leave_ins
End

Theorem sub_at_pos[local]:
  x = y /\ sub_at bs y xs ==> sub_at bs x xs
Proof
  rw []
QED

(* The goal sub_at bs x piece, from an assumption sub_at bs y piece with x = y by arithmetic. *)
fun pos_tac defs (asl, w) =
  let val (_, args) = strip_comb w
      val pc = el 3 args
      fun is_it a = case strip_comb a of
                      (c, [_, _, pc']) => is_const c andalso fst (dest_const c) = "sub_at" andalso aconv pc pc'
                    | _ => false
      val a = first is_it asl
      val y = el 2 (snd (strip_comb a))
  in (MATCH_MP_TAC (INST [mk_var ("y", numSyntax.num) |-> y] (SPEC_ALL sub_at_pos)) >> CONJ_TAC >- (simp_tac std_ss defs >> decide_tac) >>
      ACCEPT_TAC (ASSUME a)) (asl, w) end;

Theorem bytes_parts:
  bytes_at M base bs /\ sub_at bs 0 (shared vloc p n bl) ==> parts vloc p n bl M base
Proof
  rewrite_tac [shared_def, enc_all_append] >> strip_tac >>
  rpt (qpat_x_assum `sub_at _ _ (_ ++ _)` (strip_assume_tac o MATCH_MP sub_split)) >>
  `!i. i < n ==> sub_at bs (t_pos + 8 * i) (entry (t_pos + 8 * i) (bl i))`
    by (rpt strip_tac >>
        mp_tac (Q.ISPECL [`n:num`, `i:num`] (Q.ISPEC `\i. entry (t_pos + 8 * i) ((bl : num -> num) i)` (Q.GEN `f` flat_split))) >>
        asm_rewrite_tac [] >> strip_tac >> qpat_x_assum `sub_at bs _ (FLAT _)` mp_tac >> asm_rewrite_tac [] >> simp_tac std_ss [] >> strip_tac >>
        drule sub_split >> strip_tac >> drule sub_split >> strip_tac >>
        pos_tac [LENGTH_APPEND, fixed_lens, jcc_len, goto_len, t_pos_def, table_len]) >>
  rewrite_tac [parts_def, code_at_bytes] >> rpt conj_tac >> TRY (rpt strip_tac) >> irule code_of_sub >>
  qexists_tac `bs` >> asm_rewrite_tac [] >> TRY (first_x_assum irule >> asm_rewrite_tac [] >> NO_TAC) >>
  pos_tac [LENGTH_APPEND, fixed_lens, jcc_len, goto_len, t_pos_def, r_pos_def, s_pos_def, l_pos_def, p_status_def,
           p_step_def, p_jump_def, LENGTH, entry_len, table_len]
QED

(* ---- One instruction after another ---- *)

val upd = combinTheory.APPLY_UPDATE_THM;

Theorem next_ex[local]:
  NextStateX64 ms = SOME X ==> ?ms'. RTC x64_next ms ms' /\ ms' = X
Proof
  rw [] >> irule rtc1 >> asm_rewrite_tac []
QED

Theorem at_addc[local]:
  n2w k + at base h = at base (h + k)
Proof
  once_rewrite_tac [wordsTheory.WORD_ADD_COMM] >> rewrite_tac [at_add]
QED

Theorem ok_ex[local]:
  x64_ok ms /\ ms'.exception = ms.exception ==> x64_ok ms'
Proof
  rw [x64_ok_def]
QED

val encode_tm = prim_mk_const {Thy = "x64", Name = "encode"};
fun len_conv t =
  if listSyntax.is_length t andalso is_comb (rand t) andalso same_const (rator (rand t)) encode_tm andalso
     null (free_vars t) then EVAL t else NO_CONV t;

(* Code at an address: each instruction's bytes at its own, from at base h on. *)
val cnorm = SIMP_RULE std_ss [at_add] o CONV_RULE (DEPTH_CONV len_conv) o REWRITE_RULE [code_at_def, mov64_len];

(* From an assumption NextStateX64 ms = SOME X: a state v for X, RTC x64_next ms v, its fields, x64_ok v, and its rip from the
   one before's. *)
fun name_tac v : tactic =
  qpat_x_assum `NextStateX64 _ = SOME _` (fn th =>
    let val ms0 = rand (lhs (concl th))
    in mp_tac (MATCH_MP next_ex th) >>
       disch_then (X_CHOOSE_THEN v (fn t => let val (r, e) = CONJ_PAIR t in
         assume_tac r >> strip_assume_tac (SIMP_RULE (std_ss ++ simpLib.type_ssfrag ``:x64_state``)
                                             [x64Theory.x64_state_component_equality] e) end)) >>
       qpat_assum `x64_ok ^ms0` (fn ok => qpat_assum `(^v).exception = _` (fn ex => assume_tac (MATCH_MP ok_ex (CONJ ok ex)))) >>
       TRY (qpat_assum `(^ms0).RIP = _` (fn r0 =>
              qpat_x_assum `(^v).RIP = _` (fn th =>
                assume_tac (SIMP_RULE std_ss [at_add, at_addc] (CONV_RULE (DEPTH_CONV len_conv) (REWRITE_RULE [r0, mov64_len] th))))))
    end);

(* One instruction by its lemma th, from the state the instantiation names, to a state called nm. *)
fun rr th insts nm : tactic =
  inst_mp th insts >> impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) [base_ok_def]) >> strip_tac >>
  name_tac (mk_var (nm, ``:x64_state``));

(* ---- p_status: the status ---- *)

Theorem status_correct:
  x64_ok ms /\ ms.RIP = at base p_status /\ ms.REG RSP = cx.cx_sp /\ frame cx p ms.MEM /\ cb sc cx p s ms.MEM /\
  parts vloc p n bl ms.MEM base /\ l_pos vloc n < 2 ** 31 ==>
  ?ms'. RTC x64_next ms ms' /\ ms'.MEM = ms.MEM /\ x64_ok ms' /\ ms'.REG RSP = ms.REG RSP /\
        (!r. MEM r callee ==> ms'.REG r = ms.REG r) /\
        ms'.RIP = if sc s.stat = 0w then at base (r_pos n) else at base (l_pos vloc n)
Proof
  rewrite_tac [parts_def, p_status_def] >> strip_tac >>
  qpat_x_assum `code_at _ (at base 106) _` (strip_assume_tac o cnorm o REWRITE_RULE [status_ins_def]) >>
  rr step_ldm [`ms` |-> `ms`, `r` |-> `RCX`, `b` |-> `RSP`, `d` |-> `128w`] "ms1" >>
  `ms1.REG RCX = cx.cx_k` by (asm_simp_tac (srw_ss()) [upd] >> fs [frame_def]) >>
  rr step_ldm [`ms` |-> `ms1`, `r` |-> `RAX`, `b` |-> `RCX`, `d` |-> `16w`] "ms2" >>
  `ms2.REG RAX = sc s.stat` by (asm_simp_tac (srw_ss()) [upd] >> fs [cb_def]) >>
  rr step_test [`ms` |-> `ms2`] "ms3" >>
  rr step_jne [`ms` |-> `ms3`, `b` |-> `sc s.stat = 0w`, `d` |-> `rel 127 (l_pos vloc n)`] "ms4" >>
  `r_pos n + 5 < l_pos vloc n` by simp [l_pos_def, s_pos_def] >>
  `at base 127 + sw2sw (rel 127 (l_pos vloc n)) = at base (l_pos vloc n)` by (irule at_rel >> dtac) >>
  `!r. r <> RCX /\ r <> RAX ==> ms4.REG r = ms.REG r` by asm_simp_tac (srw_ss()) [upd] >>
  `ms4.MEM = ms.MEM` by asm_rewrite_tac [] >>
  Cases_on `sc s.stat = 0w`
  >- (`ms4.RIP = at base 127` by asm_rewrite_tac [] >>
      inst_mp goto_at_correct [`ms` |-> `ms4`, `h` |-> `127`, `t` |-> `r_pos n`] >>
      impl_tac >- (asm_rewrite_tac [] >> dtac) >> strip_tac >> name_tac ``ms5 : x64_state`` >>
      qexists_tac `ms5` >> asm_rewrite_tac [] >> rpt conj_tac
      >- chain_tac rtc_trans []
      >- simp [upd]
      >> rw [callee_def] >> simp [upd])
  >> qexists_tac `ms4` >> asm_rewrite_tac [] >> rpt conj_tac
  >- chain_tac rtc_trans []
  >- simp [upd]
  >> rw [callee_def] >> simp [upd]
QED

(* ---- The VM's registers, into their places and back ---- *)

Theorem code_keep:
  code_at m a is /\ code_len is <= dimword (:64) /\ (!z. in_rng a (code_len is) z ==> m' z = m z) ==> code_at m' a is
Proof
  rewrite_tac [code_at_bytes, code_len_enc] >> strip_tac >> irule bytes_keep >> asm_rewrite_tac [] >> metis_tac []
QED

Theorem flat_snoc[local]:
  FLAT (GENLIST f (SUC j)) = FLAT (GENLIST f j) ++ f j
Proof
  simp [GENLIST, SNOC_APPEND, FLAT_APPEND]
QED

fun sub_tac d k = match_mp_tac (Q.SPECL [d, k] (Q.GENL [`d`, `k`] rng_sub));

Theorem in8[local]:
  j < 16 /\ in_rng (a + n2w (8 * j)) 8 z ==> in_rng a 128 z
Proof
  strip_tac >> sub_tac `8 * j` `8` >> asm_simp_tac (srw_ss()) [] >> decide_tac
QED

Theorem vloads_correct:
  !j. j <= 16 ==>
    !ms. vloc_ok vloc /\ x64_ok ms /\ ms.REG RDX = cx.cx_r /\ ms.REG RSP = cx.cx_sp /\ apart cx.cx_r 128 cx.cx_sp 128 /\
         (!i. i < 16 ==> read_mem64 ms.MEM (cx.cx_r + n2w (8 * i)) = rv i) /\
         code_at ms.MEM ms.RIP (FLAT (GENLIST (vload vloc) j)) /\ code_len (FLAT (GENLIST (vload vloc) j)) <= dimword (:64) /\
         apart ms.RIP (code_len (FLAT (GENLIST (vload vloc) j))) cx.cx_sp 128 ==>
         ?ms'. RTC x64_next ms ms' /\ x64_ok ms' /\ ms'.RIP = ms.RIP + n2w (code_len (FLAT (GENLIST (vload vloc) j))) /\
               (!i. i < j ==> loc_val ms' (vloc i) = rv i) /\
               (!r. ~MEM r pool /\ r <> RAX ==> ms'.REG r = ms.REG r) /\
               (!z. ~in_rng cx.cx_sp 128 z ==> ms'.MEM z = ms.MEM z)
Proof
  Induct >- (rw [] >> qexists_tac `ms` >> simp [code_len_def]) >>
  rpt strip_tac >> `j <= 16 /\ j < 16` by decide_tac >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o REWRITE_RULE [flat_snoc, code_at_append]) >>
  qpat_x_assum `code_len _ <= _` (assume_tac o REWRITE_RULE [flat_snoc, code_len_append]) >>
  qpat_x_assum `apart _ (code_len _) _ _` (assume_tac o REWRITE_RULE [flat_snoc, code_len_append]) >>
  rewrite_tac [flat_snoc, code_len_append] >>
  qabbrev_tac `L = code_len (FLAT (GENLIST (vload vloc) j))` >>
  qpat_x_assum `j <= 16 ==> _` (fn ih => qpat_assum `j <= 16` (fn h => mp_tac (Q.SPEC `ms` (MP ih h)))) >> impl_tac
  >- (asm_rewrite_tac [] >> conj_tac >- decide_tac >> rewrite_tac [apart_def] >> rpt strip_tac >>
      `in_rng ms.RIP (L + code_len (vload vloc j)) z` by (irule rng_sub0 >> qexists_tac `L` >> asm_rewrite_tac [] >> decide_tac) >>
      metis_tac [apart_in]) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `code_at ms1.MEM (ms.RIP + n2w L) (vload vloc j)`
    by (irule code_keep >> conj_tac >- decide_tac >> qexists_tac `ms.MEM` >> asm_rewrite_tac [] >>
        rpt strip_tac >> first_x_assum irule >>
        `in_rng ms.RIP (L + code_len (vload vloc j)) z` by (sub_tac `L` `code_len (vload vloc j)` >> asm_simp_tac std_ss []) >>
        metis_tac [apart_in]) >>
  `loc_ok (vloc j) /\ !i. i < 16 /\ i <> j ==> vloc i <> vloc j` by (fs [vloc_ok_def] >> metis_tac []) >>
  `ms1.REG RDX = cx.cx_r /\ ms1.REG RSP = cx.cx_sp` by asm_simp_tac (srw_ss()) [pool_def] >>
  `read_mem64 ms1.MEM (cx.cx_r + n2w (8 * j)) = rv j`
    by (qpat_x_assum `!i. i < 16 ==> read_mem64 ms.MEM _ = _` (qspec_then `j` mp_tac) >> asm_rewrite_tac [] >>
        disch_then (SUBST1_TAC o SYM) >> irule read_out >> rpt strip_tac >> first_x_assum irule >>
        irule apart_in >> qexistsl_tac [`cx.cx_r`, `128`] >> asm_rewrite_tac [] >> metis_tac [in8]) >>
  `(8 * j) < 2 ** 31` by simp [] >>
  Cases_on `vloc j`
  >- (rename1 `vloc j = LReg r` >> `MEM r pool` by fs [loc_ok_def] >>
      `r <> RAX /\ r <> RSP /\ r <> RDX` by (fs [pool_def] >> rw [] >> fs []) >>
      qpat_assum `vloc j = _` (fn eq => qpat_x_assum `code_at ms1.MEM _ (vload _ _)`
        (strip_assume_tac o SIMP_RULE (std_ss ++ simpLib.type_ssfrag ``:loc``) [vload_def, code_at_def, eq])) >>
      rr step_ldm [`ms` |-> `ms1`, `r` |-> `r`, `b` |-> `RDX`, `d` |-> `n2w (8 * j)`] "ms2" >>
      qexists_tac `ms2` >> rpt conj_tac
      >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- asm_rewrite_tac []
      >- asm_simp_tac (srw_ss()) [code_len_def, vload_def, GSYM wordsTheory.word_add_n2w]
      >- (rpt strip_tac >> Cases_on `i = j`
          >- (asm_simp_tac (srw_ss()) [loc_val_def, upd, imm31] >> metis_tac [wordsTheory.WORD_ADD_COMM]) >>
          `i < j /\ i < 16` by decide_tac >> `vloc i <> LReg r` by metis_tac [] >>
          qpat_x_assum `!i. i < j ==> loc_val ms1 _ = _` (qspec_then `i` mp_tac) >> asm_rewrite_tac [] >>
          disch_then (SUBST1_TAC o SYM) >> Cases_on `vloc i` >> fs [loc_val_def, slot_def, upd])
      >- (rpt strip_tac >> `r <> r'` by (strip_tac >> fs []) >> asm_simp_tac std_ss [upd])
      >> asm_rewrite_tac [])
  >> rename1 `vloc j = LSlot k` >> `k < 16` by fs [loc_ok_def] >> `8 * k < 2 ** 31` by simp [] >>
  qpat_assum `vloc j = _` (fn eq => qpat_x_assum `code_at ms1.MEM _ (vload _ _)`
    (strip_assume_tac o SIMP_RULE (std_ss ++ simpLib.type_ssfrag ``:loc``) [vload_def, code_at_def, eq])) >>
  rr step_ldm [`ms` |-> `ms1`, `r` |-> `RAX`, `b` |-> `RDX`, `d` |-> `n2w (8 * j)`] "ms2" >>
  rr step_stm [`ms` |-> `ms2`, `b` |-> `RSP`, `d` |-> `n2w (8 * k)`, `r` |-> `RAX`] "ms3" >>
  `ms3.MEM = write_mem64 ms1.MEM (cx.cx_sp + n2w (8 * k)) (rv j) /\ ms3.REG RSP = cx.cx_sp /\
   !r. r <> RAX ==> ms3.REG r = ms1.REG r`
    by (asm_simp_tac (srw_ss()) [upd, imm31] >> metis_tac [wordsTheory.WORD_ADD_COMM]) >>
  qexists_tac `ms3` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule rtc_trans >> qexists_tac `ms2` >> asm_rewrite_tac [])
  >- asm_rewrite_tac []
  >- asm_simp_tac (srw_ss()) [code_len_def, vload_def, GSYM wordsTheory.word_add_n2w]
  >- (rpt strip_tac >> Cases_on `i = j`
      >- asm_simp_tac std_ss [loc_val_def, slot_def, read_write_same] >>
      `i < j /\ i < 16` by decide_tac >> `vloc i <> LSlot k` by metis_tac [] >>
      qpat_x_assum `!i. i < j ==> loc_val ms1 _ = _` (qspec_then `i` mp_tac) >> asm_rewrite_tac [] >>
      disch_then (SUBST1_TAC o SYM) >> `loc_ok (vloc i)` by fs [vloc_ok_def] >> Cases_on `vloc i`
      >- (rename1 `vloc i = LReg r'` >> `MEM r' pool` by fs [loc_ok_def] >>
          `r' <> RAX` by (fs [pool_def] >> rw [] >> fs []) >> asm_simp_tac std_ss [loc_val_def])
      >> rename1 `vloc i = LSlot k'` >> `k' < 16 /\ k' <> k` by (fs [loc_ok_def] >> strip_tac >> fs []) >>
      asm_simp_tac std_ss [loc_val_def, slot_def] >> irule read_write_slot >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC) >> decide_tac)
  >- (rpt strip_tac >> asm_simp_tac std_ss [])
  >> rpt strip_tac >> asm_rewrite_tac [] >> `w2n (z - cx.cx_sp) >= 128` by fs [in_rng_def] >>
  asm_simp_tac std_ss [write_slot_out]
QED

Theorem not8[local]:
  j < 16 /\ ~in_rng a 128 z ==> ~in_rng (a + n2w (8 * j)) 8 z
Proof
  metis_tac [in8]
QED

Theorem vstores_correct:
  !j. j <= 16 ==>
    !ms. vloc_ok vloc /\ x64_ok ms /\ ms.REG RDX = cx.cx_r /\ ms.REG RSP = cx.cx_sp /\ apart cx.cx_r 128 cx.cx_sp 128 /\
         (!i. i < 16 ==> loc_val ms (vloc i) = rv i) /\
         code_at ms.MEM ms.RIP (FLAT (GENLIST (vstore vloc) j)) /\ code_len (FLAT (GENLIST (vstore vloc) j)) <= dimword (:64) /\
         apart ms.RIP (code_len (FLAT (GENLIST (vstore vloc) j))) cx.cx_r 128 ==>
         ?ms'. RTC x64_next ms ms' /\ x64_ok ms' /\ ms'.RIP = ms.RIP + n2w (code_len (FLAT (GENLIST (vstore vloc) j))) /\
               (!i. i < j ==> read_mem64 ms'.MEM (cx.cx_r + n2w (8 * i)) = rv i) /\
               (!r. r <> RAX ==> ms'.REG r = ms.REG r) /\
               (!z. ~in_rng cx.cx_r 128 z ==> ms'.MEM z = ms.MEM z)
Proof
  Induct >- (rw [] >> qexists_tac `ms` >> simp [code_len_def]) >>
  rpt strip_tac >> `j <= 16 /\ j < 16` by decide_tac >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o REWRITE_RULE [flat_snoc, code_at_append]) >>
  qpat_x_assum `code_len _ <= _` (assume_tac o REWRITE_RULE [flat_snoc, code_len_append]) >>
  qpat_x_assum `apart _ (code_len _) _ _` (assume_tac o REWRITE_RULE [flat_snoc, code_len_append]) >>
  rewrite_tac [flat_snoc, code_len_append] >>
  qabbrev_tac `L = code_len (FLAT (GENLIST (vstore vloc) j))` >>
  qpat_x_assum `j <= 16 ==> _` (fn ih => qpat_assum `j <= 16` (fn h => mp_tac (Q.SPEC `ms` (MP ih h)))) >> impl_tac
  >- (asm_rewrite_tac [] >> conj_tac >- decide_tac >> rewrite_tac [apart_def] >> rpt strip_tac >>
      `in_rng ms.RIP (L + code_len (vstore vloc j)) z` by (irule rng_sub0 >> qexists_tac `L` >> asm_rewrite_tac [] >> decide_tac) >>
      metis_tac [apart_in]) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `code_at ms1.MEM (ms.RIP + n2w L) (vstore vloc j)`
    by (irule code_keep >> conj_tac >- decide_tac >> qexists_tac `ms.MEM` >> asm_rewrite_tac [] >>
        rpt strip_tac >> first_x_assum irule >>
        `in_rng ms.RIP (L + code_len (vstore vloc j)) z` by (sub_tac `L` `code_len (vstore vloc j)` >> asm_simp_tac std_ss []) >>
        metis_tac [apart_in]) >>
  `loc_ok (vloc j)` by fs [vloc_ok_def] >>
  `ms1.REG RDX = cx.cx_r /\ ms1.REG RSP = cx.cx_sp` by asm_simp_tac (srw_ss()) [] >>
  `(8 * j) < 2 ** 31` by simp [] >>
  `!z. in_rng cx.cx_sp 128 z ==> ms1.MEM z = ms.MEM z` by metis_tac [apart_in, apart_sym] >>
  Cases_on `vloc j`
  >- (rename1 `vloc j = LReg r` >> `MEM r pool` by fs [loc_ok_def] >>
      `r <> RAX /\ r <> RSP /\ r <> RDX` by (fs [pool_def] >> rw [] >> fs []) >>
      qpat_assum `vloc j = _` (fn eq => qpat_x_assum `code_at ms1.MEM _ (vstore _ _)`
        (strip_assume_tac o SIMP_RULE (std_ss ++ simpLib.type_ssfrag ``:loc``) [vstore_def, code_at_def, eq])) >>
      rr step_stm [`ms` |-> `ms1`, `b` |-> `RDX`, `d` |-> `n2w (8 * j)`, `r` |-> `r`] "ms2" >>
      `ms1.REG r = rv j` by (qpat_x_assum `!i. i < 16 ==> loc_val ms _ = _` (qspec_then `j` mp_tac) >>
                             asm_simp_tac std_ss [loc_val_def]) >>
      `ms2.MEM = write_mem64 ms1.MEM (cx.cx_r + n2w (8 * j)) (rv j)` by asm_simp_tac std_ss [imm31] >>
      qpat_x_assum `ms2.MEM = write_mem64 _ (ms1.REG RDX + _) _` kall_tac >>
      qexists_tac `ms2` >> rpt conj_tac
      >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- asm_rewrite_tac []
      >- asm_simp_tac (srw_ss()) [code_len_def, vstore_def, GSYM wordsTheory.word_add_n2w]
      >- (rpt strip_tac >> asm_rewrite_tac [] >> Cases_on `i = j` >- asm_simp_tac std_ss [read_write_same] >>
          `i < j` by decide_tac >> `read_mem64 ms1.MEM (cx.cx_r + n2w (8 * i)) = rv i` by (first_x_assum irule >> asm_rewrite_tac []) >>
          pop_assum (SUBST1_TAC o SYM) >> irule rw_off >> simp [])
      >- (rpt strip_tac >> asm_simp_tac std_ss [])
      >> rpt strip_tac >> asm_rewrite_tac [] >> `~in_rng (cx.cx_r + n2w (8 * j)) 8 z` by metis_tac [not8] >>
      asm_simp_tac std_ss [write_out])
  >> rename1 `vloc j = LSlot k` >> `k < 16` by fs [loc_ok_def] >> `8 * k < 2 ** 31` by simp [] >>
  qpat_assum `vloc j = _` (fn eq => qpat_x_assum `code_at ms1.MEM _ (vstore _ _)`
    (strip_assume_tac o SIMP_RULE (std_ss ++ simpLib.type_ssfrag ``:loc``) [vstore_def, code_at_def, eq])) >>
  rr step_ldm [`ms` |-> `ms1`, `r` |-> `RAX`, `b` |-> `RSP`, `d` |-> `n2w (8 * k)`] "ms2" >>
  `ms2.REG RAX = rv j`
    by (qpat_x_assum `!i. i < 16 ==> loc_val ms _ = _` (qspec_then `j` mp_tac) >>
        asm_simp_tac std_ss [loc_val_def, slot_def, upd, imm31] >> disch_then (SUBST1_TAC o SYM) >>
        irule read_out >> rpt strip_tac >> qpat_x_assum `!z. in_rng cx.cx_sp 128 z ==> _` irule >> metis_tac [in8]) >>
  rr step_stm [`ms` |-> `ms2`, `b` |-> `RDX`, `d` |-> `n2w (8 * j)`, `r` |-> `RAX`] "ms3" >>
  `ms3.MEM = write_mem64 ms1.MEM (cx.cx_r + n2w (8 * j)) (rv j) /\ !r. r <> RAX ==> ms3.REG r = ms1.REG r`
    by asm_simp_tac (srw_ss()) [imm31, upd] >>
  qpat_x_assum `ms3.MEM = write_mem64 ms2.MEM _ _` kall_tac >>
  qexists_tac `ms3` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule rtc_trans >> qexists_tac `ms2` >> asm_rewrite_tac [])
  >- asm_rewrite_tac []
  >- asm_simp_tac (srw_ss()) [code_len_def, vstore_def, GSYM wordsTheory.word_add_n2w]
  >- (rpt strip_tac >> asm_rewrite_tac [] >> Cases_on `i = j` >- asm_simp_tac std_ss [read_write_same] >>
      `i < j` by decide_tac >> `read_mem64 ms1.MEM (cx.cx_r + n2w (8 * i)) = rv i` by (first_x_assum irule >> asm_rewrite_tac []) >>
      pop_assum (SUBST1_TAC o SYM) >> irule rw_off >> simp [])
  >- (rpt strip_tac >> asm_simp_tac std_ss [])
  >> rpt strip_tac >> asm_rewrite_tac [] >> `~in_rng (cx.cx_r + n2w (8 * j)) 8 z` by metis_tac [not8] >>
  asm_simp_tac std_ss [write_out]
QED

(* ---- The layout, as the proofs use it ---- *)

Theorem apart_shrink:
  apart a n b m /\ (!z. in_rng b' m' z ==> in_rng b m z) ==> apart a n b' m'
Proof
  rw [apart_def] >> metis_tac []
QED

Theorem sp_in:
  in_rng cx.cx_sp k z /\ k <= 240 ==> in_rng (stk cx) 248 z
Proof
  strip_tac >> sub_tac `8` `240` >> rewrite_tac [GSYM (CONJUNCT2 (CONJUNCT2 sp_stk))] >> simp [] >>
  irule rng_sub0 >> qexists_tac `k` >> asm_rewrite_tac []
QED

Theorem lay_sp:
  lay_ok cx p base len /\ k <= 240 ==>
  apart cx.cx_k 56 cx.cx_sp k /\ apart cx.cx_r 128 cx.cx_sp k /\ apart cx.cx_m p.mem_size cx.cx_sp k /\ apart cx.cx_sp k base len
Proof
  rw [lay_ok_def] >> fs [apart_def] >> metis_tac [sp_in]
QED

Theorem code_in:
  in_rng (at base h) k z /\ h + k <= len /\ len <= dimword (:64) ==> in_rng base len z
Proof
  rewrite_tac [at_def] >> strip_tac >> sub_tac `h` `k` >> asm_rewrite_tac []
QED

(* A read of eight bytes in a range apart from where memory changed. *)
Theorem read_keep:
  (!z. ~in_rng A L z ==> M' z = M z) /\ apart A L B n /\ (!z. in_rng a 8 z ==> in_rng B n z) ==>
  read_mem64 M' a = read_mem64 M a
Proof
  strip_tac >> irule read_out >> metis_tac [apart_in, apart_sym]
QED

Theorem in_off:
  d + 8 <= n /\ n <= dimword (:64) ==> !z. in_rng (a + n2w d) 8 z ==> in_rng a n z
Proof
  rpt strip_tac >> sub_tac `d` `8` >> asm_rewrite_tac []
QED

Theorem in_off0:
  8 <= n ==> !z. in_rng a 8 z ==> in_rng a n z
Proof
  metis_tac [rng_sub0]
QED

Theorem sub_len:
  sub_at bs h xs ==> h + LENGTH xs <= LENGTH bs
Proof
  rw [sub_at_def] >> simp []
QED

(* The code stays where the stack changes. *)
Theorem bytes_sp:
  bytes_at M base bs /\ lay_ok cx p base (LENGTH bs) /\ k <= 240 /\ (!z. ~in_rng cx.cx_sp k z ==> M' z = M z) ==>
  bytes_at M' base bs
Proof
  strip_tac >> `LENGTH bs <= dimword (:64)` by (fs [lay_ok_def] >> simp []) >>
  `apart cx.cx_sp k base (LENGTH bs)` by metis_tac [lay_sp] >>
  irule (Q.INST [`m` |-> `M`] bytes_keep) >> asm_rewrite_tac [] >> metis_tac [apart_in, apart_sym]
QED

(* The frame above the slots, after writes to the slots alone. *)
Theorem above_slots:
  (!z. ~in_rng a 128 z ==> M' z = M z) /\ 128 <= d /\ d + 8 <= dimword (:64) ==>
  read_mem64 M' (a + n2w d) = read_mem64 M (a + n2w d)
Proof
  strip_tac >> irule read_out >> rpt strip_tac >> first_x_assum irule >> qpat_x_assum `in_rng _ _ _` mp_tac >>
  asm_simp_tac std_ss [rng_base, in_rng_def] >> decide_tac
QED

Theorem reload_len:
  LENGTH (enc_all (reload_ins vloc n)) = 23 + code_len (FLAT (GENLIST (vload vloc) 16)) + LENGTH (encode (cmpi n))
Proof
  rewrite_tac [GSYM code_len_enc, reload_ins_def, code_len_append] >> simp_tac std_ss [code_len_def] >>
  CONV_TAC (DEPTH_CONV len_conv) >> decide_tac
QED

(* A read of the control block from memory that differs from M only in the slots, by the lemma in the assumptions. *)
fun rdk a tac = qpat_assum `!a. _ ==> read_mem64 ms3.MEM a = _` (qspec_then a mp_tac) >> impl_tac >- tac >>
                disch_then SUBST1_TAC >> asm_rewrite_tac [];

(* The frame above the slots in ms3.MEM, as in ms.MEM. *)
fun ab d = `read_mem64 ms3.MEM (cx.cx_sp + n2w ^(numSyntax.term_of_int d)) = read_mem64 ms.MEM (cx.cx_sp + n2w ^(numSyntax.term_of_int d))`
             by (irule above_slots >> asm_simp_tac std_ss [] >> simp []);

(* ---- r_pos: the VM's state from the control block, then by the pc to the table or the hand-over ---- *)

Theorem reload_correct:
  x64_ok ms /\ ms.RIP = at base (r_pos n) /\ ms.REG RSP = cx.cx_sp /\ frame cx p ms.MEM /\ cb sc cx p s ms.MEM /\
  vloc_ok vloc /\ bytes_at ms.MEM base bs /\ sub_at bs 0 (shared vloc p n bl) /\ lay_ok cx p base (LENGTH bs) ==>
  ?ms'. RTC x64_next ms ms' /\ x64_rel vloc cx p s ms' /\ ms'.REG RAX = n2w s.pc /\
        ms'.RIP = at base (if s.pc < n then p_jump else p_step) /\ (!z. ~in_rng cx.cx_sp 128 z ==> ms'.MEM z = ms.MEM z)
Proof
  strip_tac >> drule_all bytes_parts >> strip_tac >>
  `b_pos vloc n <= LENGTH bs /\ LENGTH bs < 2 ** 31` by (imp_res_tac sub_len >> fs [shared_len, lay_ok_def]) >>
  `apart cx.cx_k 56 cx.cx_sp 128 /\ apart cx.cx_r 128 cx.cx_sp 128 /\ apart cx.cx_m p.mem_size cx.cx_sp 176 /\
   apart cx.cx_sp 128 base (LENGTH bs)` by metis_tac [lay_sp, EVAL ``128n <= 240``, EVAL ``176n <= 240``] >>
  qpat_assum `parts _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [parts_def]) >>
  qpat_x_assum `code_at _ (at base (r_pos n)) _` (strip_assume_tac o REWRITE_RULE [reload_ins_def, code_at_append]) >>
  `r_pos n + 12 + code_len (FLAT (GENLIST (vload vloc) 16)) + 11 + LENGTH (encode (cmpi n)) + 6 + 5 <= LENGTH bs`
    by (qpat_x_assum `b_pos _ _ <= _` mp_tac >> simp_tac std_ss [b_pos_def, l_pos_def, s_pos_def, reload_len] >> decide_tac) >>
  qabbrev_tac `V = code_len (FLAT (GENLIST (vload vloc) 16))` >>
  qabbrev_tac `C = LENGTH (encode (cmpi n))` >>
  qpat_x_assum `code_at _ (at base (r_pos n)) [_; _]` (strip_assume_tac o cnorm) >>
  qpat_x_assum `code_at _ (_ + n2w (code_len [_; _])) _`
    (assume_tac o SIMP_RULE std_ss [at_add] o CONV_RULE (DEPTH_CONV len_conv) o REWRITE_RULE [code_len_def]) >>
  rr step_ldm [`ms` |-> `ms`, `r` |-> `RCX`, `b` |-> `RSP`, `d` |-> `128w`] "ms1" >>
  `ms1.REG RCX = cx.cx_k` by (asm_simp_tac (srw_ss()) [upd] >> fs [frame_def]) >>
  rr step_ldm [`ms` |-> `ms1`, `r` |-> `RDX`, `b` |-> `RCX`, `d` |-> `32w`] "ms2" >>
  `ms2.REG RDX = cx.cx_r` by (asm_simp_tac (srw_ss()) [upd] >> fs [cb_def]) >>
  `ms2.RIP = at base (r_pos n + 12)` by (asm_rewrite_tac [] >> simp []) >>
  `ms2.MEM = ms.MEM /\ ms2.REG RSP = cx.cx_sp` by asm_simp_tac (srw_ss()) [upd] >>
  `LENGTH bs <= dimword (:64)` by (rewrite_tac [EVAL ``dimword (:64)``] >> dtac) >>
  mp_tac (Q.SPEC `ms2` (MP (Q.INST [`rv` |-> `s.regs`] (Q.SPEC `16` vloads_correct)) (DECIDE ``16n <= 16``))) >>
  impl_tac
  >- (asm_rewrite_tac [] >> rpt conj_tac
      >- fs [cb_def]
      >- (qunabbrev_tac `V` >> decide_tac)
      >> rewrite_tac [apart_def] >> rpt strip_tac >>
      `in_rng base (LENGTH bs) z`
        by (irule code_in >> conj_tac >- asm_rewrite_tac [] >> qexists_tac `r_pos n + 12` >>
            qexists_tac `code_len (FLAT (GENLIST (vload vloc) 16))` >> asm_rewrite_tac [] >> qunabbrev_tac `V` >> decide_tac) >>
      metis_tac [apart_in, apart_sym]) >>
  disch_then (qx_choose_then `ms3` strip_assume_tac) >>
  qunabbrev_tac `V` >> qunabbrev_tac `C` >>
  `!z. ~in_rng cx.cx_sp 128 z ==> ms3.MEM z = ms.MEM z` by metis_tac [] >>
  `bytes_at ms3.MEM base bs` by (match_mp_tac (Q.INST [`M` |-> `ms.MEM`, `k` |-> `128`] bytes_sp) >> asm_simp_tac std_ss []) >>
  `parts vloc p n bl ms3.MEM base` by metis_tac [bytes_parts] >>
  qpat_assum `parts _ _ _ _ ms3.MEM _` (strip_assume_tac o REWRITE_RULE [parts_def, reload_ins_def, code_at_append]) >>
  qpat_x_assum `code_at ms3.MEM _ [ldm zR10 RCX 8w; _; _; _]`
    (strip_assume_tac o cnorm o SIMP_RULE std_ss [at_add] o CONV_RULE (DEPTH_CONV len_conv) o REWRITE_RULE [code_len_append, code_len_def]) >>
  qpat_x_assum `bytes_at ms3.MEM _ (jcc Z_NB _)`
    (assume_tac o SIMP_RULE std_ss [at_add] o CONV_RULE (DEPTH_CONV len_conv) o REWRITE_RULE [GSYM code_len_enc, code_len_append, code_len_def]) >>
  qabbrev_tac `V = code_len (FLAT (GENLIST (vload vloc) 16))` >>
  qabbrev_tac `C = LENGTH (encode (cmpi n))` >>
  `ms3.RIP = at base (r_pos n + (12 + V))` by (asm_rewrite_tac [at_add] >> simp []) >>
  `ms3.REG RCX = cx.cx_k /\ ms3.REG RSP = cx.cx_sp /\ ms3.REG RDX = cx.cx_r` by (asm_simp_tac (srw_ss()) [pool_def, upd] >> fs [frame_def]) >>
  `n < 2 ** 31 /\ r_pos n + (12 + V) + 11 + C + 6 + 5 = s_pos vloc n /\ s_pos vloc n < 2 ** 31`
    by (qpat_x_assum `r_pos n + 12 + V + 11 + C + 6 + 5 <= LENGTH bs` mp_tac >> qpat_x_assum `LENGTH bs < _` mp_tac >>
        qunabbrev_tac `V` >> qunabbrev_tac `C` >> simp_tac std_ss [s_pos_def, reload_len, r_pos_def, t_pos_def, fixed_lens, p_jump_def] >>
        decide_tac) >>
  qpat_x_assum `bytes_at ms3.MEM _ (jcc Z_NB _)` mp_tac >> qpat_x_assum `bytes_at ms3.MEM _ (encode (cmpi n))` mp_tac >>
  ASM_REWRITE_TAC [arithmeticTheory.ADD_ASSOC] >> rpt strip_tac >>
  rr step_ldm [`ms` |-> `ms3`, `r` |-> `zR10`, `b` |-> `RCX`, `d` |-> `8w`] "ms4" >>
  rr step_ldm [`ms` |-> `ms4`, `r` |-> `zR11`, `b` |-> `RCX`, `d` |-> `40w`] "ms5" >>
  rr step_ldm [`ms` |-> `ms5`, `r` |-> `RAX`, `b` |-> `RCX`, `d` |-> `0w`] "ms6" >>
  `ms6.RIP = at base (r_pos n + 12 + V + 4 + 4 + 3)` by (asm_rewrite_tac [] >> simp []) >>
  qpat_x_assum `bytes_at ms3.MEM _ (encode (cmpi n))` (assume_tac o REWRITE_RULE [cmpi_def]) >>
  inst_mp step_cmpi [`ms` |-> `ms6`, `k` |-> `n2w n`] >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  name_tac ``ms7 : x64_state`` >>
  `ms7.RIP = at base (r_pos n + 12 + V + 4 + 4 + 3 + C)` by (qunabbrev_tac `C` >> asm_rewrite_tac [cmpi_def]) >>
  `!a. (!z. in_rng a 8 z ==> in_rng cx.cx_k 56 z) ==> read_mem64 ms3.MEM a = read_mem64 ms.MEM a`
    by (rpt strip_tac >> `apart cx.cx_sp 128 cx.cx_k 56` by metis_tac [apart_sym] >> metis_tac [read_keep]) >>
  qpat_assum `cb _ _ _ _ ms.MEM` (strip_assume_tac o REWRITE_RULE [cb_def]) >>
  `read_mem64 ms3.MEM cx.cx_k = n2w s.pc` by rdk `cx.cx_k` (simp [in_rng_def]) >>
  `read_mem64 ms3.MEM (cx.cx_k + 8w) = n2w s.fuel` by rdk `cx.cx_k + 8w` (rpt strip_tac >> sub_tac `8` `8` >> simp []) >>
  `read_mem64 ms3.MEM (cx.cx_k + 40w) = cx.cx_m` by rdk `cx.cx_k + 40w` (rpt strip_tac >> sub_tac `40` `8` >> simp []) >>
  `ms7.REG RAX = n2w s.pc /\ ms7.REG zR10 = n2w s.fuel /\ ms7.REG zR11 = cx.cx_m /\ ms7.REG RSP = cx.cx_sp /\
   ms7.MEM = ms3.MEM` by asm_simp_tac (srw_ss()) [upd] >>
  `ms6.REG RAX = n2w s.pc`
    by (qpat_assum `ms7.REG = _` (fn th => qpat_assum `ms7.REG RAX = _` (fn t2 => ACCEPT_TAC (REWRITE_RULE [th] t2)))) >>
  `ms7.EFLAGS Z_CF = SOME (s.pc < n)`
    by (qpat_assum `ms7.EFLAGS = _` SUBST1_TAC >> qpat_assum `fl Z_CF = _` SUBST1_TAC >>
        qpat_assum `ms6.REG RAX = n2w _` SUBST1_TAC >> imp_res_tac imm31 >> asm_rewrite_tac [wordsTheory.word_lo_n2w] >>
        `n < dimword (:64)` by (rewrite_tac [EVAL ``dimword (:64)``] >> dtac) >> asm_simp_tac std_ss [arithmeticTheory.LESS_MOD]) >>
  rr step_jae [`ms` |-> `ms7`, `b` |-> `s.pc < n`, `d` |-> `rel (s_pos vloc n - 5) p_step`] "ms8" >>
  `r_pos n + 12 + V + 4 + 4 + 3 + C + 6 = s_pos vloc n - 5` by decide_tac >>
  `!r. MEM r pool ==> ms7.REG r = ms3.REG r` by (rw [pool_def] >> asm_simp_tac (srw_ss()) [upd]) >>
  qpat_x_assum `ms7.REG = _` kall_tac >> qpat_x_assum `ms6.REG = _` kall_tac >> qpat_x_assum `ms5.REG = _` kall_tac >>
  qpat_x_assum `ms4.REG = _` kall_tac >>
  `!ms'. ms'.REG = ms7.REG /\ ms'.MEM = ms3.MEM /\ x64_ok ms' ==> x64_rel vloc cx p s ms'`
    by (rpt strip_tac >> asm_rewrite_tac [x64_rel_def, x64_st_def, x64_mem_def, frame_len_def] >> rpt conj_tac
        >- (match_mp_tac (Q.INST [`ms` |-> `ms3`] regs_kept) >> asm_rewrite_tac [x64_regs_def])
        >- fs [lay_ok_def]
        >- (rpt strip_tac >> `ms3.MEM (cx.cx_m + n2w k) = ms.MEM (cx.cx_m + n2w k)` suffices_by asm_simp_tac std_ss [] >>
            first_x_assum irule >> `in_rng cx.cx_m p.mem_size (cx.cx_m + n2w k)` by (irule in_rng_at >> fs [lay_ok_def]) >>
            `~in_rng cx.cx_sp 176 (cx.cx_m + n2w k)` by metis_tac [apart_in] >> fs [in_rng_def])
        >- fs [lay_ok_def]
        >- (qpat_assum `frame _ _ ms.MEM` (strip_assume_tac o REWRITE_RULE [frame_def]) >> ab 128 >> asm_rewrite_tac [])
        >- (qpat_assum `frame _ _ ms.MEM` (strip_assume_tac o REWRITE_RULE [frame_def]) >> ab 136 >> asm_rewrite_tac [])
        >> rpt strip_tac >> qpat_assum `frame _ _ ms.MEM` (strip_assume_tac o REWRITE_RULE [frame_def]) >>
        qpat_x_assum `!wd. read_mem64 ms.MEM _ = _` (qspec_then `wd` (SUBST1_TAC o SYM)) >>
        irule above_slots >> asm_simp_tac std_ss [] >> Cases_on `wd` >> simp [lim_off_def]) >>
  Cases_on `s.pc < n`
  >- (`ms8.RIP = at base (s_pos vloc n - 5)` by (qpat_x_assum `ms8.RIP = _` mp_tac >> asm_rewrite_tac []) >>
      inst_mp goto_at_correct [`ms` |-> `ms8`, `h` |-> `s_pos vloc n - 5`, `t` |-> `p_jump`] >>
      impl_tac >- (rpt conj_tac >> TRY (asm_rewrite_tac [] >> NO_TAC) >> TRY (simp [p_jump_def] >> NO_TAC) >> dtac) >>
      strip_tac >> name_tac ``ms9 : x64_state`` >> qexists_tac `ms9` >> rpt conj_tac
      >- chain_tac rtc_trans []
      >- (first_x_assum irule >> asm_rewrite_tac [])
      >- asm_rewrite_tac []
      >- asm_rewrite_tac []
      >> asm_rewrite_tac []) >>
  `ms8.RIP = at base p_step`
    by (qpat_x_assum `ms8.RIP = _` mp_tac >> asm_rewrite_tac [] >> disch_then SUBST1_TAC >> irule at_rel >>
        simp [p_step_def] >> dtac) >>
  qexists_tac `ms8` >> rpt conj_tac
  >- chain_tac rtc_trans []
  >- (first_x_assum irule >> asm_rewrite_tac [])
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >> asm_rewrite_tac []
QED

(* ---- p_jump: through the table to the block of the pc ---- *)

Theorem table_jump:
  x64_ok ms /\ ms.RIP = at base p_jump /\ ms.REG RAX = n2w s.pc /\ s.pc < n /\ parts vloc p n bl ms.MEM base /\
  b_pos vloc n < 2 ** 31 /\ bl s.pc < 2 ** 31 ==>
  ?ms'. RTC x64_next ms ms' /\ x64_same ms ms' /\ ms'.RIP = at base (bl s.pc)
Proof
  rewrite_tac [parts_def] >> strip_tac >>
  qpat_x_assum `code_at _ (at base p_jump) _` (strip_assume_tac o cnorm o REWRITE_RULE [jump_ins_def]) >>
  rr step_lea_rip [`ms` |-> `ms`, `d` |-> `6w`] "ms1" >>
  rr step_lea_idx [`ms` |-> `ms1`] "ms2" >>
  rr step_jmp_rax [`ms` |-> `ms2`] "ms3" >>
  `ms3.RIP = at base (t_pos + 8 * s.pc)`
    by (asm_simp_tac (srw_ss()) [upd, at_def, t_pos_def, p_jump_def, fixed_lens, wordsTheory.word_mul_n2w,
                                 wordsTheory.word_add_n2w] >> simp [GSYM wordsTheory.word_add_n2w]) >>
  `t_pos + 8 * s.pc + 5 < 2 ** 31`
    by (qpat_x_assum `b_pos _ _ < _` mp_tac >> simp_tac std_ss [b_pos_def, l_pos_def, s_pos_def, r_pos_def] >> decide_tac) >>
  `bytes_at ms3.MEM ms3.RIP (goto_at (t_pos + 8 * s.pc) (bl s.pc))`
    by (qpat_x_assum `!i. i < n ==> _` (qspec_then `s.pc` mp_tac) >> asm_simp_tac std_ss [entry_def, bytes_at_append]) >>
  inst_mp goto_at_correct [`ms` |-> `ms3`, `h` |-> `t_pos + 8 * s.pc`, `t` |-> `bl s.pc`] >>
  impl_tac >- asm_rewrite_tac [] >> strip_tac >> name_tac ``ms4 : x64_state`` >>
  qexists_tac `ms4` >> rpt conj_tac
  >- chain_tac rtc_trans []
  >- (rw [x64_same_def] >> asm_simp_tac (srw_ss()) [upd])
  >> asm_rewrite_tac []
QED

Theorem above_rng:
  (!z. ~in_rng a L z ==> M' z = M z) /\ L <= d /\ d + 8 <= dimword (:64) ==>
  read_mem64 M' (a + n2w d) = read_mem64 M (a + n2w d)
Proof
  strip_tac >> irule read_out >> rpt strip_tac >> first_x_assum irule >> qpat_x_assum `in_rng _ _ _` mp_tac >>
  asm_simp_tac std_ss [rng_base, in_rng_def] >> decide_tac
QED

(* The pc and the fuel into the control block. *)
Theorem two_writes:
  read_mem64 (write_mem64 (write_mem64 M a v0) (a + 8w) v1) a = v0 /\
  read_mem64 (write_mem64 (write_mem64 M a v0) (a + 8w) v1) (a + 8w) = v1 /\
  !z. ~in_rng a 16 z ==> write_mem64 (write_mem64 M a v0) (a + 8w) v1 z = M z
Proof
  `!z. in_rng a 8 z ==> ~in_rng (a + 8w) 8 z`
    by (rpt strip_tac >> `in_rng (a + n2w 8) 8 z <=> 8 <= w2n (z - a) /\ w2n (z - a) < 8 + 8` by (irule rng_base >> simp []) >>
        fs [in_rng_def]) >>
  rpt conj_tac
  >- (`read_mem64 (write_mem64 (write_mem64 M a v0) (a + 8w) v1) a = read_mem64 (write_mem64 M a v0) a`
        by (irule read_out >> metis_tac [write_out]) >>
      asm_rewrite_tac [read_write_same])
  >- rewrite_tac [read_write_same]
  >> rpt strip_tac >> `~in_rng a 8 z /\ ~in_rng (a + 8w) 8 z` suffices_by metis_tac [write_out] >>
  conj_tac >- metis_tac [rng_sub0, DECIDE ``8n <= 16``] >>
  strip_tac >> qpat_x_assum `~in_rng a 16 z` mp_tac >> rewrite_tac [] >> sub_tac `8` `8` >> asm_rewrite_tac [] >> simp []
QED

Theorem bytes_apart:
  bytes_at M base bs /\ LENGTH bs <= dimword (:64) /\ apart A L base (LENGTH bs) /\ (!z. ~in_rng A L z ==> M' z = M z) ==>
  bytes_at M' base bs
Proof
  strip_tac >> irule (Q.INST [`m` |-> `M`] bytes_keep) >> asm_rewrite_tac [] >> metis_tac [apart_in, apart_sym]
QED

Theorem write_rng:
  8 <= L ==> !z. ~in_rng a L z ==> write_mem64 M a v z = M z
Proof
  rpt strip_tac >> irule write_out >> metis_tac [rng_sub0]
QED

(* ---- The hand-over: the state into the control block, the call of vm_step, and back to the status ---- *)

(* At the status: the control block holds s, the memory keeps what it must, and the frame is in place. *)
Definition at_status_def:
  at_status sc cx p base bs Inv sav ret s ms <=>
    cb sc cx p s ms.MEM /\ keep cx base bs Inv sav ret ms.MEM /\ frame cx p ms.MEM /\ x64_ok ms /\ ms.RIP = at base p_status /\
    ms.REG RSP = cx.cx_sp
End

Theorem rel_frame:
  x64_rel vloc cx p s ms ==> frame cx p ms.MEM
Proof
  rw [x64_rel_def, x64_st_def, frame_def]
QED

(* What the stack and the code keep, from memory that is the same there. *)
Theorem keep_frame:
  keep cx base bs Inv sav ret M /\ frame cx p M /\ lay_ok cx p base (LENGTH bs) /\ Inv M' /\
  (!z. in_rng cx.cx_sp 240 z \/ in_rng base (LENGTH bs) z ==> M' z = M z) ==>
  keep cx base bs Inv sav ret M' /\ frame cx p M'
Proof
  rewrite_tac [keep_def, frame_def] >> strip_tac >>
  `LENGTH bs <= dimword (:64)` by (fs [lay_ok_def] >> simp []) >>
  `!d. d + 8 <= 240 ==> read_mem64 M' (cx.cx_sp + n2w d) = read_mem64 M (cx.cx_sp + n2w d)`
    by (rpt strip_tac >> irule read_out >> rpt strip_tac >> first_x_assum irule >> disj1_tac >>
        sub_tac `d` `8` >> asm_simp_tac std_ss [] >> simp []) >>
  rpt conj_tac
  >- (irule (Q.INST [`m` |-> `M`] bytes_keep) >> asm_rewrite_tac [] >> metis_tac [])
  >- asm_rewrite_tac []
  >- (rpt strip_tac >> `224 - 8 * j + 8 <= 240` by decide_tac >> metis_tac [])
  >- (qpat_assum `!d. d + 8 <= 240 ==> _` (qspec_then `232` mp_tac) >> simp [])
  >- (qpat_assum `!d. d + 8 <= 240 ==> _` (qspec_then `128` mp_tac) >> simp [])
  >- (qpat_assum `!d. d + 8 <= 240 ==> _` (qspec_then `136` mp_tac) >> simp [])
  >> strip_tac >> `lim_off wd + 8 <= 240` by (Cases_on `wd` >> simp [lim_off_def]) >> metis_tac []
QED

Theorem step_len:
  LENGTH (enc_all (step_ins vloc)) = 32 + code_len (FLAT (GENLIST (vstore vloc) 16))
Proof
  rewrite_tac [GSYM code_len_enc, step_ins_def, code_len_append] >> simp_tac std_ss [code_len_def] >>
  CONV_TAC (DEPTH_CONV len_conv) >> decide_tac
QED

(* The instructions' bytes in any memory that holds the code. *)
fun code_for m = qpat_assum `!M. bytes_at M base bs ==> _` (fn th => qpat_assum `bytes_at ^m base bs` (strip_assume_tac o MATCH_MP th));

(* A state's memory as an abbreviation, out of the way of the rewrites that find an instruction's bytes, and back. *)
fun hide_mem m = qpat_x_assum `(^m).MEM = _` (assume_tac o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]);
val unhide = RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]);

fun ctl_rd d = qpat_assum `!d. 16 <= d /\ _ ==> _` (fn th => rewrite_tac [SIMP_RULE arith_ss [] (Q.SPEC d th)]) >>
               qpat_assum `ctl _ _ ms.MEM` (strip_assume_tac o REWRITE_RULE [ctl_def]) >> asm_rewrite_tac [];

(* From p_step: the pc and the fuel into the control block, the registers into their places in it, then to the call. *)
Theorem flush_correct:
  hand vloc cx p base s ms /\ s.pc < dimword (:64) /\ sc Running = 0w /\ ctl cx p ms.MEM /\
  keep cx base bs Inv sav ret ms.MEM /\ lay_ok cx p base (LENGTH bs) /\ inv_ok cx p Inv /\ sub_at bs 0 (shared vloc p n bl) ==>
  ?ms'. RTC x64_next ms ms' /\ x64_ok ms' /\ cb sc cx p s ms'.MEM /\ keep cx base bs Inv sav ret ms'.MEM /\
        frame cx p ms'.MEM /\ ms'.RIP = at base (l_pos vloc n - 7) /\ ms'.REG RSP = cx.cx_sp /\
        ms'.REG RDI = cx.cx_k /\ ms'.REG RAX = cx.cx_stp /\ bytes_at ms'.MEM ms'.RIP (encode (Zcall (Zrm (Zr RAX))))
Proof
  rewrite_tac [hand_def] >> strip_tac >> `bytes_at ms.MEM base bs` by fs [keep_def] >>
  drule_all bytes_parts >> strip_tac >>
  `b_pos vloc n <= LENGTH bs /\ LENGTH bs < 2 ** 31` by (imp_res_tac sub_len >> fs [shared_len, lay_ok_def]) >>
  `LENGTH bs <= dimword (:64)` by (rewrite_tac [EVAL ``dimword (:64)``] >> dtac) >>
  `frame cx p ms.MEM /\ vloc_ok vloc /\ x64_regs vloc s ms /\ ms.REG RSP = cx.cx_sp /\ x64_ok ms /\ ms.REG zR10 = n2w s.fuel /\
   s.fuel < dimword (:64) /\ x64_mem p s ms /\ ms.REG zR11 = cx.cx_m`
    by (imp_res_tac rel_frame >> fs [x64_rel_def, x64_st_def]) >>
  `apart cx.cx_k 56 cx.cx_sp 240 /\ apart cx.cx_r 128 cx.cx_sp 240 /\ apart cx.cx_m p.mem_size cx.cx_sp 240 /\
   apart cx.cx_sp 240 base (LENGTH bs)` by metis_tac [lay_sp, EVAL ``240n <= 240``] >>
  qpat_assum `parts _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [parts_def]) >>
  qpat_x_assum `code_at _ (at base (s_pos vloc n)) _` (strip_assume_tac o REWRITE_RULE [step_ins_def, code_at_append]) >>
  `s_pos vloc n + 19 + code_len (FLAT (GENLIST (vstore vloc) 16)) + 13 + 5 = l_pos vloc n /\ l_pos vloc n < 2 ** 31`
    by (qpat_x_assum `b_pos _ _ <= _` mp_tac >> qpat_x_assum `LENGTH bs < _` mp_tac >>
        simp_tac std_ss [b_pos_def, l_pos_def, step_len, fixed_lens] >> decide_tac) >>
  qabbrev_tac `SW = code_len (FLAT (GENLIST (vstore vloc) 16))` >>
  qpat_x_assum `code_at _ (at base (s_pos vloc n)) [_; _; _; _]` (strip_assume_tac o cnorm) >>
  qpat_x_assum `code_at _ (_ + n2w (code_len [_; _; _; _])) _`
    (assume_tac o SIMP_RULE std_ss [at_add] o CONV_RULE (DEPTH_CONV len_conv) o REWRITE_RULE [code_len_def]) >>
  qpat_x_assum `code_at _ (_ + n2w (code_len (_ ++ _))) _`
    (strip_assume_tac o cnorm o SIMP_RULE std_ss [at_add] o CONV_RULE (DEPTH_CONV len_conv) o REWRITE_RULE [code_len_append, code_len_def]) >>
  inst_mp goto_at_correct [`ms` |-> `ms`, `h` |-> `p_step`, `t` |-> `s_pos vloc n`] >>
  impl_tac >- (rpt conj_tac >> TRY (asm_rewrite_tac [] >> NO_TAC) >> TRY (simp [p_step_def] >> NO_TAC) >> dtac) >>
  strip_tac >> name_tac ``ms1 : x64_state`` >>
  `!M. bytes_at M base bs ==>
     bytes_at M (at base (s_pos vloc n)) (encode (ldm RCX RSP 128w)) /\
     bytes_at M (at base (s_pos vloc n + 8)) (encode (stm RCX 0w RAX)) /\
     bytes_at M (at base (s_pos vloc n + 8 + 3)) (encode (stm RCX 8w zR10)) /\
     bytes_at M (at base (s_pos vloc n + 8 + 3 + 4)) (encode (ldm RDX RCX 32w)) /\
     code_at M (at base (s_pos vloc n + 19)) (FLAT (GENLIST (vstore vloc) 16)) /\
     bytes_at M (at base (s_pos vloc n + (19 + SW))) (encode (Zmov (Z_ALWAYS,Z64,Zr_rm (RDI,Zr RCX)))) /\
     bytes_at M (at base (s_pos vloc n + (19 + SW) + 3)) (encode (ldm RAX RSP 136w)) /\
     bytes_at M (at base (s_pos vloc n + (19 + SW) + 3 + 8)) (encode (Zcall (Zrm (Zr RAX)))) /\
     bytes_at M (at base (l_pos vloc n - 5)) (goto_at (l_pos vloc n - 5) p_status)`
    by (gen_tac >> strip_tac >> `parts vloc p n bl M base` by metis_tac [bytes_parts] >>
        pop_assum (strip_assume_tac o REWRITE_RULE [parts_def, step_ins_def, code_at_append]) >>
        qpat_x_assum `code_at _ (at base (s_pos vloc n)) [_; _; _; _]` (strip_assume_tac o cnorm) >>
        qpat_x_assum `code_at _ (_ + n2w (code_len [_; _; _; _])) _`
          (assume_tac o SIMP_RULE std_ss [at_add] o CONV_RULE (DEPTH_CONV len_conv) o REWRITE_RULE [code_len_def]) >>
        qpat_x_assum `code_at _ (_ + n2w (code_len (_ ++ _))) _`
          (strip_assume_tac o cnorm o SIMP_RULE std_ss [at_add] o CONV_RULE (DEPTH_CONV len_conv) o REWRITE_RULE [code_len_append, code_len_def]) >>
        qunabbrev_tac `SW` >> asm_rewrite_tac []) >>
  rr step_ldm [`ms` |-> `ms1`, `r` |-> `RCX`, `b` |-> `RSP`, `d` |-> `128w`] "ms2" >>
  `ms2.REG RCX = cx.cx_k` by (asm_simp_tac (srw_ss()) [upd] >> fs [frame_def]) >>
  rr step_stm [`ms` |-> `ms2`, `b` |-> `RCX`, `d` |-> `0w`, `r` |-> `RAX`] "ms3" >> hide_mem ``ms3 : x64_state`` >>
  `bytes_at ms3.MEM base bs`
    by (irule (Q.INST [`M` |-> `ms.MEM`, `A` |-> `cx.cx_k`, `L` |-> `56`] bytes_apart) >> asm_rewrite_tac [] >>
        unhide >> fs [lay_ok_def] >> asm_simp_tac (srw_ss()) [upd] >> metis_tac [write_rng, DECIDE ``8n <= 56``]) >>
  code_for ``ms3.MEM`` >>
  rr step_stm [`ms` |-> `ms3`, `b` |-> `RCX`, `d` |-> `8w`, `r` |-> `zR10`] "ms4" >> hide_mem ``ms4 : x64_state`` >>
  `ms4.MEM = write_mem64 (write_mem64 ms.MEM cx.cx_k (n2w s.pc)) (cx.cx_k + 8w) (n2w s.fuel)`
    by (unhide >> asm_simp_tac (srw_ss()) [upd] >> fs [frame_def]) >>
  `!z. ~in_rng cx.cx_k 16 z ==> ms4.MEM z = ms.MEM z` by metis_tac [two_writes] >>
  `read_mem64 ms4.MEM cx.cx_k = n2w s.pc /\ read_mem64 ms4.MEM (cx.cx_k + 8w) = n2w s.fuel` by metis_tac [two_writes] >>
  hide_mem ``ms4 : x64_state`` >>
  `bytes_at ms4.MEM base bs`
    by (irule (Q.INST [`M` |-> `ms.MEM`, `A` |-> `cx.cx_k`, `L` |-> `56`] bytes_apart) >> asm_rewrite_tac [] >>
        fs [lay_ok_def] >> metis_tac [rng_sub0, DECIDE ``16n <= 56``]) >>
  code_for ``ms4.MEM`` >>
  rr step_ldm [`ms` |-> `ms4`, `r` |-> `RDX`, `b` |-> `RCX`, `d` |-> `32w`] "ms5" >>
  `ms5.REG RDX = cx.cx_r`
    by (`read_mem64 ms4.MEM (cx.cx_k + n2w 32) = read_mem64 ms.MEM (cx.cx_k + n2w 32)`
          by (irule (Q.INST [`L` |-> `16`] above_rng) >> asm_simp_tac std_ss [] >> simp []) >>
        asm_simp_tac (srw_ss()) [upd] >> fs [ctl_def, frame_def]) >>
  `ms5.RIP = at base (s_pos vloc n + 19) /\ ms5.REG RSP = cx.cx_sp /\ ms5.MEM = ms4.MEM` by (asm_simp_tac (srw_ss()) [upd] >> simp []) >>
  `x64_regs vloc s ms5`
    by (match_mp_tac (Q.INST [`ms` |-> `ms`] regs_kept) >> asm_rewrite_tac [] >> rpt conj_tac
        >- (rw [pool_def] >> asm_simp_tac (srw_ss()) [upd])
        >> rpt strip_tac >> first_x_assum irule >> metis_tac [apart_in, rng_sub0, DECIDE ``16n <= 56``, DECIDE ``128n <= 240``]) >>
  `l_pos vloc n <= LENGTH bs` by (qpat_assum `b_pos _ _ <= _` mp_tac >> simp_tac std_ss [b_pos_def] >> decide_tac) >>
  `apart cx.cx_r 128 cx.cx_sp 128 /\ apart cx.cx_r 128 base (LENGTH bs)`
    by (conj_tac >- metis_tac [lay_sp, EVAL ``128n <= 240``] >> fs [lay_ok_def]) >>
  mp_tac (Q.SPEC `ms5` (MP (Q.INST [`rv` |-> `s.regs`] (Q.SPEC `16` vstores_correct)) (DECIDE ``16n <= 16``))) >>
  impl_tac
  >- (asm_rewrite_tac [] >> rpt conj_tac
      >- fs [x64_regs_def]
      >- (qunabbrev_tac `SW` >> decide_tac)
      >> rewrite_tac [apart_def] >> rpt strip_tac >>
      `in_rng base (LENGTH bs) z`
        by (irule code_in >> conj_tac >- asm_rewrite_tac [] >> qexists_tac `s_pos vloc n + 19` >>
            qexists_tac `code_len (FLAT (GENLIST (vstore vloc) 16))` >> asm_rewrite_tac [] >> qunabbrev_tac `SW` >> decide_tac) >>
      metis_tac [apart_in, apart_sym]) >>
  disch_then (qx_choose_then `ms6` strip_assume_tac) >>
  `!z. ~in_rng cx.cx_k 16 z /\ ~in_rng cx.cx_r 128 z ==> ms6.MEM z = ms.MEM z` by metis_tac [] >>
  `ms6.RIP = at base (s_pos vloc n + (19 + SW))` by (qunabbrev_tac `SW` >> asm_rewrite_tac [at_add] >> simp []) >>
  `bytes_at ms6.MEM base bs`
    by (irule (Q.INST [`M` |-> `ms4.MEM`, `A` |-> `cx.cx_r`, `L` |-> `128`] bytes_apart) >> asm_rewrite_tac [] >> metis_tac []) >>
  code_for ``ms6.MEM`` >>
  `apart cx.cx_k 56 base (LENGTH bs)` by fs [lay_ok_def] >>
  `!z. in_rng cx.cx_sp 240 z \/ in_rng base (LENGTH bs) z ==> ms6.MEM z = ms.MEM z`
    by (rpt strip_tac >> first_x_assum irule >> metis_tac [apart_in, apart_sym, rng_sub0, DECIDE ``16n <= 56``]) >>
  `Inv ms6.MEM`
    by (qpat_assum `inv_ok _ _ _` (irule o REWRITE_RULE [inv_ok_def]) >> qexists_tac `ms.MEM` >> fs [keep_def] >>
        rw [own_def] >> metis_tac []) >>
  `keep cx base bs Inv sav ret ms6.MEM /\ frame cx p ms6.MEM` by metis_tac [keep_frame] >>
  `!d. 16 <= d /\ d + 8 <= 56 ==> read_mem64 ms6.MEM (cx.cx_k + n2w d) = read_mem64 ms.MEM (cx.cx_k + n2w d)`
    by (rpt strip_tac >> irule read_out >> rpt strip_tac >>
        qpat_assum `!z. ~in_rng cx.cx_k 16 z /\ _ ==> ms6.MEM z = ms.MEM z` irule >> conj_tac
        >- (qpat_x_assum `in_rng _ _ _` mp_tac >> `d + 8 <= dimword (:64)` by simp [] >>
            asm_simp_tac std_ss [rng_base, in_rng_def] >> decide_tac)
        >> `in_rng cx.cx_k 56 z` by (sub_tac `d` `8` >> asm_rewrite_tac [] >> simp []) >>
        `apart cx.cx_k 56 cx.cx_r 128` by fs [lay_ok_def] >> metis_tac [apart_in]) >>
  `!z. ~in_rng cx.cx_r 128 z ==> ms6.MEM z = ms4.MEM z` by metis_tac [] >>
  `apart cx.cx_r 128 cx.cx_k 56` by (fs [lay_ok_def] >> metis_tac [apart_sym]) >>
  `!a. (!z. in_rng a 8 z ==> in_rng cx.cx_k 56 z) ==> read_mem64 ms6.MEM a = read_mem64 ms4.MEM a`
    by (rpt strip_tac >> metis_tac [read_keep]) >>
  `read_mem64 ms6.MEM cx.cx_k = n2w s.pc`
    by (qpat_assum `!a. _ ==> read_mem64 ms6.MEM a = _` (qspec_then `cx.cx_k` mp_tac) >> impl_tac >- simp [in_rng_def] >>
        disch_then SUBST1_TAC >> asm_rewrite_tac []) >>
  `read_mem64 ms6.MEM (cx.cx_k + 8w) = n2w s.fuel`
    by (qpat_assum `!a. _ ==> read_mem64 ms6.MEM a = _` (qspec_then `cx.cx_k + 8w` mp_tac) >>
        impl_tac >- (rpt strip_tac >> sub_tac `8` `8` >> asm_rewrite_tac [] >> simp []) >>
        disch_then SUBST1_TAC >> asm_rewrite_tac []) >>
  `cb sc cx p s ms6.MEM`
    by (rewrite_tac [cb_def] >> asm_rewrite_tac [] >> rpt conj_tac
        >- ctl_rd `16`
        >- rw []
        >- ctl_rd `32`
        >- ctl_rd `40`
        >- ctl_rd `48`
        >> rpt strip_tac >> `in_rng cx.cx_m p.mem_size (cx.cx_m + n2w j)` by (irule in_rng_at >> fs [lay_ok_def]) >>
        `ms6.MEM (cx.cx_m + n2w j) = ms.MEM (cx.cx_m + n2w j)`
          by (qpat_assum `!z. ~in_rng cx.cx_k 16 z /\ _ ==> ms6.MEM z = ms.MEM z` irule >>
              `apart cx.cx_k 56 cx.cx_m p.mem_size /\ apart cx.cx_r 128 cx.cx_m p.mem_size` by fs [lay_ok_def] >>
              metis_tac [apart_in, apart_sym, rng_sub0, DECIDE ``16n <= 56``]) >>
        asm_rewrite_tac [] >> fs [x64_mem_def]) >>
  rr step_mov_rr [`ms` |-> `ms6`] "ms7" >>
  rr step_ldm [`ms` |-> `ms7`, `r` |-> `RAX`, `b` |-> `RSP`, `d` |-> `136w`] "ms8" >>
  qexists_tac `ms8` >> `ms8.MEM = ms6.MEM` by asm_rewrite_tac [] >>
  qpat_assum `bytes_at ms6.MEM _ (encode (Zcall _))` mp_tac >> asm_rewrite_tac [] >>
  `s_pos vloc n + (19 + SW) + 3 + 8 = l_pos vloc n - 7` by decide_tac >> asm_rewrite_tac [] >> rpt strip_tac
  >- chain_tac rtc_trans []
  >> asm_simp_tac (srw_ss()) [upd] >> fs [frame_def]
QED

(* The control block in memory that is the same where it is. *)
Theorem cb_keep:
  cb sc cx p s M /\ w2n cx.cx_m + p.mem_size <= dimword (:64) /\
  (!z. in_rng cx.cx_k 56 z \/ in_rng cx.cx_r 128 z \/ in_rng cx.cx_m p.mem_size z ==> M' z = M z) ==> cb sc cx p s M'
Proof
  strip_tac >>
  `!d. d + 8 <= 56 ==> read_mem64 M' (cx.cx_k + n2w d) = read_mem64 M (cx.cx_k + n2w d)`
    by (rpt strip_tac >> irule read_out >> rpt strip_tac >> first_x_assum irule >> disj1_tac >>
        sub_tac `d` `8` >> asm_rewrite_tac [] >> rewrite_tac [EVAL ``dimword (:64)``] >> decide_tac) >>
  `read_mem64 M' cx.cx_k = read_mem64 M cx.cx_k`
    by (irule read_out >> rpt strip_tac >> first_x_assum irule >> disj1_tac >> irule rng_sub0 >> qexists_tac `8` >> simp []) >>
  `!j. j < 16 ==> read_mem64 M' (cx.cx_r + n2w (8 * j)) = read_mem64 M (cx.cx_r + n2w (8 * j))`
    by (rpt strip_tac >> irule read_out >> rpt strip_tac >> first_x_assum irule >> disj2_tac >> disj1_tac >> metis_tac [in8]) >>
  `!j. j < p.mem_size ==> M' (cx.cx_m + n2w j) = M (cx.cx_m + n2w j)`
    by (rpt strip_tac >> first_x_assum irule >> disj2_tac >> disj2_tac >> irule in_rng_at >> decide_tac) >>
  map_every (fn d => qpat_assum `!d. d + 8 <= 56 ==> _` (fn th => assume_tac (SIMP_RULE arith_ss [] (Q.SPEC d th))))
    [`8`, `16`, `24`, `32`, `40`, `48`] >>
  qpat_x_assum `cb _ _ _ _ M` mp_tac >> rewrite_tac [cb_def] >> strip_tac >> asm_rewrite_tac [] >>
  rpt strip_tac >> asm_simp_tac (srw_ss()) []
QED

(* The return address's slot: below the frame, in the stack. *)
Theorem ret_slot[local]:
  in_rng (cx.cx_sp - 8w) 8 z ==> ~in_rng cx.cx_sp 240 z /\ in_rng (stk cx) 240 z
Proof
  once_rewrite_tac [CONJUNCT1 (CONJUNCT2 sp_stk)] >> once_rewrite_tac [CONJUNCT2 (CONJUNCT2 sp_stk)] >>
  `0 + 8 <= dimword (:64) /\ 8 + 240 <= dimword (:64)` by simp [] >> strip_tac >>
  `0 <= w2n (z - stk cx) /\ w2n (z - stk cx) < 0 + 8` by metis_tac [rng_base] >>
  `in_rng (stk cx + n2w 8) 240 z <=> 8 <= w2n (z - stk cx) /\ w2n (z - stk cx) < 8 + 240` by metis_tac [rng_base] >>
  asm_rewrite_tac [in_rng_def] >> decide_tac
QED

(* From p_step to the status, by the call of vm_step: the machine state one step leaves, in the control block. *)
Theorem call_correct:
  hand vloc cx p base s ms /\ s.pc < dimword (:64) /\ sc Running = 0w /\ ctl cx p ms.MEM /\
  keep cx base bs Inv sav ret ms.MEM /\ lay_ok cx p base (LENGTH bs) /\ inv_ok cx p Inv /\ sub_at bs 0 (shared vloc p n bl) /\
  vm_call_ok ext sc fo host cx p base bs Inv ==>
  ?ms'. RTC (sys ext) (ms, w : 'w) (ms', SND (step fo host p s w)) /\
        at_status sc cx p base bs Inv sav ret (FST (step fo host p s w)) ms'
Proof
  strip_tac >> `s.stat = Running` by fs [hand_def] >>
  drule_all flush_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `b_pos vloc n <= LENGTH bs /\ LENGTH bs < 2 ** 31` by (imp_res_tac sub_len >> fs [shared_len, lay_ok_def]) >>
  `LENGTH bs <= dimword (:64)` by (rewrite_tac [EVAL ``dimword (:64)``] >> dtac) >>
  `7 <= l_pos vloc n /\ l_pos vloc n < 2 ** 31`
    by (qpat_x_assum `b_pos _ _ <= _` mp_tac >> qpat_x_assum `LENGTH bs < _` mp_tac >>
        simp_tac std_ss [b_pos_def, l_pos_def, s_pos_def] >> dtac) >>
  qpat_assum `lay_ok _ _ _ _` (strip_assume_tac o REWRITE_RULE [lay_ok_def]) >>
  `bytes_at ms1.MEM base bs` by fs [keep_def] >>
  inst_mp step_call [`ms` |-> `ms1`] >> impl_tac >- asm_rewrite_tac [] >> strip_tac >> name_tac ``ms2 : x64_state`` >>
  `l_pos vloc n - 7 + 2 = l_pos vloc n - 5` by decide_tac >>
  `ms1.RIP + n2w (LENGTH (encode (Zcall (Zrm (Zr RAX))))) = at base (l_pos vloc n - 5)`
    by (CONV_TAC (DEPTH_CONV len_conv) >> asm_rewrite_tac [at_add]) >>
  `ms2.MEM = write_mem64 ms1.MEM (cx.cx_sp - 8w) (at base (l_pos vloc n - 5)) /\ ms2.RIP = cx.cx_stp /\
   ms2.REG RDI = cx.cx_k /\ ms2.REG RSP = cx.cx_sp - 8w` by asm_simp_tac (srw_ss()) [upd] >>
  qpat_x_assum `ms2.MEM = write_mem64 _ (ms1.REG RSP - 8w) _` kall_tac >> qpat_x_assum `ms2.REG = _` kall_tac >>
  qpat_x_assum `ms2.RIP = ms1.REG RAX` kall_tac >>
  `!z. in_rng (cx.cx_sp - 8w) 8 z ==> in_rng (stk cx) 248 z /\ ~in_rng cx.cx_sp 240 z /\ in_rng (stk cx) 240 z`
    by metis_tac [ret_slot, rng_sub0, DECIDE ``240n <= 248``] >>
  `!z. ~in_rng (stk cx) 248 z ==> ms2.MEM z = ms1.MEM z` by (rpt strip_tac >> asm_rewrite_tac [] >> irule write_out >> metis_tac []) >>
  `cb sc cx p s ms2.MEM` by (irule (Q.INST [`M` |-> `ms1.MEM`] cb_keep) >> asm_rewrite_tac [] >> metis_tac [apart_in]) >>
  `Inv ms2.MEM`
    by (qpat_assum `inv_ok _ _ _` (irule o REWRITE_RULE [inv_ok_def]) >> qexists_tac `ms1.MEM` >> conj_tac >- fs [keep_def] >>
        rewrite_tac [own_def] >> rpt strip_tac >> asm_rewrite_tac [] >> irule write_out >> metis_tac []) >>
  qpat_assum `vm_call_ok _ _ _ _ _ _ _ _ _` (mp_tac o Q.SPECL [`ms2`, `s`, `w`] o REWRITE_RULE [vm_call_ok_def]) >>
  impl_tac >- asm_rewrite_tac [] >> disch_then (qx_choose_then `ms3` strip_assume_tac) >>
  `ms3.RIP = at base (l_pos vloc n - 5)` by asm_rewrite_tac [read_write_same] >>
  `!z. in_rng cx.cx_sp 240 z \/ in_rng base (LENGTH bs) z ==> ms3.MEM z = ms1.MEM z`
    by (rpt strip_tac >> `ms3.MEM z = ms2.MEM z` by metis_tac [] >> asm_rewrite_tac [] >> irule write_out >>
        metis_tac [apart_in, apart_sym]) >>
  `keep cx base bs Inv sav ret ms3.MEM /\ frame cx p ms3.MEM`
    by (ex_tac keep_frame [`ms1.MEM`] >> asm_rewrite_tac []) >>
  `bytes_at ms3.MEM base bs` by fs [keep_def] >>
  `bytes_at ms3.MEM (at base (l_pos vloc n - 5)) (goto_at (l_pos vloc n - 5) p_status)`
    by (drule_all bytes_parts >> rw [parts_def]) >>
  inst_mp goto_run [`ms` |-> `ms3`, `h` |-> `l_pos vloc n - 5`, `t` |-> `p_status`, `base` |-> `base`] >>
  impl_tac >- (rpt conj_tac >> TRY (asm_rewrite_tac [] >> NO_TAC) >> TRY (simp [p_status_def] >> NO_TAC) >> dtac) >>
  disch_then (qx_choose_then `ms4` strip_assume_tac) >>
  `x64_ok ms4` by fs [x64_same_def] >>
  qexists_tac `ms4` >> conj_tac
  >- (irule sys_trans >> qexists_tac `(ms2, w)` >> conj_tac >- (irule sys_lift >> chain_tac rtc_trans []) >>
      irule sys_trans >> qexists_tac `(ms3, SND (step fo host p s w))` >> asm_rewrite_tac [] >>
      irule sys_lift >> asm_rewrite_tac [])
  >> rewrite_tac [at_status_def] >> asm_rewrite_tac []
QED

(* ---- In and out ---- *)

Theorem wr_out:
  (!z. ~in_rng A L z ==> M z = M0 z) /\ a = A + n2w d /\ d + 8 <= L /\ L <= dimword (:64) ==>
  !z. ~in_rng A L z ==> write_mem64 M a v z = M0 z
Proof
  rpt strip_tac >> `~in_rng (A + n2w d) 8 z` by metis_tac [in_off] >> metis_tac [write_out]
QED

Theorem sp_sub8:
  8 <= k ==> a + n2w k - 8w = a + n2w (k - 8) : word64
Proof
  strip_tac >> rewrite_tac [GSYM wordsTheory.WORD_ADD_SUB_ASSOC] >> simp [wordsTheory.n2w_sub]
QED

Theorem sp_in232[local]:
  in_rng cx.cx_sp 232 z ==> in_rng (stk cx) 240 z
Proof
  strip_tac >> sub_tac `8` `232` >> rewrite_tac [GSYM (CONJUNCT2 (CONJUNCT2 sp_stk))] >> simp []
QED

(* The entry's and the limits' instructions, each at its place. *)
val cn = cnorm o SIMP_RULE std_ss [enter_ins_def, lims_ins_def, callee_def, MAP, FLAT, APPEND, lim_off_def];
fun cf m = qpat_assum `!M. bytes_at M base bs ==> _` (fn th => qpat_assum `bytes_at ^m base bs` (fn b => strip_assume_tac (cn (MATCH_MP th b))));
fun rrc th insts nm = inst_mp th insts >> impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) [base_ok_def, callee_def]) >>
  strip_tac >> name_tac (mk_var (nm, ``:x64_state``));

(* After a write at cx_sp + d: the memory out of the way, the same outside the 232 bytes below the return address, and the code. *)
fun wk v d =
  hide_mem v >>
  bossLib.sg `!z. ~in_rng cx.cx_sp 232 z ==> (^v).MEM z = ms0.MEM z` >- (
     qpat_x_assum `Abbrev ((^v).MEM = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     ho_match_mp_tac (Q.INST [`d` |-> d] wr_out) >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp [] >> NO_TAC) >>
     asm_simp_tac (srw_ss()) [upd, sp_sub8]) >>
  bossLib.sg `bytes_at (^v).MEM base bs`
  >- (match_mp_tac (Q.INST [`M` |-> `ms0.MEM`, `A` |-> `cx.cx_sp`, `L` |-> `232`] bytes_apart) >> asm_rewrite_tac []) >>
  cf ``(^v).MEM``;

(* After an instruction that leaves memory alone. *)
fun same v =
  bossLib.sg `!z. ~in_rng cx.cx_sp 232 z ==> (^v).MEM z = ms0.MEM z` >- asm_rewrite_tac [];

(* From the entry to the status: the six registers pushed, the frame made, k, the hand-over's address and the limits in it. *)
Theorem enter_correct:
  at_entry sc cx p base bs Inv s ms0 /\ lay_ok cx p base (LENGTH bs) /\ inv_ok cx p Inv /\ sub_at bs 0 (shared vloc p n bl) ==>
  ?ms'. RTC x64_next ms0 ms' /\
        at_status sc cx p base bs Inv (MAP ms0.REG callee) (read_mem64 ms0.MEM (cx.cx_sp + 232w)) s ms'
Proof
  rewrite_tac [at_entry_def] >> strip_tac >>
  `b_pos vloc n <= LENGTH bs /\ LENGTH bs < 2 ** 31` by (imp_res_tac sub_len >> fs [shared_len, lay_ok_def]) >>
  `LENGTH bs <= dimword (:64)` by (rewrite_tac [EVAL ``dimword (:64)``] >> dtac) >>
  `apart cx.cx_k 56 cx.cx_sp 232 /\ apart cx.cx_r 128 cx.cx_sp 232 /\ apart cx.cx_m p.mem_size cx.cx_sp 232 /\
   apart cx.cx_sp 232 base (LENGTH bs)` by metis_tac [lay_sp, DECIDE ``232n <= 240``] >>
  `!M. bytes_at M base bs ==> code_at M (at base 0) enter_ins /\ code_at M (at base 34) (lims_ins p)`
    by (rpt strip_tac >> imp_res_tac bytes_parts >> fs [parts_def]) >>
  `ms0.RIP = at base 0` by simp [at_def] >>
  `!z. ~in_rng cx.cx_sp 232 z ==> ms0.MEM z = ms0.MEM z` by rewrite_tac [] >>
  cf ``ms0.MEM`` >>
  rrc step_push [`ms` |-> `ms0`, `r` |-> `RBX`] "ms1" >> wk ``ms1 : x64_state`` `224` >>
  rrc step_push [`ms` |-> `ms1`, `r` |-> `RBP`] "ms2" >> wk ``ms2 : x64_state`` `216` >>
  rrc step_push [`ms` |-> `ms2`, `r` |-> `zR12`] "ms3" >> wk ``ms3 : x64_state`` `208` >>
  rrc step_push [`ms` |-> `ms3`, `r` |-> `zR13`] "ms4" >> wk ``ms4 : x64_state`` `200` >>
  rrc step_push [`ms` |-> `ms4`, `r` |-> `zR14`] "ms5" >> wk ``ms5 : x64_state`` `192` >>
  rrc step_push [`ms` |-> `ms5`, `r` |-> `zR15`] "ms6" >> wk ``ms6 : x64_state`` `184` >>
  rrc step_lea_sp [`ms` |-> `ms6`, `d` |-> `-184w`] "ms7" >> same ``ms7 : x64_state`` >>
  `ms7.REG RSP = cx.cx_sp` by asm_simp_tac (srw_ss()) [upd] >>
  rrc step_stm [`ms` |-> `ms7`, `b` |-> `RSP`, `d` |-> `128w`, `r` |-> `RDI`] "ms8" >> wk ``ms8 : x64_state`` `128` >>
  rrc step_stm [`ms` |-> `ms8`, `b` |-> `RSP`, `d` |-> `136w`, `r` |-> `RSI`] "ms9" >> wk ``ms9 : x64_state`` `136` >>
  rrc step_mov64 [`ms` |-> `ms9`, `w` |-> `n2w (lim p W8)`] "ms10" >> same ``ms10 : x64_state`` >>
  rrc step_stm [`ms` |-> `ms10`, `b` |-> `RSP`, `d` |-> `144w`, `r` |-> `RAX`] "ms11" >> wk ``ms11 : x64_state`` `144` >>
  rrc step_mov64 [`ms` |-> `ms11`, `w` |-> `n2w (lim p W16)`] "ms12" >> same ``ms12 : x64_state`` >>
  rrc step_stm [`ms` |-> `ms12`, `b` |-> `RSP`, `d` |-> `152w`, `r` |-> `RAX`] "ms13" >> wk ``ms13 : x64_state`` `152` >>
  rrc step_mov64 [`ms` |-> `ms13`, `w` |-> `n2w (lim p W32)`] "ms14" >> same ``ms14 : x64_state`` >>
  rrc step_stm [`ms` |-> `ms14`, `b` |-> `RSP`, `d` |-> `160w`, `r` |-> `RAX`] "ms15" >> wk ``ms15 : x64_state`` `160` >>
  rrc step_mov64 [`ms` |-> `ms15`, `w` |-> `n2w (lim p W64)`] "ms16" >> same ``ms16 : x64_state`` >>
  rrc step_stm [`ms` |-> `ms16`, `b` |-> `RSP`, `d` |-> `168w`, `r` |-> `RAX`] "ms17" >> wk ``ms17 : x64_state`` `168` >>
  qexists_tac `ms17` >> conj_tac >- chain_tac rtc_trans [] >>
  `cb sc cx p s ms17.MEM`
    by (irule (Q.INST [`M` |-> `ms0.MEM`] cb_keep) >> fs [lay_ok_def] >> metis_tac [apart_in, apart_sym]) >>
  `Inv ms17.MEM`
    by (qpat_assum `inv_ok _ _ _` (irule o REWRITE_RULE [inv_ok_def]) >> qexists_tac `ms0.MEM` >> asm_rewrite_tac [own_def] >>
        metis_tac [sp_in232]) >>
  `ms17.RIP = at base p_status /\ ms17.REG RSP = cx.cx_sp` by asm_simp_tac (srw_ss()) [upd, p_status_def] >>
  asm_rewrite_tac [at_status_def, keep_def, frame_def] >> unhide >>
  assume_tac (DECIDE ``!j:num. j < 6 ==> j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5``) >>
  rpt conj_tac >> TRY (Cases_on `wd`) >> rpt strip_tac >> TRY (first_x_assum drule >> strip_tac) >>
  asm_simp_tac (srw_ss()) [upd, read_write_same, rw_off, lim_off_def, callee_def]
QED

(* From l_pos to the caller: the frame dropped, the six registers popped, and the return. *)
Theorem leave_correct:
  keep cx base bs Inv sav ret ms.MEM /\ sub_at bs 0 (shared vloc p n bl) /\ x64_ok ms /\ ms.RIP = at base (l_pos vloc n) /\
  ms.REG RSP = cx.cx_sp ==>
  ?ms'. RTC x64_next ms ms' /\ ms'.MEM = ms.MEM /\ x64_ok ms' /\ ms'.REG RSP = cx.cx_sp + 240w /\ ms'.RIP = ret /\
        !j. j < 6 ==> ms'.REG (EL j callee) = EL j sav
Proof
  rewrite_tac [keep_def] >> strip_tac >> drule_all bytes_parts >> rewrite_tac [parts_def] >> strip_tac >>
  qpat_x_assum `code_at _ (at base (l_pos vloc n)) _`
    (strip_assume_tac o cnorm o SIMP_RULE std_ss [leave_ins_def, callee_def, REVERSE_DEF, MAP, APPEND]) >>
  map_every (fn j => qpat_assum `!j. j < 6 ==> _` (fn th => assume_tac (SIMP_RULE arith_ss [] (Q.SPEC j th))))
    [`0`, `1`, `2`, `3`, `4`, `5`] >>
  rrc step_lea_sp [`ms` |-> `ms`, `d` |-> `184w`] "ms1" >>
  rrc step_pop [`ms` |-> `ms1`, `r` |-> `zR15`] "ms2" >>
  rrc step_pop [`ms` |-> `ms2`, `r` |-> `zR14`] "ms3" >>
  rrc step_pop [`ms` |-> `ms3`, `r` |-> `zR13`] "ms4" >>
  rrc step_pop [`ms` |-> `ms4`, `r` |-> `zR12`] "ms5" >>
  rrc step_pop [`ms` |-> `ms5`, `r` |-> `RBP`] "ms6" >>
  rrc step_pop [`ms` |-> `ms6`, `r` |-> `RBX`] "ms7" >>
  rrc step_ret [`ms` |-> `ms7`] "ms8" >>
  qexists_tac `ms8` >> conj_tac >- chain_tac rtc_trans [] >>
  assume_tac (DECIDE ``!j:num. j < 6 ==> j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5``) >>
  rpt conj_tac >> TRY (rpt strip_tac >> first_x_assum drule >> strip_tac) >> asm_simp_tac (srw_ss()) [upd, callee_def]
QED

(* ---- The layout of the function ---- *)

(* The table's length and the blocks' places the shared code is built with: none when the branches do not reach. *)
Definition xn_def:
  xn gl vloc cov p = if fits gl vloc cov p then p.code_len else 0
End

Definition xbl_def:
  xbl gl vloc cov p = if fits gl vloc cov p then bloc gl vloc cov p else K 0
End

Theorem sub_shared:
  sub_at (x64_bytes gl vloc cov p) 0 (shared vloc p (xn gl vloc cov p) (xbl gl vloc cov p))
Proof
  rw [x64_bytes_def, xn_def, xbl_def, sub_at_def] >> qexistsl_tac [`[]`] >> simp []
QED

Theorem flat_len[local]:
  !n. LENGTH (FLAT (GENLIST f n)) = SUM (GENLIST (\i. LENGTH (f i)) n)
Proof
  Induct >> simp [GENLIST, SNOC_APPEND, FLAT_APPEND, SUM_APPEND]
QED

Theorem blk_len[local]:
  (\i. LENGTH (blk_bytes gl vloc cov p i)) = blen gl vloc cov p
Proof
  rw [FUN_EQ_THM, blk_bytes_def, blen_def] >> metis_tac [xblock_len]
QED

Theorem bytes_len:
  fits gl vloc cov p ==> LENGTH (x64_bytes gl vloc cov p) = bloc gl vloc cov p p.code_len
Proof
  rw [x64_bytes_def, shared_len, flat_len, blk_len, bloc_def]
QED

Theorem sub_block[local]:
  fits gl vloc cov p /\ i < p.code_len ==>
  sub_at (x64_bytes gl vloc cov p) (bloc gl vloc cov p i) (xblock gl vloc (bloc gl vloc cov p) cov p (bloc gl vloc cov p i) i)
Proof
  rw [x64_bytes_def, sub_at_def] >>
  `?rest. FLAT (GENLIST (blk_bytes gl vloc cov p) p.code_len) =
          FLAT (GENLIST (blk_bytes gl vloc cov p) i) ++ blk_bytes gl vloc cov p i ++ rest` by metis_tac [flat_split] >>
  qexistsl_tac [`shared vloc p p.code_len (bloc gl vloc cov p) ++ FLAT (GENLIST (blk_bytes gl vloc cov p) i)`, `rest`] >>
  asm_rewrite_tac [GSYM blk_bytes_def] >> simp [shared_len, flat_len, blk_len, bloc_def]
QED

Theorem sum_mono[local]:
  !n i. i < n ==> SUM (GENLIST f i) + f i <= SUM (GENLIST f n)
Proof
  Induct >> rw [GENLIST, SUM_SNOC] >> Cases_on `i = n` >> fs [] >> `i < n` by decide_tac >> res_tac >> decide_tac
QED

Theorem loc_bounds[local]:
  fits gl vloc cov p /\ i < p.code_len ==>
  b_pos vloc p.code_len <= bloc gl vloc cov p i /\ bloc gl vloc cov p i + blen gl vloc cov p i < 2 ** 31 /\ p.code_len < 2 ** 31
Proof
  strip_tac >> fs [fits_def] >>
  `SUM (GENLIST (blen gl vloc cov p) i) + blen gl vloc cov p i <= SUM (GENLIST (blen gl vloc cov p) p.code_len)` by metis_tac [sum_mono] >>
  `p.code_len <= b_pos vloc p.code_len` by simp [b_pos_def, l_pos_def, s_pos_def, r_pos_def] >>
  fs [bloc_def]
QED

Theorem bpos_small[local]:
  LENGTH (x64_bytes gl vloc cov p) < 2 ** 31 ==>
  b_pos vloc (xn gl vloc cov p) < 2 ** 31 /\ l_pos vloc (xn gl vloc cov p) < 2 ** 31
Proof
  strip_tac >> `b_pos vloc (xn gl vloc cov p) <= LENGTH (x64_bytes gl vloc cov p)` by metis_tac [sub_shared, sub_len, shared_len, arithmeticTheory.ADD_CLAUSES] >>
  `l_pos vloc (xn gl vloc cov p) <= b_pos vloc (xn gl vloc cov p)` by simp [b_pos_def] >> decide_tac
QED

(* lay_sp for the first k bytes of the stack. *)
fun lsp_tac k = qpat_assum `lay_ok _ _ _ _` (fn th =>
  strip_assume_tac (SIMP_RULE arith_ss [] (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] (Q.INST [`k` |-> k] lay_sp)) th)));

(* The code is out of the way of the instance's memory and the slots. *)
Theorem safe:
  lay_ok cx p base (LENGTH bs) ==> code_safe cx p base bs
Proof
  rw [code_safe_def, mine_def] >> `LENGTH bs <= dimword (:64)` by (fs [lay_ok_def] >> simp []) >>
  `in_rng base (LENGTH bs) (base + n2w j)` by (irule in_rng_at >> simp []) >>
  `apart cx.cx_m p.mem_size base (LENGTH bs)` by fs [lay_ok_def] >> lsp_tac `128` >> metis_tac [apart_in, apart_sym]
QED

(* What the blocks write leaves the stack above the slots, the control block and the code. *)
Theorem keep_out:
  keep cx base bs Inv sav ret ms.MEM /\ lay_ok cx p base (LENGTH bs) /\ inv_ok cx p Inv /\ out cx p ms ms' ==>
  keep cx base bs Inv sav ret ms'.MEM
Proof
  rewrite_tac [keep_def] >> strip_tac >>
  `!z. ~in_rng cx.cx_m p.mem_size z /\ ~in_rng cx.cx_sp 128 z ==> ms'.MEM z = ms.MEM z` by fs [out_def, mine_def] >>
  `apart cx.cx_m p.mem_size cx.cx_sp 240` by metis_tac [lay_sp, DECIDE ``240n <= 240``] >>
  `!d. 128 <= d /\ d + 8 <= 240 ==> read_mem64 ms'.MEM (cx.cx_sp + n2w d) = read_mem64 ms.MEM (cx.cx_sp + n2w d)`
    by (rpt strip_tac >> irule read_out >> rpt strip_tac >> first_x_assum irule >> conj_tac
        >- (`in_rng cx.cx_sp 240 z` by (sub_tac `d` `8` >> asm_rewrite_tac [] >> simp []) >> metis_tac [apart_in, apart_sym])
        >> qpat_x_assum `in_rng _ _ _` mp_tac >> `d + 8 <= dimword (:64)` by simp [] >>
        asm_simp_tac std_ss [rng_base, in_rng_def] >> decide_tac) >>
  rpt conj_tac
  >- metis_tac [bytes_out, safe]
  >- (qpat_assum `inv_ok _ _ _` (irule o REWRITE_RULE [inv_ok_def]) >> qexists_tac `ms.MEM` >> asm_rewrite_tac [own_def] >>
      rpt strip_tac >> first_x_assum irule >> metis_tac [sp_in232, rng_sub0, DECIDE ``128n <= 232``])
  >- (rpt strip_tac >> `224 - 8 * j + 8 <= 240 /\ 128 <= 224 - 8 * j` by decide_tac >> metis_tac [])
  >> qpat_assum `!d. 128 <= d /\ _ ==> _` (qspec_then `232` mp_tac) >> simp []
QED

Theorem ctl_out:
  ctl cx p ms.MEM /\ lay_ok cx p base (LENGTH bs) /\ out cx p ms ms' ==> ctl cx p ms'.MEM
Proof
  strip_tac >> `apart cx.cx_k 56 cx.cx_m p.mem_size /\ apart cx.cx_k 56 cx.cx_sp 128`
    by (conj_tac >- fs [lay_ok_def] >> metis_tac [lay_sp, DECIDE ``128n <= 240``]) >>
  `!d. d + 8 <= 56 ==> read_mem64 ms'.MEM (cx.cx_k + n2w d) = read_mem64 ms.MEM (cx.cx_k + n2w d)`
    by (rpt strip_tac >> irule read_out >> rpt strip_tac >> fs [out_def, mine_def] >> first_x_assum irule >>
        `in_rng cx.cx_k 56 z` by (sub_tac `d` `8` >> asm_rewrite_tac [] >> simp []) >> metis_tac [apart_in]) >>
  map_every (fn d => qpat_assum `!d. d + 8 <= 56 ==> _` (fn th => assume_tac (SIMP_RULE arith_ss [] (Q.SPEC d th))))
    [`16`, `32`, `40`, `48`] >>
  qpat_x_assum `ctl _ _ ms.MEM` mp_tac >> rewrite_tac [ctl_def] >> strip_tac >> asm_rewrite_tac []
QED

(* ---- The run ---- *)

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

(* More steps than the fuel allows change nothing. *)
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

Theorem run_pc[local]:
  !n s w. (FST (run fo host n p s w)).pc = s.pc \/ (FST (run fo host n p s w)).pc < p.code_len
Proof
  Induct >> rw [run_def] >> pairarg_tac >> fs [] >>
  `s'.pc = s.pc \/ s'.pc < p.code_len` by metis_tac [step_pc_fuel, pairTheory.FST] >>
  first_x_assum (qspecl_then [`s'`, `w'`] mp_tac) >> strip_tac >> fs []
QED

(* From any pc's code to a hand-over, after some steps of the machine: every block on the way takes at least one, so it ends. *)
Theorem blocks_correct[local]:
  !f s ms (w : 'w).
    s.fuel = f /\ arrive vloc cx p base (bloc gl vloc cov p) s ms /\ fits gl vloc cov p /\
    bytes_at ms.MEM base (x64_bytes gl vloc cov p) /\ lay_ok cx p base (LENGTH (x64_bytes gl vloc cov p)) ==>
    ?j s' ms'. RTC x64_next ms ms' /\ out cx p ms ms' /\ run fo host j p s w = (s', w) /\ hand vloc cx p base s' ms'
Proof
  completeInduct_on `f` >> rpt strip_tac >> `s.stat = Running /\ s.pc < p.code_len /\ x64_rel vloc cx p s ms` by fs [arrive_def] >>
  `b_pos vloc p.code_len <= bloc gl vloc cov p s.pc /\ bloc gl vloc cov p s.pc + blen gl vloc cov p s.pc < 2 ** 31 /\
   p.code_len < 2 ** 31` by metis_tac [loc_bounds] >>
  `?ms1. RTC x64_next ms ms1 /\ x64_rel vloc cx p s ms1 /\ ms1.MEM = ms.MEM /\ ms1.RIP = at base (bloc gl vloc cov p s.pc)`
    by (qpat_assum `arrive _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [arrive_def])
        >- (qexists_tac `ms` >> asm_rewrite_tac [relationTheory.RTC_REFL]) >>
        `sub_at (x64_bytes gl vloc cov p) 0 (shared vloc p p.code_len (bloc gl vloc cov p))`
          by (mp_tac sub_shared >> asm_rewrite_tac [xn_def, xbl_def]) >>
        `parts vloc p p.code_len (bloc gl vloc cov p) ms.MEM base` by metis_tac [bytes_parts] >>
        mp_tac (Q.INST [`n` |-> `p.code_len`, `bl` |-> `bloc gl vloc cov p`] table_jump) >>
        impl_tac >- (asm_rewrite_tac [] >> fs [x64_rel_def, x64_st_def]) >>
        strip_tac >> qexists_tac `ms'` >> asm_rewrite_tac [] >> conj_tac >- metis_tac [rel_same] >> fs [x64_same_def]) >>
  `code_safe cx p base (x64_bytes gl vloc cov p)` by metis_tac [safe] >>
  `bytes_at ms1.MEM base (x64_bytes gl vloc cov p)` by asm_rewrite_tac [] >>
  inst_mp (INST_TYPE [alpha |-> ``:'w``] xblock_correct) [`ms` |-> `ms1`, `loc` |-> `bloc gl vloc cov p`, `bs` |-> `x64_bytes gl vloc cov p`] >>
  impl_tac
  >- (rewrite_tac [GSYM blen_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (irule sub_block >> fs [] >> NO_TAC) >>
      rpt strip_tac >> imp_res_tac loc_bounds >> decide_tac) >>
  rewrite_tac [path_post_def] >> disch_then (qx_choosel_then [`j`, `s1`, `ms2`] strip_assume_tac)
  >- (`s1.stat = Running` by fs [arrive_def] >> imp_res_tac run_fuel >> `s1.fuel < f` by decide_tac >>
      `out cx p ms ms2` by metis_tac [out_same, out_trans] >>
      `bytes_at ms2.MEM base (x64_bytes gl vloc cov p)` by metis_tac [bytes_out] >>
      first_x_assum (qspec_then `s1.fuel` mp_tac) >> asm_rewrite_tac [] >>
      disch_then (qspecl_then [`s1`, `ms2`, `w`] mp_tac) >> asm_rewrite_tac [] >>
      disch_then (qx_choosel_then [`j2`, `s2`, `ms3`] strip_assume_tac) >>
      qexistsl_tac [`j + j2`, `s2`, `ms3`] >> asm_simp_tac std_ss [run_add, LET_THM] >>
      chain_tac rtc_trans [out_trans])
  >> qexistsl_tac [`j`, `s1`, `ms2`] >> asm_rewrite_tac [] >> chain_tac rtc_trans [out_same, out_trans]
QED

(* At the end of a call: the state the machine stopped in, and everything of the caller's back. *)
Definition at_end_def:
  at_end sc cx p Inv sav ret s ms <=>
    cb sc cx p s ms.MEM /\ Inv ms.MEM /\ x64_ok ms /\ ms.RIP = ret /\ ms.REG RSP = cx.cx_sp + 240w /\
    !j. j < 6 ==> ms.REG (EL j callee) = EL j sav
End

Theorem stopped_correct[local]:
  at_status sc cx p base bs Inv sav ret s ms /\ sc s.stat <> 0w /\ sub_at bs 0 (shared vloc p n bl) /\ l_pos vloc n < 2 ** 31 ==>
  ?ms'. RTC x64_next ms ms' /\ at_end sc cx p Inv sav ret s ms'
Proof
  rewrite_tac [at_status_def] >> strip_tac >> `bytes_at ms.MEM base bs` by fs [keep_def] >>
  `parts vloc p n bl ms.MEM base` by metis_tac [bytes_parts] >>
  drule_all status_correct >> asm_rewrite_tac [] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  inst_mp leave_correct [`ms` |-> `ms1`] >> impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >> asm_rewrite_tac [at_end_def] >>
  conj_tac >- chain_tac rtc_trans [] >> fs [keep_def]
QED

Theorem loop_correct[local]:
  !f s ms (w : 'w).
    s.fuel = f /\ at_status sc cx p base bs Inv sav ret s ms /\ bs = x64_bytes gl vloc cov p /\ vloc_ok vloc /\
    lay_ok cx p base (LENGTH bs) /\ inv_ok cx p Inv /\ sc Running = 0w /\ (!st. st <> Running ==> sc st <> 0w) /\
    vm_call_ok ext sc fo host cx p base bs Inv ==>
    ?ms'. RTC (sys ext) (ms, w) (ms', SND (run fo host (SUC s.fuel) p s w)) /\
          at_end sc cx p Inv sav ret (FST (run fo host (SUC s.fuel) p s w)) ms'
Proof
  completeInduct_on `f` >> rpt strip_tac >> qpat_x_assum `s.fuel = f` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `bs = _` SUBST_ALL_TAC >>
  `LENGTH (x64_bytes gl vloc cov p) < 2 ** 31` by fs [lay_ok_def] >>
  `b_pos vloc (xn gl vloc cov p) < 2 ** 31 /\ l_pos vloc (xn gl vloc cov p) < 2 ** 31` by metis_tac [bpos_small] >>
  `sub_at (x64_bytes gl vloc cov p) 0 (shared vloc p (xn gl vloc cov p) (xbl gl vloc cov p))` by rewrite_tac [sub_shared] >>
  `keep cx base (x64_bytes gl vloc cov p) Inv sav ret ms.MEM /\ cb sc cx p s ms.MEM /\ frame cx p ms.MEM /\ x64_ok ms /\
   ms.RIP = at base p_status /\ ms.REG RSP = cx.cx_sp` by fs [at_status_def] >>
  `bytes_at ms.MEM base (x64_bytes gl vloc cov p)` by fs [keep_def] >>
  `parts vloc p (xn gl vloc cov p) (xbl gl vloc cov p) ms.MEM base` by metis_tac [bytes_parts] >>
  reverse (Cases_on `s.stat = Running`)
  >- (`sc s.stat <> 0w` by metis_tac [] >> drule_all stopped_correct >> strip_tac >> qexists_tac `ms'` >>
      asm_simp_tac std_ss [run_stopped] >> irule sys_lift >> asm_rewrite_tac []) >>
  drule_all status_correct >> asm_rewrite_tac [] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `s.pc < dimword (:64)` by fs [cb_def] >>
  `ctl cx p ms.MEM` by fs [cb_def, ctl_def] >>
  inst_mp reload_correct [`ms` |-> `ms1`, `n` |-> `xn gl vloc cov p`, `bl` |-> `xbl gl vloc cov p`, `bs` |-> `x64_bytes gl vloc cov p`] >>
  impl_tac >- asm_rewrite_tac [] >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `out cx p ms ms2` by (rw [out_def, mine_def] >> metis_tac []) >>
  `keep cx base (x64_bytes gl vloc cov p) Inv sav ret ms2.MEM /\ ctl cx p ms2.MEM` by metis_tac [keep_out, ctl_out] >>
  `RTC x64_next ms ms2` by chain_tac rtc_trans [] >>
  `?j s1 ms4. RTC x64_next ms ms4 /\ keep cx base (x64_bytes gl vloc cov p) Inv sav ret ms4.MEM /\ ctl cx p ms4.MEM /\
              run fo host j p s w = (s1, w) /\ hand vloc cx p base s1 ms4 /\ s1.pc < dimword (:64)`
    by (Cases_on `s.pc < xn gl vloc cov p`
        >- (`fits gl vloc cov p /\ xn gl vloc cov p = p.code_len` by (Cases_on `fits gl vloc cov p` >> fs [xn_def]) >>
            `arrive vloc cx p base (bloc gl vloc cov p) s ms2` by (rw [arrive_def] >> fs []) >>
            `bytes_at ms2.MEM base (x64_bytes gl vloc cov p)` by fs [keep_def] >>
            mp_tac (Q.SPECL [`s.fuel`, `s`, `ms2`, `w`] blocks_correct) >> impl_tac >- asm_rewrite_tac [] >>
            disch_then (qx_choosel_then [`j`, `s1`, `ms4`] strip_assume_tac) >> qexistsl_tac [`j`, `s1`, `ms4`] >>
            asm_rewrite_tac [] >> rpt conj_tac >- chain_tac rtc_trans [] >- metis_tac [keep_out] >- metis_tac [ctl_out] >>
            `s1.pc = s.pc \/ s1.pc < p.code_len` by metis_tac [run_pc, pairTheory.FST] >- asm_rewrite_tac [] >>
            `p.code_len < 2 ** 31` by metis_tac [loc_bounds] >> fs [])
        >> qexistsl_tac [`0`, `s`, `ms2`] >> asm_rewrite_tac [run_def, hand_def] >> fs []) >>
  `s1.stat = Running` by fs [hand_def] >> imp_res_tac run_fuel >>
  inst_mp call_correct [`s` |-> `s1`, `ms` |-> `ms4`, `n` |-> `xn gl vloc cov p`, `bl` |-> `xbl gl vloc cov p`,
                       `bs` |-> `x64_bytes gl vloc cov p`] >>
  impl_tac >- asm_rewrite_tac [] >>
  `?s2 w2. step fo host p s1 w = (s2, w2)` by metis_tac [pairTheory.pair_CASES] >> asm_simp_tac std_ss [] >>
  disch_then (qx_choose_then `ms5` strip_assume_tac) >>
  `run fo host (SUC s.fuel) p s w = run fo host (SUC s.fuel) p s2 w2`
    by (`s.fuel < j + (1 + SUC s.fuel)` by decide_tac >>
        `run fo host (SUC s.fuel) p s w = run fo host (j + (1 + SUC s.fuel)) p s w` by metis_tac [run_long] >>
        pop_assum SUBST1_TAC >> once_rewrite_tac [run_add] >> asm_simp_tac std_ss [LET_THM] >>
        once_rewrite_tac [run_add] >> asm_simp_tac std_ss [run_1r, LET_THM]) >>
  `RTC (sys ext) (ms, w) (ms5, w2)`
    by (irule sys_trans >> qexists_tac `(ms4, w)` >> asm_rewrite_tac [] >> irule sys_lift >> asm_rewrite_tac []) >>
  reverse (Cases_on `s2.stat = Running`)
  >- (`run fo host (SUC s.fuel) p s2 w2 = (s2, w2)` by metis_tac [run_stopped] >>
      `sc s2.stat <> 0w` by metis_tac [] >>
      inst_mp stopped_correct [`s` |-> `s2`, `ms` |-> `ms5`, `n` |-> `xn gl vloc cov p`, `bl` |-> `xbl gl vloc cov p`,
                              `bs` |-> `x64_bytes gl vloc cov p`] >>
      impl_tac >- asm_rewrite_tac [] >>
      disch_then (qx_choose_then `ms6` strip_assume_tac) >> qexists_tac `ms6` >> asm_simp_tac std_ss [] >>
      irule sys_trans >> qexists_tac `(ms5, w2)` >> asm_rewrite_tac [] >> irule sys_lift >> asm_rewrite_tac []) >>
  `s2.fuel + 1 <= s1.fuel` by metis_tac [run_fuel, run_1r] >>
  `s2.fuel < s.fuel /\ s2.fuel < SUC s.fuel` by decide_tac >>
  `run fo host (SUC s.fuel) p s2 w2 = run fo host (SUC s2.fuel) p s2 w2` by metis_tac [run_long] >>
  first_x_assum (qspec_then `s2.fuel` mp_tac) >> asm_rewrite_tac [] >>
  disch_then (qspecl_then [`s2`, `ms5`, `w2`] mp_tac) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `ms6` strip_assume_tac) >> qexists_tac `ms6` >> asm_rewrite_tac [] >>
  irule sys_trans >> qexists_tac `(ms5, w2)` >> asm_rewrite_tac []
QED

(* A call of the function, by the System V convention, on a control block that holds any machine state, for any program, fuel, blocks
   and places of the VM's registers, returns: the control block holds the state the machine stops in, the world is the one it leaves,
   rip is the return address, rsp is above it, and rbx, rbp and r12 to r15 are the caller's. *)
Theorem x64_run_correct:
  at_entry sc cx p base (x64_bytes gl vloc cov p) Inv s ms /\ vloc_ok vloc /\
  lay_ok cx p base (LENGTH (x64_bytes gl vloc cov p)) /\ inv_ok cx p Inv /\
  sc Running = 0w /\ (!st. st <> Running ==> sc st <> 0w) /\
  vm_call_ok ext sc fo host cx p base (x64_bytes gl vloc cov p) Inv ==>
  ?ms'. RTC (sys ext) (ms, w : 'w) (ms', SND (run fo host (SUC s.fuel) p s w)) /\
        cb sc cx p (FST (run fo host (SUC s.fuel) p s w)) ms'.MEM /\ Inv ms'.MEM /\ x64_ok ms' /\
        ms'.RIP = read_mem64 ms.MEM (ms.REG RSP) /\ ms'.REG RSP = ms.REG RSP + 8w /\
        !r. MEM r callee ==> ms'.REG r = ms.REG r
Proof
  strip_tac >>
  mp_tac (Q.INST [`ms0` |-> `ms`, `bs` |-> `x64_bytes gl vloc cov p`, `n` |-> `xn gl vloc cov p`, `bl` |-> `xbl gl vloc cov p`]
            enter_correct) >>
  impl_tac >- asm_rewrite_tac [sub_shared] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  qpat_x_assum `at_entry _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_entry_def]) >>
  mp_tac (Q.SPECL [`s.fuel`, `s`, `ms1`, `w`]
            (Q.INST [`bs` |-> `x64_bytes gl vloc cov p`, `sav` |-> `MAP ms.REG callee`,
                     `ret` |-> `read_mem64 ms.MEM (cx.cx_sp + 232w)`] loop_correct)) >>
  impl_tac >- asm_rewrite_tac [] >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qpat_x_assum `at_end _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_end_def]) >>
  qexists_tac `ms2` >> asm_rewrite_tac [] >> rpt conj_tac
  >- (irule sys_trans >> qexists_tac `(ms1, w)` >> asm_rewrite_tac [] >> irule sys_lift >> asm_rewrite_tac [])
  >- (rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> simp [])
  >> rw [MEM_EL] >> `n < LENGTH callee /\ n < 6` by fs [callee_def] >> metis_tac [EL_MAP]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("x64_run_correct", x64_run_correct)];
