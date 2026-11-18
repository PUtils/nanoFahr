(* loc and step, the interpreter's address calculation and thread step, proved against resolve and kstep. *)
Theory gpuStep
Ancestors
  panSem panLang gpuProg gpuMachine gpuRep gpuEv gpuThr
Libs
  preamble wordsLib gpuTacsLib dep_rewrite

Theorem shl4[local]:
  (n2w p << 4) = (n2w (16 * p) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

Theorem lt32[local]:
  w2n (x : word32) < 2 ** 32
Proof
  ASSUME_TAC (INST_TYPE [alpha |-> ``:32``] w2n_lt) >> fs[]
QED

Theorem lo_n2w[local]:
  a < 2 ** 64 /\ b < 2 ** 64 ==> ((n2w a : word64) <+ n2w b <=> a < b)
Proof
  rw[WORD_LO]
QED

Theorem w2w_lo[local]:
  sz < 2 ** 64 ==> ((w2w (iv : word32) : word64) <+ n2w sz <=> w2n iv < sz)
Proof
  simp[WORD_LO, w2n_w2w]
QED

Theorem sub1[local]:
  n2w (n + 1) + -1w = (n2w n : word64)
Proof
  REWRITE_TAC[GSYM word_add_n2w, GSYM WORD_ADD_ASSOC, WORD_ADD_RINV, WORD_ADD_0]
QED

Theorem w2w_shl3[local]:
  (w2w (iv : word32) << 3) = (n2w (8 * w2n iv) : word64)
Proof
  rw[w2w_def, shl3]
QED

val loc_ss = [panSemTheory.eval_def, mem_load_def, shl4, sub1, w2w_shl3, lo_n2w, w2w_lo, addr_def, add_assoc] @ run_ss;

(* loc gives the cell of the word an access names, or 0 if it names none. *)
Theorem loc_correct:
  mem_at t.memory t.memaddrs k env bt baddr w g m /\ th.tid DIV env.gs = g /\ sp_ok sp /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («sp», ValWord (spc sp)) |+ («i», ValWord (w2w (iv : word32))) ==>
  evaluate (loc_body, t) =
    (SOME (Return (ValWord (case resolve env th sp (w2n iv) of NONE => 0w | SOME a => addr baddr w a))),
     t with locals := FEMPTY)
Proof
  Cases_on `sp` >> fs[mem_at_def, spc_def, sp_ok_def, resolve_def] >> strip_tac >> simp[loc_body_def]
  >- (Cases_on `n < LENGTH env.handles` >> TRY (Cases_on `w2n iv < env.sizes (EL n env.handles)`) >>
      `n + 1 <> 0 /\ n < 2 ** 64 /\ LENGTH env.handles < 2 ** 64` by fs[] >> fs loc_ss >> res_tac >> fs loc_ss) >>
  Cases_on `w2n iv < env.wsize` >> `env.wsize < 2 ** 64` by fs[] >> fs loc_ss
QED

(* ---- step ---- *)

(* How much clock a step may use: the expressions of the statement it runs, and its calls. *)
Definition sclock_def:
  sclock (Set r e) = ecost e /\ sclock (Load r sp e) = ecost e /\ sclock (Store sp e1 e2) = ecost e1 + ecost e2 /\
  sclock (Atomic op sp e1 e2) = ecost e1 + ecost e2 + op_clock /\ sclock (If e s1 s2) = ecost e /\ sclock _ = 0
End

Definition step_clock_def:
  step_clock th = (case th.cont of Run s :: _ => sclock s | _ => 0) + 8
End

(* What step returns: 0 finished, 1 at a barrier, 2 stepped. *)
Definition scode_def:
  scode ADone = (0w : word64) /\ scode (ABar x) = 1w /\ scode _ = 2w
End

(* The thread and memory after a step that is taken. *)
Definition after_def:
  after (ALocal th') (m : aloc -> word32) = SOME (th', m) /\ after (ARead a f) m = SOME (f (m a), m) /\
  after (AUpdate a f th') m = SOME (th', (a =+ f (m a)) m) /\ after _ m = NONE
End

Theorem top_frame:
  thr_at M dm ro k nr d env rg fb spa th /\ th.cont = fr :: c ==>
  frame_at M ro (fb + n2w (40 * LENGTH c)) fr /\ M spa = Word (n2w (LENGTH c + 1)) /\ LENGTH c + 1 <= d /\ frame_ok nr fr
Proof
  rw[thr_at_def] >> fs[] >>
  `LENGTH (fr :: c) <= cdepth (fr :: c)` by rw[length_cdepth] >> fs[ADD1] >>
  first_x_assum (qspec_then `LENGTH c` mp_tac) >> simp[EL_APPEND2]
QED

Theorem top_addr:
  (n2w (l + 1) + -1w) * 40w = (n2w (40 * l) : word64)
Proof
  rewrite_tac[sub1, word_mul_n2w] >> simp[]
QED

