(* loc and step, the interpreter's address calculation and thread step, proved against resolve and kstep. *)
Theory gpuStep
Ancestors
  panSem panLang gpuProg gpuMachine gpuRep gpuEv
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

Theorem add_assoc:
  (a : word64) + n2w x + n2w y = a + n2w (x + y)
Proof
  rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w]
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
