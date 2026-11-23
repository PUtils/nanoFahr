(* The two machines as one system (docs/design/graphics.md, the channel's proof): nanoFahr instances, each with its own FahrGPU
   instance, reached by `hostio` on one capability. The nanoFahr machine is unchanged: the channel is a host, gpu_hosts, which answers
   that capability by chan_step on the instance's GPU and passes every other call to the host it was given. *)
Theory gpuSys
Ancestors
  machine theorems isolation gpuMachine gpuChannel words list rich_list arithmetic
Libs
  wordsLib

(* ---- The call ---- *)

Definition refusal_code_def:
  refusal_code NoBuffer = 1n /\ refusal_code NoKernel = 2 /\ refusal_code NoRoom = 3 /\ refusal_code OutOfRange = 4 /\
  refusal_code BadKernel = 5 /\ refusal_code TooMuchWork = 6 /\ refusal_code BadShape = 7
End

(* What r0 holds after a call: a handle, 0 for done, or a refusal's code with the top bit set. *)
Definition reply_word_def:
  reply_word (Handle n) = (n2w n : word64) /\ reply_word Ok = 0w /\
  reply_word (Refused e) = 0x8000000000000000w || n2w (refusal_code e)
End

(* The fields of r5: the operation in its low byte, a buffer in the next three, a word offset in the top four; and, for Create, all
   but the low byte as a count. *)
Definition call_fields_def:
  call_fields (x : word64) = (w2n (x && 255w), w2n ((x >>> 8) && 0xFFFFFFw), w2n (x >>> 32), w2n (x >>> 8))
End

(* Which operation a call is, from r5's fields. ws are the input's words; a and len the input's address and length in bytes, ya and
   lim the output's. *)
Definition chan_args_def:
  chan_args (c : num, b : num, off : num, n : num) (ws : word32 list) a len ya lim =
    if c = 1 then SOME (Create n)
    else if c = 2 then (if len MOD 4 = 0 then SOME (Upload b off a (len DIV 4)) else NONE)
    else if c = 3 then SOME (LoadKernel a len)
    else if c = 4 then
      (if len MOD 4 <> 0 then NONE
       else case ws of
              kh :: ng :: gs :: nh :: rest =>
                if w2n nh <= LENGTH rest then
                  SOME (Dispatch (w2n kh) (w2n ng) (w2n gs) (MAP w2n (TAKE (w2n nh) rest)) (MAP w2n (DROP (w2n nh) rest)))
                else NONE
            | _ => NONE)
    else if c = 5 then SOME (Download b off ya (lim DIV 4))
    else if c = 6 then (if len MOD 4 <> 0 then NONE else case ws of [w; h] => SOME (Present b (w2n w) (w2n h)) | _ => NONE)
    else NONE
End

(* How many bytes a call answers with: a download that was done, its words. *)
Definition out_len_def:
  out_len op r = case op of Download b off a len => (if r = Ok then 4 * len else 0) | _ => 0n
End

(* The host sees only the input bytes and the output limit, so it runs chan_step on a memory of its own: the input bytes from address
   0, then zeros, input and output both at 0. *)
Definition io_host_def:
  io_host (inb : word8 list) lim = <| mem := (\i. if i < LENGTH inb then EL i inb else 0w) ; size := MAX (LENGTH inb) lim |>
End

Definition chan_io_def:
  chan_io gr (x : word64) inb lim g =
    let h0 = io_host inb lim in
    case chan_args (call_fields x) (words_of h0.mem 0 (LENGTH inb DIV 4)) 0 (LENGTH inb) 0 lim of
      NONE => ((reply_word (Refused BadShape), []), g)
    | SOME op =>
        let (r, h', g') = chan_step gr op (h0, g) in ((reply_word r, read_bytes h'.mem 0 (out_len op r)), g')
End

(* The hosts of an instance holding a GPU on capability gc: that capability answers hostio by the channel and host by 0, and
   touches only the GPU; every other capability is the host's, and touches only the rest of the world. *)
Definition gpu_hosts_def:
  gpu_hosts gc gr (hst : 'w hosts) : ('w # gpu) hosts =
    <| h_word := \cap x y (w, g). if cap = gc then (0w, (w, g)) else let (v, w') = hst.h_word cap x y w in (v, (w', g)) ;
       h_bytes := \cap x inb lim (w, g).
         if cap = gc then let (ro, g') = chan_io gr x inb lim g in (ro, (w, g'))
         else let (ro, w') = hst.h_bytes cap x inb lim w in (ro, (w', g)) |>
End

(* ---- The system ---- *)

(* Instance i runs progs i with its GPU on capability gc i, granted gr i. The nanoFahr instances, their GPUs and the rest of the
   world are the state; a step is one instance's step, as in sys_step. *)
Definition gsys_step_def:
  gsys_step fo hst progs gc gr (ss : num -> state) (gs : num -> gpu) (w : 'w) (i : num) =
    let (s', (w', g')) = step fo (gpu_hosts (gc i) (gr i) hst) (progs i) (ss i) (w, gs i) in ((i =+ s') ss, (i =+ g') gs, w')
End

Definition gsys_run_def:
  gsys_run fo hst progs gc gr [] ss gs (w : 'w) = (ss, gs, w) /\
  gsys_run fo hst progs gc gr (i :: rest) ss gs w =
    let (ss', gs', w') = gsys_step fo hst progs gc gr ss gs w i in gsys_run fo hst progs gc gr rest ss' gs' w'
End

(* ---- Bytes through the call ---- *)

Theorem get_word_cong[local]:
  (!q. q < 4 ==> m1 (a1 + q) = m2 (a2 + q)) ==> get_word m1 a1 = get_word m2 a2
Proof
  rw[get_word_def] >> first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >>
  first_assum (qspec_then `2` mp_tac) >> first_x_assum (qspec_then `3` mp_tac) >> simp[]
QED

(* The input's words, seen from the host's memory, are the instance's memory's words. *)
Theorem io_words[local]:
  4 * n <= len ==> words_of (io_host (read_bytes m a len) lim).mem 0 n = words_of m a n
Proof
  rw[words_of_def, LIST_EQ_REWRITE, io_host_def] >> irule get_word_cong >>
  rw[read_bytes_length, read_bytes_exact]
QED

(* So the call names the same operation, but at address 0 in the host's memory. *)
Definition at_zero_def:
  at_zero (Upload b off a len) = Upload b off 0 len /\
  at_zero (LoadKernel a len) = LoadKernel 0 len /\
  at_zero (Download b off a len) = Download b off 0 len /\
  at_zero op = op
End

Theorem chan_args_at[local]:
  chan_args x ws 0 len 0 lim = OPTION_MAP at_zero (chan_args x ws a len ya lim)
Proof
  PairCases_on `x` >> rw[chan_args_def] >> fs[at_zero_def] >> rpt (CASE_TAC >> fs[at_zero_def])
QED

Theorem div4_le[local]:
  4 * (len DIV 4) <= len
Proof
  `0 < 4n` by simp[] >> drule DIVISION >> disch_then (qspec_then `len` mp_tac) >> decide_tac
QED

Theorem chan_args_io[local]:
  chan_args x (words_of (io_host (read_bytes m a len) lim).mem 0 (LENGTH (read_bytes m a len) DIV 4)) 0
    (LENGTH (read_bytes m a len)) 0 lim = OPTION_MAP at_zero (chan_args x (words_of m a (len DIV 4)) a len ya lim)
Proof
  simp[read_bytes_length, io_words, div4_le, chan_args_at]
QED

(* How chan_step uses the instance's memory: the operations that do not touch it, and the three that do, Upload and LoadKernel reading
   words and Download writing them. *)
Theorem chan_free[local]:
  (chan_step gr (Create n) (h, g) = (r, h', g') ==> h' = h /\ !h2. chan_step gr (Create n) (h2, g) = (r, h2, g')) /\
  (chan_step gr (Dispatch kh ng gs hs bs) (h, g) = (r, h', g') ==>
   h' = h /\ !h2. chan_step gr (Dispatch kh ng gs hs bs) (h2, g) = (r, h2, g')) /\
  (chan_step gr (Present b w ht) (h, g) = (r, h', g') ==> h' = h /\ !h2. chan_step gr (Present b w ht) (h2, g) = (r, h2, g'))
Proof
  rpt conj_tac >> simp[chan_step_def] >> rw[] >> gvs[]
QED

Theorem chan_upload[local]:
  chan_step gr (Upload b off a n) (h, g) = (r, h', g') /\ a + 4 * n <= h.size /\ 4 * n <= h2.size /\
  words_of h2.mem 0 n = words_of h.mem a n ==>
  h' = h /\ chan_step gr (Upload b off 0 n) (h2, g) = (r, h2, g')
Proof
  simp[chan_step_def] >> rw[] >> gvs[]
QED

Theorem chan_load[local]:
  chan_step gr (LoadKernel a len) (h, g) = (r, h', g') /\ a + len <= h.size /\ len <= h2.size /\
  words_of h2.mem 0 (len DIV 4) = words_of h.mem a (len DIV 4) ==>
  h' = h /\ chan_step gr (LoadKernel 0 len) (h2, g) = (r, h2, g')
Proof
  simp[chan_step_def] >> rw[] >> gvs[AllCaseEqs()]
QED

Theorem chan_download[local]:
  chan_step gr (Download b off ya n) (h, g) = (r, h', g') /\ ya + 4 * n <= h.size /\ 4 * n <= h2.size ==>
  ?h2'. chan_step gr (Download b off 0 n) (h2, g) = (r, h2', g') /\
        h'.mem = write_bytes h.mem ya (read_bytes h2'.mem 0 (if r = Ok then 4 * n else 0))
Proof
  simp[chan_step_def] >> rw[] >> gvs[read_bytes_def, write_bytes_def, FUN_EQ_THM] >>
  rw[put_bytes_def, read_bytes_length, read_bytes_exact, LENGTH_TAKE_EQ] >> gvs[]
QED

Theorem io_size[local]:
  (io_host inb lim).size = MAX (LENGTH inb) lim
Proof
  simp[io_host_def]
QED

(* chan_step on the host's memory and on the instance's give the same reply and GPU, and the bytes a download answers are the ones
   it puts into the instance's memory. *)
Theorem chan_step_io[local]:
  chan_args x (words_of m a (len DIV 4)) a len ya lim = SOME op /\ a + len <= sz /\ ya + lim <= sz /\
  chan_step gr op (<| mem := m ; size := sz |>, g) = (r, h', g') ==>
  ?h0'. chan_step gr (at_zero op) (io_host (read_bytes m a len) lim, g) = (r, h0', g') /\
        h'.mem = write_bytes m ya (read_bytes h0'.mem 0 (out_len op r))
Proof
  PairCases_on `x` >> simp[chan_args_def] >> rw[] >> gvs[AllCaseEqs(), at_zero_def, out_len_def] >>
  TRY (qpat_x_assum `chan_step _ _ _ = _`
         (strip_assume_tac o MATCH_MP (CONJUNCT1 chan_free)) ORELSE
       qpat_x_assum `chan_step _ _ _ = _` (strip_assume_tac o MATCH_MP (CONJUNCT1 (CONJUNCT2 chan_free))) ORELSE
       qpat_x_assum `chan_step _ _ _ = _` (strip_assume_tac o MATCH_MP (CONJUNCT2 (CONJUNCT2 chan_free))) >>
       gvs[read_bytes_def, write_bytes_def, FUN_EQ_THM] >> NO_TAC)
  >~ [`Download`] >- (drule chan_download >> disch_then (qspec_then `io_host (read_bytes m a len) lim` mp_tac) >>
      simp[io_size, read_bytes_length, div4_le] >>
      impl_tac >- (`4 * (lim DIV 4) <= lim` by simp[div4_le] >> decide_tac) >> simp[])
  >~ [`LoadKernel`] >- (drule chan_load >> disch_then (qspec_then `io_host (read_bytes m a len) lim` mp_tac) >>
      simp[io_size, read_bytes_length, io_words, div4_le] >> rw[] >> simp[read_bytes_def, write_bytes_def, FUN_EQ_THM])
  >> drule chan_upload >> disch_then (qspec_then `io_host (read_bytes m a len) lim` mp_tac) >>
  simp[io_size, read_bytes_length, io_words, div4_le] >>
  impl_tac >- (`4 * (len DIV 4) <= len` by simp[div4_le] >> decide_tac) >>
  rw[] >> simp[read_bytes_def, write_bytes_def, FUN_EQ_THM]
QED

Theorem out_len_at[local]:
  out_len (at_zero op) r = out_len op r
Proof
  Cases_on `op` >> simp[at_zero_def, out_len_def]
QED

Theorem out_len_le[local]:
  chan_args x ws a len ya lim = SOME op ==> out_len op r <= lim
Proof
  PairCases_on `x` >> rw[chan_args_def] >> gvs[AllCaseEqs(), out_len_def] >> rw[div4_le]
QED

(* ---- The channel computes the definition ---- *)

(* The operation a hostio on the GPU capability makes, read from the registers and memory as the design's table says. *)
Definition vm_op_def:
  vm_op (r : num -> word64) (m : num -> word8) =
    chan_args (call_fields (r 5)) (words_of m (w2n (r 1)) (w2n (r 2) DIV 4)) (w2n (r 1)) (w2n (r 2)) (w2n (r 3)) (w2n (r 4))
End

(* A hostio on the GPU capability that the machine does not refuse is chan_step on the instance's memory and its GPU: the memory and
   GPU it leaves are chan_step's, r0 its reply and r1 how many bytes came back; the rest of the world is untouched. An operation the
   registers do not name is refused with BadShape, and changes nothing. *)
Theorem gpu_hostio:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\ fetch p s.pc = SOME (HostIo gc) /\ p.granted gc /\
  in_bounds p (w2n (s.regs 1)) (w2n (s.regs 2)) /\ in_bounds p (w2n (s.regs 3)) (w2n (s.regs 4)) /\
  w2n (s.regs 2) <= p.io_cap /\ w2n (s.regs 4) <= p.io_cap ==>
  step fo (gpu_hosts gc gr hst) p s (w, g) =
    let s1 = s with fuel := s.fuel - step_cost p s.pc in
    case vm_op s.regs s.mem of
      NONE => (goto p (set_reg (set_reg s.regs 0 (reply_word (Refused BadShape))) 1 0w) s.mem s1 (s.pc + 1), (w, g))
    | SOME op =>
        let (r, h', g') = chan_step gr op (<| mem := s.mem ; size := p.mem_size |>, g) in
        (goto p (set_reg (set_reg s.regs 0 (reply_word r)) 1 (n2w (out_len op r))) h'.mem s1 (s.pc + 1), (w, g'))
Proof
  strip_tac >> simp[step_def, exec_def, gpu_hosts_def, chan_io_def, vm_op_def] >>
  rewrite_tac[Q.SPEC `w2n ((s:state).regs 3)` (Q.GEN `ya` chan_args_io)] >> gvs[in_bounds_def] >>
  Cases_on `chan_args (call_fields (s.regs 5)) (words_of s.mem (w2n (s.regs 1)) (w2n (s.regs 2) DIV 4)) (w2n (s.regs 1))
              (w2n (s.regs 2)) (w2n (s.regs 3)) (w2n (s.regs 4))` >>
  simp[read_bytes_def, write_bytes_def, FUN_EQ_THM]
  >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  Cases_on `chan_step gr x (<|mem := s.mem; size := p.mem_size|>,g)` >> Cases_on `r` >> simp[] >>
  drule_all chan_step_io >> strip_tac >> simp[read_bytes_length] >>
  drule out_len_le >> disch_then (qspec_then `q` assume_tac) >> simp[out_len_at, write_bytes_def, read_bytes_length]
QED

(* ---- Frame ---- *)

(* Without the GPU capability, gpu_hosts is the host it was given, and the GPU is left alone. *)
Theorem step_lift:
  (!x. fetch p s.pc = SOME x /\ (x = Host gc \/ x = HostIo gc) ==> ~p.granted gc) ==>
  step fo (gpu_hosts gc gr hst) p s (w, g) = let (s', w') = step fo hst p s w in (s', (w', g))
Proof
  rw[step_def] >> Cases_on `fetch p s.pc` >> fs[] >> Cases_on `x` >> fs[exec_def] >> rw[] >> gvs[gpu_hosts_def] >>
  `n <> gc` by (strip_tac >> gvs[]) >> simp[] >>
  TRY (Cases_on `hst.h_word n (s.regs 1) (s.regs 2) w` >> simp[] >> NO_TAC) >>
  Cases_on `hst.h_bytes n (s.regs 5) (read_bytes s.mem (w2n (s.regs 1)) (w2n (s.regs 2))) (w2n (s.regs 4)) w` >>
  Cases_on `q` >> simp[] >> rw[]
QED

Theorem host_gc[local]:
  fetch p s.pc = SOME (Host gc) ==> SND (step fo (gpu_hosts gc gr hst) p s (w, g)) = (w, g)
Proof
  rw[step_def, exec_def, gpu_hosts_def]
QED

Theorem hostio_gc[local]:
  fetch p s.pc = SOME (HostIo gc) ==>
  FST (SND (step fo (gpu_hosts gc gr hst) p s (w, g))) = w /\
  (~p.granted gc ==> SND (step fo (gpu_hosts gc gr hst) p s (w, g)) = (w, g))
Proof
  rw[step_def, exec_def, gpu_hosts_def] >>
  Cases_on `chan_io gr (s.regs 5) (read_bytes s.mem (w2n (s.regs 1)) (w2n (s.regs 2))) (w2n (s.regs 4)) g` >>
  Cases_on `q` >> simp[] >> rw[]
QED

(* The step the GPU runner leaves to vm_step: anything but a call on the GPU capability that the machine does not refuse. *)
Theorem step_lift_gen:
  ~(s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\ p.granted gc /\
    (fetch p s.pc = SOME (Host gc) \/
     fetch p s.pc = SOME (HostIo gc) /\ in_bounds p (w2n (s.regs 1)) (w2n (s.regs 2)) /\
     in_bounds p (w2n (s.regs 3)) (w2n (s.regs 4)) /\ w2n (s.regs 2) <= p.io_cap /\ w2n (s.regs 4) <= p.io_cap)) ==>
  step fo (gpu_hosts gc gr hst) p s (w, g) = let (s', w') = step fo hst p s w in (s', (w', g))
Proof
  rw[step_def] >> gvs[] >> Cases_on `fetch p s.pc` >> fs[] >> Cases_on `x` >> fs[exec_def] >> rw[] >> gvs[gpu_hosts_def] >>
  TRY (Cases_on `n = gc` >> gvs[]) >>
  TRY (Cases_on `hst.h_word n (s.regs 1) (s.regs 2) w` >> simp[] >> NO_TAC) >>
  Cases_on `hst.h_bytes n (s.regs 5) (read_bytes s.mem (w2n (s.regs 1)) (w2n (s.regs 2))) (w2n (s.regs 4)) w` >>
  Cases_on `q` >> simp[] >> rw[]
QED

(* A host call on the GPU capability answers 0 and changes nothing else. *)
Theorem gpu_host_word:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\ fetch p s.pc = SOME (Host gc) /\ p.granted gc ==>
  step fo (gpu_hosts gc gr hst) p s (w, g) =
    (goto p (set_reg s.regs 0 0w) s.mem (s with fuel := s.fuel - step_cost p s.pc) (s.pc + 1), (w, g))
Proof
  rw[step_def, exec_def, gpu_hosts_def]
QED

(* A step changes the GPU only by a hostio on its capability, granted; and the rest of the world only by a granted call on another. *)
Theorem gpu_world_frame:
  step fo (gpu_hosts gc gr hst) p s (w, g) = (s', (w', g')) ==>
  (g' = g \/ fetch p s.pc = SOME (HostIo gc) /\ p.granted gc) /\
  (w' = w \/ ?cap. cap <> gc /\ (fetch p s.pc = SOME (Host cap) \/ fetch p s.pc = SOME (HostIo cap)) /\ p.granted cap)
Proof
  strip_tac >> Cases_on `fetch p s.pc = SOME (Host gc)`
  >- (`SND (step fo (gpu_hosts gc gr hst) p s (w, g)) = (w, g)` by metis_tac[host_gc] >> gvs[]) >>
  Cases_on `fetch p s.pc = SOME (HostIo gc)`
  >- (`FST (SND (step fo (gpu_hosts gc gr hst) p s (w, g))) = w /\
        (~p.granted gc ==> SND (step fo (gpu_hosts gc gr hst) p s (w, g)) = (w, g))` by metis_tac[hostio_gc] >>
      gvs[] >> Cases_on `p.granted gc` >> gvs[]) >>
  `step fo (gpu_hosts gc gr hst) p s (w, g) = let (s', w') = step fo hst p s w in (s', (w', g))`
    by (irule step_lift >> rw[] >> gvs[]) >>
  Cases_on `step fo hst p s w` >> gvs[] >>
  qspecl_then [`w`, `s`, `p`, `hst`, `fo`] mp_tac (GEN_ALL capability_safety) >> rw[] >> gvs[] >> metis_tac[]
QED

(* The GPU stays inside its grant, keeps every buffer it had at its size, and loses no kernel; a buffer changes only by an
   operation that names it. *)
Theorem gpu_step_grant:
  step fo (gpu_hosts gc gr hst) p s (w, g) = (s', (w', g')) /\ buf_words g <= gr.max_words ==>
  buf_words g' <= gr.max_words /\ LENGTH g.kernels <= LENGTH g'.kernels /\
  (!b. b < LENGTH g.bufs ==> b < LENGTH g'.bufs /\ LENGTH (EL b g'.bufs) = LENGTH (EL b g.bufs))
Proof
  strip_tac >> drule gpu_world_frame >> strip_tac >> gvs[] >>
  qpat_x_assum `step _ _ _ _ _ = _` mp_tac >> rw[step_def, exec_def, gpu_hosts_def, chan_io_def] >>
  rpt (pairarg_tac >> gvs[]) >> gvs[AllCaseEqs()] >> rpt (pairarg_tac >> gvs[]) >> drule chan_step_frame >> simp[]
QED

(* What step on one instance of the system leaves of the others: everything. *)
Theorem gsys_instance_frame:
  j <> i /\ gsys_step fo hst progs gc gr ss gs w i = (ss', gs', w') ==> ss' j = ss j /\ gs' j = gs j
Proof
  rw[gsys_step_def] >> rpt (pairarg_tac >> gvs[]) >> simp[combinTheory.APPLY_UPDATE_THM]
QED

(* With no instance granted its GPU capability, the system is sys_run, and no GPU changes. *)
Theorem gsys_run_no_gpu:
  !sched ss gs w. (!i c. (progs i).granted c ==> c <> gc i) ==>
    let (ss', w') = sys_run fo hst progs sched ss w in gsys_run fo hst progs gc gr sched ss gs w = (ss', gs, w')
Proof
  Induct >> simp[sys_run_def, gsys_run_def] >> rpt strip_tac >> simp[gsys_step_def, sys_step_def] >>
  `step fo (gpu_hosts (gc h) (gr h) hst) (progs h) (ss h) (w, gs h) =
     let (s', w') = step fo hst (progs h) (ss h) w in (s', (w', gs h))` by (irule step_lift >> metis_tac[]) >>
  Cases_on `step fo hst (progs h) (ss h) w` >> gvs[] >>
  `(h =+ gs h) gs = gs` by simp[combinTheory.UPDATE_APPLY_IMP_ID] >> simp[]
QED

(* ---- Non-interference ---- *)

(* An instance holding no capability but its GPU's leaves the rest of the world as it was. *)
Theorem own_gpu_keeps_world:
  (!c. p.granted c ==> c = gc) /\ step fo (gpu_hosts gc gr hst) p s (w, g) = (s', (w', g')) ==> w' = w
Proof
  strip_tac >> drule gpu_world_frame >> metis_tac[]
QED

(* If every other instance holds no capability but its own GPU's, nothing they hold or do, with their GPUs or otherwise, can affect
   instance i. Two systems that agree only on instance i, its GPU and the world, run under any schedule, leave instance i, its GPU
   and the world the same in both. *)
Theorem gpu_non_interference:
  !sched progs1 progs2 ss1 ss2 gs1 gs2 w.
    progs1 i = progs2 i /\ ss1 i = ss2 i /\ gs1 i = gs2 i /\
    (!j c. j <> i /\ (progs1 j).granted c ==> c = gc j) /\ (!j c. j <> i /\ (progs2 j).granted c ==> c = gc j) ==>
    FST (gsys_run fo hst progs1 gc gr sched ss1 gs1 w) i = FST (gsys_run fo hst progs2 gc gr sched ss2 gs2 w) i /\
    FST (SND (gsys_run fo hst progs1 gc gr sched ss1 gs1 w)) i = FST (SND (gsys_run fo hst progs2 gc gr sched ss2 gs2 w)) i /\
    SND (SND (gsys_run fo hst progs1 gc gr sched ss1 gs1 w)) = SND (SND (gsys_run fo hst progs2 gc gr sched ss2 gs2 w))
Proof
  Induct >> simp[gsys_run_def] >> rpt gen_tac >> strip_tac >> simp[gsys_step_def] >>
  qabbrev_tac `R1 = step fo (gpu_hosts (gc h) (gr h) hst) (progs1 h) (ss1 h) (w, gs1 h)` >>
  qabbrev_tac `R2 = step fo (gpu_hosts (gc h) (gr h) hst) (progs2 h) (ss2 h) (w, gs2 h)` >>
  PairCases_on `R1` >> PairCases_on `R2` >> fs[markerTheory.Abbrev_def] >>
  Cases_on `h = i`
  >- (gvs[] >> `(R10,R11,R12) = (R20,R21,R22)` by metis_tac[] >> gvs[] >>
      first_x_assum irule >> simp[combinTheory.APPLY_UPDATE_THM] >> metis_tac[]) >>
  `R11 = w /\ R21 = w` by metis_tac[own_gpu_keeps_world] >>
  gvs[] >> first_x_assum irule >> simp[combinTheory.APPLY_UPDATE_THM] >> metis_tac[]
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("gpu_hostio", gpu_hostio), ("step_lift", step_lift), ("step_lift_gen", step_lift_gen), ("gpu_host_word", gpu_host_word), ("gpu_world_frame", gpu_world_frame),
           ("gpu_step_grant", gpu_step_grant), ("gsys_instance_frame", gsys_instance_frame),
           ("gsys_run_no_gpu", gsys_run_no_gpu), ("gpu_non_interference", gpu_non_interference),
           ("dispatch_frame", dispatch_frame), ("chan_step_bufs", chan_step_bufs)];
