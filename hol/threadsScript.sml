(* Threads: instances on separate cores that communicate only through messages, levels 1 to 3 of docs/design/simd-and-threads.md.

   A thread is an instance: its own program, state, memory, fuel and world. The machine of machineScript.sml is not changed. A thread
   operation is a host or hostio instruction whose capability the embedder assigns to that operation (tc below); everything else a thread
   runs is step, with its own world.

   - Level 1: channels between threads. A receive waits until a message is there, and nothing can ask whether one is (Kahn's rule).
   - Level 2: a frozen shared block, read through a handle. The bytes never change, and a block no thread holds is never held again,
     so the last holder to drop it may free it (unheld_stays_unheld).
   - Level 3: handing a block over: the bytes go into the message and the sender's copy is overwritten with the Undefined word
     (move_poisons).

   Nothing is numbered from a global counter. A thread t names what it makes, its children and channels, t ++ [k] from its own counter,
   so two threads never race for a name. A channel is two halves, each written only by the thread holding that end. So a step of one
   thread writes only what that thread owns (tstep_eff, eff_keys), and what it reads of another thread's half only grows (agree). Steps
   of different threads therefore commute (tstep_commute), and Kahn's rule gives kahn_determinism: every schedule that reaches an ending
   reaches the same one. *)
Theory threads
Ancestors
  machine theorems list rich_list alist pred_set
Libs
  wordsLib

val TOP_CASE_TAC = BasicProvers.TOP_CASE_TAC;
val every_case_tac = BasicProvers.every_case_tac;

(* ---- The system ---- *)

Datatype: top = TChan | TSend bool | TSendShr | TRecv | TSpawn | TJoin | TShare | TRead | TClone | TDrop
End

Datatype: owner = Held (num list) | Gone
End

(* A message is bytes, or a shared block: its name, and its bytes, which never change. *)
Datatype: msg = MBytes (word8 list) | MShr (num list) (word8 list)
End

(* The sending half of a channel: its capacity, the messages sent so far as a log, and who holds the end. *)
Datatype: sside = <| cap : num ; sent : num ; log : num -> msg ; tx : owner |>
End

(* The receiving half: how many messages have been taken, and who holds the end. *)
Datatype: rside = <| recvd : num ; rx : owner |>
End

Datatype: obj = Tx (num list) | Rx (num list) | Shr (num list) (word8 list)
End

(* A thread. hs maps its handle numbers to what they name; cnt numbers both its handles and the names it makes. wait is a channel of
   capacity 0 it has sent on, whose message has not yet been taken. *)
Datatype: thr = <| pg : prog ; st : state ; wld : 'w ; hs : num -> obj option ; cnt : num ; wait : (num list) option |>
End

Datatype: tsys = <| th : num list -> 'w thr option ; cs : num list -> sside option ; cr : num list -> rside option |>
End

val thr_component_equality = theorem "thr_component_equality";
val tsys_component_equality = theorem "tsys_component_equality";

(* The float functions, the host the threads' other capabilities reach, which capabilities are thread operations, and how a world is
   split between a parent and a new child. *)
Datatype: tcfg = <| fo : floatops ; host : 'w hosts ; tc : num -> top option ; wsplit : 'w -> 'w # 'w |>
End

(* ---- Updates ---- *)

(* A step's effect: the threads and channel halves it sets, each to a value worked out before any is set. *)
Definition upds_def:
  upds [] f = f /\
  upds ((k, v) :: l) f = (k =+ v) (upds l f)
End

Datatype: eff = <| eth : (num list # 'w thr option) list ; ecs : (num list # sside option) list ;
                   ecr : (num list # rside option) list |>
End

Definition apply_eff_def:
  apply_eff e sy = sy with <| th := upds e.eth sy.th ; cs := upds e.ecs sy.cs ; cr := upds e.ecr sy.cr |>
End

Definition own_def:
  own i t = <| eth := [(i, SOME t)] ; ecs := [] ; ecr := [] |>
End

(* ---- Reading the system ---- *)

Definition tx_held_def:
  tx_held sy i c <=> case sy.cs c of NONE => F | SOME k => k.tx = Held i
End

Definition rx_held_def:
  rx_held sy i c <=> case sy.cr c of NONE => F | SOME k => k.rx = Held i
End

Definition sv_def:
  sv sy c = case sy.cs c of NONE => 0n | SOME k => k.sent
End

Definition rv_def:
  rv sy c = case sy.cr c of NONE => 0n | SOME k => k.recvd
End

Definition gone_def:
  gone sy c <=> case sy.cr c of NONE => F | SOME k => k.rx = Gone
End

Definition capof_def:
  capof sy c = case sy.cs c of NONE => 0n | SOME k => k.cap
End

Definition logof_def:
  logof sy c = case sy.cs c of NONE => (\n. MBytes []) | SOME k => k.log
End

(* The thread operation the next instruction is, if it will run. *)
Definition thread_op_def:
  thread_op cfg p s =
    if s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len then
      case fetch p s.pc of
      | SOME (Host cap) => if p.granted cap then cfg.tc cap else NONE
      | SOME (HostIo cap) => if p.granted cap then cfg.tc cap else NONE
      | _ => NONE
    else NONE
End

Definition send_blocked_def:
  send_blocked sy i t h <=>
    case t.hs h of
    | SOME (Tx c) => tx_held sy i c /\ ~gone sy c /\ ~(sv sy c - rv sy c < MAX 1 (capof sy c))
    | _ => F
End

Definition has_handles_def:
  has_handles t <=> ?h. h < t.cnt /\ t.hs h <> NONE
End

(* A thread waits at a send while the channel is full, at a receive while it is empty, and at a join until the child has stopped and
   let go of what it held. *)
Definition blocked_def:
  blocked cfg sy i t <=>
    case thread_op cfg t.pg t.st of
    | SOME (TSend mv) => send_blocked sy i t (w2n (t.st.regs 5))
    | SOME TSendShr => send_blocked sy i t (w2n (t.st.regs 1))
    | SOME TRecv => (case t.hs (w2n (t.st.regs 5)) of
                     | SOME (Rx c) => rx_held sy i c /\ ~(rv sy c < sv sy c)
                     | _ => F)
    | SOME TJoin => (case sy.th (i ++ [w2n (t.st.regs 1)]) of
                     | SOME k => k.st.stat = Running \/ has_handles k
                     | NONE => F)
    | _ => F
End

(* After a send on a channel of capacity 0, a thread waits until its message is taken, or the receiving end is gone. *)
Definition wait_ok_def:
  wait_ok sy i t <=>
    case t.wait of NONE => T | SOME c => ~tx_held sy i c \/ sv sy c <= rv sy c \/ gone sy c
End

(* A running thread can move unless it waits; a stopped one moves once more, to let go of what it holds. Waiting spends no fuel. *)
Definition enabled_def:
  enabled cfg sy i <=>
    case sy.th i of
    | NONE => F
    | SOME t => if t.st.stat = Running then wait_ok sy i t /\ ~blocked cfg sy i t else has_handles t
End

(* ---- Thread operations ---- *)

Definition err_def:
  err : word64 = UINT_MAXw
End

(* A handed-over block, once the sender's copy is overwritten: the bytes of the Undefined word, again and again. *)
Definition poison_def:
  poison n = GENLIST (\k. byte_of undefined_word (k MOD 8)) n
End

(* n words, little-endian, from address a. *)
Definition words_at_def:
  words_at m a n = GENLIST (\k. load_le m (a + 8 * k) 8) n
End

Definition stat_code_def:
  stat_code Running = 0w : word64 /\ stat_code (Halted v) = 1w /\
  stat_code (Trapped BadPc) = 2w /\ stat_code (Trapped Illegal) = 3w /\ stat_code (Trapped MemFault) = 4w /\
  stat_code (Trapped DivZero) = 5w /\ stat_code (Trapped BadCap) = 6w /\ stat_code OutOfFuel = 7w /\
  stat_code (Trapped IoTooLarge) = 8w /\ stat_code (Trapped HostFault) = 9w
End

Definition halt_val_def:
  halt_val (Halted v) = v /\ halt_val _ = 0w : word64
End

(* Finish an operation: the registers r and memory m it leaves, and on to the next instruction. *)
Definition fin_def:
  fin (t : 'w thr) s1 r m = t with st := goto t.pg r m s1 (s1.pc + 1)
End

Definition ret_def:
  ret t s1 v = fin t s1 (set_reg s1.regs 0 v) s1.mem
End

Definition ret2_def:
  ret2 t s1 v u = fin t s1 (set_reg (set_reg s1.regs 0 v) 1 u) s1.mem
End

(* The input bytes [r1, r1 + r2) and the output room [r3, r3 + r4), checked as hostio checks them. *)
Definition in_trap_def:
  in_trap p s1 =
    if ~in_bounds p (w2n (s1.regs 1)) (w2n (s1.regs 2)) then SOME MemFault
    else if p.io_cap < w2n (s1.regs 2) then SOME IoTooLarge
    else NONE
End

Definition out_trap_def:
  out_trap p s1 =
    if ~in_bounds p (w2n (s1.regs 3)) (w2n (s1.regs 4)) then SOME MemFault
    else if p.io_cap < w2n (s1.regs 4) then SOME IoTooLarge
    else NONE
End

Definition in_bytes_def:
  in_bytes s1 = read_bytes s1.mem (w2n (s1.regs 1)) (w2n (s1.regs 2))
End

(* The sender appends m to the log. If the receiving end is gone, the message is never taken. *)
Definition sent_side_def:
  sent_side sy c m = (THE (sy.cs c)) with <| sent := sv sy c + 1 ; log := (sv sy c =+ m) (logof sy c) |>
End

Definition send_eff_def:
  send_eff sy i c m (t : 'w thr) =
    <| eth := [(i, SOME (if capof sy c = 0 then t with wait := SOME c else t))] ;
       ecs := [(c, SOME (sent_side sy c m))] ; ecr := [] |>
End

(* The ends a spawn hands its child: distinct handles, each held. *)
Definition can_move_def:
  can_move sy i t hl <=>
    ALL_DISTINCT hl /\
    EVERY (\h. case t.hs h of
               | NONE => F
               | SOME (Tx c) => tx_held sy i c
               | SOME (Rx c) => rx_held sy i c
               | SOME (Shr n bs) => T) hl
End

Definition txs_def:
  txs (Tx c :: l) = c :: txs l /\ txs (_ :: l) = txs l /\ txs [] = []
End

Definition rxs_def:
  rxs (Rx c :: l) = c :: rxs l /\ rxs (_ :: l) = rxs l /\ rxs [] = []
End

(* r5 is where the child starts. The input is words: the child's fuel, taken from the parent's, then the parent's handles to hand
   over, which become the child's handles 0, 1, ... The child has the parent's program, zeroed registers and memory, and the next
   name from the parent's counter, which the parent gets back in r0. *)
Definition spawn_eff_def:
  spawn_eff cfg sy i (t : 'w thr) s1 =
    let n = w2n (s1.regs 2) ; ws = words_at s1.mem (w2n (s1.regs 1)) (n DIV 8) ;
        entry = w2n (s1.regs 5) ; kid = i ++ [t.cnt] in
    if n MOD 8 <> 0 \/ n < 8 then own i (ret t s1 err) else
    let f = w2n (HD ws) ; hl = MAP w2n (TL ws) in
    if ~can_move sy i t hl \/ s1.fuel < f \/ t.pg.code_len <= entry \/ sy.th kid <> NONE then own i (ret t s1 err) else
    let mv = MAP (\h. THE (t.hs h)) hl ; ww = cfg.wsplit t.wld ;
        child = <| pg := t.pg ;
                   st := <| regs := K 0w ; mem := K 0w ; pc := entry ; fuel := f ; stat := Running |> ;
                   wld := SND ww ; hs := (\j. if j < LENGTH hl then SOME (EL j mv) else NONE) ;
                   cnt := LENGTH hl ; wait := NONE |> ;
        parent = (ret t (s1 with fuel := s1.fuel - f) (n2w t.cnt)) with
                   <| wld := FST ww ; hs := (\h. if MEM h hl then NONE else t.hs h) ; cnt := t.cnt + 1 |> in
    <| eth := [(i, SOME parent); (kid, SOME child)] ;
       ecs := MAP (\c. (c, SOME ((THE (sy.cs c)) with tx := Held kid))) (txs mv) ;
       ecr := MAP (\c. (c, SOME ((THE (sy.cr c)) with rx := Held kid))) (rxs mv) |>
End

(* One thread operation, by thread i, whose record is t and whose fuel is already paid in s1. Registers: a handle or child number in
   r1 for host-shaped operations and in r5 for hostio-shaped ones; input bytes [r1, r1 + r2); output room [r3, r3 + r4); the answer in
   r0, and for a receive or a join in r1 too. A refused operation answers err and changes nothing else. *)
Definition op_eff_def:
  op_eff cfg sy i op (t : 'w thr) s1 =
    let r = s1.regs ; trapped e = own i (t with st := s1 with stat := Trapped e) in
    case op of
    | TChan =>
        let c = i ++ [t.cnt] in
        if sy.cs c <> NONE \/ sy.cr c <> NONE then own i (ret t s1 err) else
        <| eth := [(i, SOME ((ret t s1 (n2w t.cnt)) with <| hs := (t.cnt =+ SOME (Tx c)) ((t.cnt + 1 =+ SOME (Rx c)) t.hs) ;
                                                           cnt := t.cnt + 2 |>))] ;
           ecs := [(c, SOME <| cap := w2n (r 1) ; sent := 0 ; log := (\n. MBytes []) ; tx := Held i |>)] ;
           ecr := [(c, SOME <| recvd := 0 ; rx := Held i |>)] |>
    | TSend mv =>
        (case in_trap t.pg s1 of
         | SOME e => trapped e
         | NONE =>
           case t.hs (w2n (r 5)) of
           | SOME (Tx c) =>
               if ~tx_held sy i c then own i (ret t s1 err) else
               (* A hand-over overwrites the sender's copy with the Undefined word. *)
               let m' = if mv then write_bytes s1.mem (w2n (r 1)) (poison (w2n (r 2))) else s1.mem in
               send_eff sy i c (MBytes (in_bytes s1)) (fin t s1 (set_reg r 0 0w) m')
           | _ => own i (ret t s1 err))
    | TSendShr =>
        (case (t.hs (w2n (r 1)), t.hs (w2n (r 2))) of
         | (SOME (Tx c), SOME (Shr n bs)) =>
             if ~tx_held sy i c then own i (ret t s1 err) else
             send_eff sy i c (MShr n bs) ((ret t s1 0w) with hs := (w2n (r 2) =+ NONE) t.hs)
         | _ => own i (ret t s1 err))
    | TRecv =>
        (case out_trap t.pg s1 of
         | SOME e => trapped e
         | NONE =>
           case t.hs (w2n (r 5)) of
           | SOME (Rx c) =>
               if ~rx_held sy i c then own i (ret t s1 err) else
               let taken = [(c, SOME ((THE (sy.cr c)) with recvd := rv sy c + 1))] in
               (case logof sy c (rv sy c) of
                | MBytes bs =>
                    if w2n (r 4) < LENGTH bs then own i (ret2 t s1 2w (n2w (LENGTH bs))) else
                    <| eth := [(i, SOME (fin t s1 (set_reg (set_reg r 0 0w) 1 (n2w (LENGTH bs)))
                                                 (write_bytes s1.mem (w2n (r 3)) bs)))] ;
                       ecs := [] ; ecr := taken |>
                | MShr n bs =>
                    <| eth := [(i, SOME ((ret2 t s1 1w (n2w t.cnt)) with <| hs := (t.cnt =+ SOME (Shr n bs)) t.hs ;
                                                                          cnt := t.cnt + 1 |>))] ;
                       ecs := [] ; ecr := taken |>)
           | _ => own i (ret t s1 err))
    | TSpawn =>
        (case in_trap t.pg s1 of
         | SOME e => trapped e
         | NONE => spawn_eff cfg sy i t s1)
    | TJoin =>
        let kid = i ++ [w2n (r 1)] in
        (case sy.th kid of
         | SOME k => <| eth := [(i, SOME (ret2 t s1 (halt_val k.st.stat) (stat_code k.st.stat))); (kid, NONE)] ;
                        ecs := [] ; ecr := [] |>
         | NONE => own i (ret2 t s1 err err))
    | TShare =>
        (case in_trap t.pg s1 of
         | SOME e => trapped e
         | NONE =>
           own i ((ret t s1 (n2w t.cnt)) with <| hs := (t.cnt =+ SOME (Shr (i ++ [t.cnt]) (in_bytes s1))) t.hs ;
                                                 cnt := t.cnt + 1 |>))
    | TRead =>
        (case out_trap t.pg s1 of
         | SOME e => trapped e
         | NONE =>
           case t.hs (w2n (r 5)) of
           | SOME (Shr n bs) =>
               let out = TAKE (w2n (r 4)) (DROP (w2n (r 1)) bs) in
               own i (fin t s1 (set_reg (set_reg r 0 (n2w (LENGTH bs))) 1 (n2w (LENGTH out)))
                               (write_bytes s1.mem (w2n (r 3)) out))
           | _ => own i (ret t s1 err))
    | TClone =>
        (case t.hs (w2n (r 1)) of
         | SOME (Shr n bs) =>
             own i ((ret t s1 (n2w t.cnt)) with <| hs := (t.cnt =+ SOME (Shr n bs)) t.hs ; cnt := t.cnt + 1 |>)
         | _ => own i (ret t s1 err))
    | TDrop =>
        let t' = (ret t s1 0w) with hs := (w2n (r 1) =+ NONE) t.hs in
        (case t.hs (w2n (r 1)) of
         | SOME (Tx c) =>
             if tx_held sy i c then <| eth := [(i, SOME t')] ; ecs := [(c, SOME ((THE (sy.cs c)) with tx := Gone))] ; ecr := [] |>
             else own i t'
         | SOME (Rx c) =>
             if rx_held sy i c then <| eth := [(i, SOME t')] ; ecs := [] ; ecr := [(c, SOME ((THE (sy.cr c)) with rx := Gone))] |>
             else own i t'
         | SOME (Shr n bs) => own i t'
         | NONE => own i (ret t s1 err))
End

(* A stopped thread lets go of everything it holds, in one step: its channel ends go, and its blocks lose a holder. *)
Definition handle_objs_def:
  handle_objs t = MAP (\h. THE (t.hs h)) (FILTER (\h. t.hs h <> NONE) (COUNT_LIST t.cnt))
End

Definition release_eff_def:
  release_eff sy i (t : 'w thr) =
    let os = handle_objs t in
    <| eth := [(i, SOME (t with hs := \h. NONE))] ;
       ecs := MAP (\c. (c, SOME ((THE (sy.cs c)) with tx := Gone))) (FILTER (tx_held sy i) (txs os)) ;
       ecr := MAP (\c. (c, SOME ((THE (sy.cr c)) with rx := Gone))) (FILTER (rx_held sy i) (rxs os)) |>
End

(* What one step of thread i does, when it can move. *)
Definition step_eff_def:
  step_eff cfg sy i =
    let t0 = THE (sy.th i) in
    if t0.st.stat <> Running then release_eff sy i t0 else
    let t = t0 with wait := NONE ; p = t.pg ; s = t.st in
    case thread_op cfg p s of
    | SOME op => op_eff cfg sy i op t (s with fuel := s.fuel - step_cost p s.pc)
    | NONE => let sw = step cfg.fo cfg.host p s t.wld in own i (t with <| st := FST sw ; wld := SND sw |>)
End

(* One step of thread i, or nothing if it cannot move. *)
Definition tstep_def:
  tstep cfg sy i = if enabled cfg sy i then apply_eff (step_eff cfg sy i) sy else sy
End

Definition trun_def:
  trun cfg [] sy = sy /\
  trun cfg (i :: is) sy = trun cfg is (tstep cfg sy i)
End

(* An ending: no thread can move. Every thread has stopped and let go, or waits for something no other thread will do: a deadlock,
   which is an ending of the whole system, not a hang. *)
Definition final_def:
  final cfg sy <=> !i. ~enabled cfg sy i
End

Definition deadlocked_def:
  deadlocked cfg sy <=> final cfg sy /\ ?i t. sy.th i = SOME t /\ t.st.stat = Running
End

(* ==== Updates ==== *)

Theorem upds_alookup:
  !l f x. upds l f x = case ALOOKUP l x of SOME v => v | NONE => f x
Proof
  Induct >- simp[upds_def] >> Cases >> rw[upds_def, ALOOKUP_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem upds_commute:
  (!x. MEM x (MAP FST l1) ==> ~MEM x (MAP FST l2)) ==> upds l1 (upds l2 f) = upds l2 (upds l1 f)
Proof
  rw[FUN_EQ_THM, upds_alookup] >> Cases_on `ALOOKUP l1 x` >> Cases_on `ALOOKUP l2 x` >> simp[] >>
  imp_res_tac ALOOKUP_MEM >> gvs[MEM_MAP] >> metis_tac[pairTheory.FST]
QED

Theorem apply_eff_commute:
  (!k. MEM k (MAP FST e1.eth) ==> ~MEM k (MAP FST e2.eth)) /\
  (!c. MEM c (MAP FST e1.ecs) ==> ~MEM c (MAP FST e2.ecs)) /\
  (!c. MEM c (MAP FST e1.ecr) ==> ~MEM c (MAP FST e2.ecr)) ==>
  apply_eff e1 (apply_eff e2 sy) = apply_eff e2 (apply_eff e1 sy)
Proof
  rw[apply_eff_def, tsys_component_equality] >> irule upds_commute >> metis_tac[]
QED

Theorem snoc_11:
  (i ++ [n] = j ++ [m]) <=> i = j /\ n = m
Proof
  rewrite_tac[GSYM SNOC_APPEND, SNOC_11] >> metis_tac[]
QED

Theorem mem_txs:
  !l c. MEM c (txs l) <=> MEM (Tx c) l
Proof
  Induct >> simp[txs_def] >> Cases >> simp[txs_def]
QED

Theorem mem_rxs:
  !l c. MEM c (rxs l) <=> MEM (Rx c) l
Proof
  Induct >> simp[rxs_def] >> Cases >> simp[rxs_def]
QED

Theorem can_move_tx:
  can_move sy i t hl /\ MEM (Tx c) (MAP (\h. THE (t.hs h)) hl) ==> tx_held sy i c
Proof
  rw[can_move_def, EVERY_MEM, MEM_MAP] >> first_x_assum drule >> Cases_on `t.hs h` >> gvs[]
QED

Theorem can_move_rx:
  can_move sy i t hl /\ MEM (Rx c) (MAP (\h. THE (t.hs h)) hl) ==> rx_held sy i c
Proof
  rw[can_move_def, EVERY_MEM, MEM_MAP] >> first_x_assum drule >> Cases_on `t.hs h` >> gvs[]
QED

(* ==== A step writes only what its thread owns ==== *)

(* A new owner of an end is the thread itself or a child it is making. *)
Definition new_owner_def:
  new_owner sy i ow <=> !n. ow = Held n ==> n = i \/ ?m. n = i ++ [m] /\ sy.th n = NONE
End

(* What thread i may write: its own record, a child it makes or one it joins, and the halves of channels it holds or makes. Sent
   messages are only appended, and taken ones only counted up. *)
Definition eff_ok_def:
  eff_ok i sy e <=>
    (!k v. MEM (k, v) e.eth ==>
           (k = i /\ v <> NONE /\ sy.th i <> NONE /\ (!r. sy.th i = SOME r ==> r.st.stat = Running \/ has_handles r)) \/
           (?m. k = i ++ [m] /\
                ((sy.th k = NONE /\ ?r. v = SOME r /\ r.st.stat = Running) \/
                 (v = NONE /\ ?r. sy.th k = SOME r /\ r.st.stat <> Running /\ ~has_handles r)))) /\
    (!c v. MEM (c, v) e.ecs ==>
           ?k'. v = SOME k' /\ new_owner sy i k'.tx /\
                ((tx_held sy i c /\ ?k. sy.cs c = SOME k /\ k.sent <= k'.sent /\ !x. x < k.sent ==> k'.log x = k.log x) \/
                 (?m. c = i ++ [m] /\ sy.cs c = NONE))) /\
    (!c v. MEM (c, v) e.ecr ==>
           ?k'. v = SOME k' /\ new_owner sy i k'.rx /\
                ((rx_held sy i c /\ ?k. sy.cr c = SOME k /\ k.recvd <= k'.recvd) \/
                 (?m. c = i ++ [m] /\ sy.cr c = NONE)))
End

Theorem eff_ok_own:
  sy.th i = SOME r /\ (r.st.stat = Running \/ has_handles r) ==> eff_ok i sy (own i t)
Proof
  rw[eff_ok_def, own_def] >> simp[]
QED

Theorem eff_ok_send:
  sy.th i = SOME r /\ r.st.stat = Running /\ tx_held sy i c ==> eff_ok i sy (send_eff sy i c m t)
Proof
  rw[eff_ok_def, send_eff_def] >> Cases_on `sy.cs c` >>
  gvs[tx_held_def, sent_side_def, sv_def, logof_def, new_owner_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem eff_ok_spawn:
  sy.th i = SOME r /\ r.st.stat = Running ==> eff_ok i sy (spawn_eff cfg sy i t s1)
Proof
  strip_tac >> simp[spawn_eff_def] >> rw[] >> TRY (irule eff_ok_own >> metis_tac[] >> NO_TAC) >>
  qmatch_goalsub_abbrev_tac `MAP w2n (TL ws)` >> qabbrev_tac `hl = MAP w2n (TL ws)` >>
  rw[eff_ok_def, MEM_MAP, mem_txs, mem_rxs] >> gvs[] >>
  TRY (gvs[new_owner_def] >> NO_TAC) >>
  TRY (`MEM (Tx c) (MAP (\h. THE (t.hs h)) hl)` by (simp[MEM_MAP] >> metis_tac[]) >>
       drule_all can_move_tx >> rw[tx_held_def] >> Cases_on `sy.cs c` >> gvs[] >> NO_TAC) >>
  `MEM (Rx c) (MAP (\h. THE (t.hs h)) hl)` by (simp[MEM_MAP] >> metis_tac[]) >>
  drule_all can_move_rx >> rw[rx_held_def] >> Cases_on `sy.cr c` >> gvs[]
QED

Theorem step_eff_ok:
  enabled cfg sy i ==> eff_ok i sy (step_eff cfg sy i)
Proof
  simp[enabled_def] >> CASE_TAC >> simp[step_eff_def] >> rename1 `sy.th i = SOME t0` >>
  reverse (Cases_on `t0.st.stat = Running`) >> simp[]
  >- (rw[release_eff_def, eff_ok_def, MEM_MAP, MEM_FILTER] >> gvs[tx_held_def, rx_held_def, new_owner_def] >>
      every_case_tac >> gvs[]) >>
  strip_tac >> CASE_TAC >- (irule eff_ok_own >> simp[]) >>
  rename1 `thread_op cfg _ _ = SOME op` >> Cases_on `op` >> simp[op_eff_def] >>
  rpt (TOP_CASE_TAC >> gvs[eff_ok_own, eff_ok_send, eff_ok_spawn]) >>
  rw[eff_ok_def] >> gvs[blocked_def, rx_held_def, tx_held_def, new_owner_def, rv_def] >>
  every_case_tac >> gvs[]
QED

(* ==== What one thread reads of the others only grows ==== *)

Definition agree_def:
  agree i sy S' <=>
    S'.th i = sy.th i /\
    (!n. S'.th (i ++ [n]) = NONE <=> sy.th (i ++ [n]) = NONE) /\
    (!n r. sy.th (i ++ [n]) = SOME r /\ r.st.stat <> Running /\ ~has_handles r ==> S'.th (i ++ [n]) = SOME r) /\
    (!c. tx_held S' i c <=> tx_held sy i c) /\
    (!c. rx_held S' i c <=> rx_held sy i c) /\
    (!c. tx_held sy i c ==> S'.cs c = sy.cs c) /\
    (!c. rx_held sy i c ==> S'.cr c = sy.cr c) /\
    (!c. rx_held sy i c ==> sv sy c <= sv S' c /\ !x. x < sv sy c ==> logof S' c x = logof sy c x) /\
    (!c. tx_held sy i c ==> rv sy c <= rv S' c /\ (gone sy c ==> gone S' c)) /\
    (!n. (S'.cs (i ++ [n]) = NONE <=> sy.cs (i ++ [n]) = NONE) /\ (S'.cr (i ++ [n]) = NONE <=> sy.cr (i ++ [n]) = NONE))
End

Theorem enabled_th:
  enabled cfg sy i ==> ?r. sy.th i = SOME r /\ (r.st.stat = Running \/ has_handles r)
Proof
  rw[enabled_def] >> Cases_on `sy.th i` >> gvs[] >> Cases_on `x.st.stat = Running` >> gvs[]
QED

Theorem enabled_some:
  enabled cfg sy i ==> ?r. sy.th i = SOME r
Proof
  metis_tac[enabled_th]
QED

Theorem not_held_owner:
  eff_ok j sy e /\ i <> j /\ sy.th i <> NONE /\ MEM (c, SOME k') e.ecs ==> k'.tx <> Held i
Proof
  rw[eff_ok_def] >> first_x_assum drule >> rw[new_owner_def] >> strip_tac >> gvs[] >> res_tac >> gvs[]
QED

Theorem not_held_owner_r:
  eff_ok j sy e /\ i <> j /\ sy.th i <> NONE /\ MEM (c, SOME k') e.ecr ==> k'.rx <> Held i
Proof
  rw[eff_ok_def] >> last_x_assum drule >> rw[new_owner_def] >> strip_tac >> gvs[] >> res_tac >> gvs[]
QED

Theorem agree_eff:
  eff_ok j sy e /\ i <> j /\ enabled cfg sy i ==> agree i sy (apply_eff e sy)
Proof
  strip_tac >> drule enabled_th >> strip_tac >>
  `!k v. MEM (k, v) e.eth ==>
         (k = j /\ v <> NONE /\ sy.th j <> NONE /\ (!r. sy.th j = SOME r ==> r.st.stat = Running \/ has_handles r)) \/
         (?m. k = j ++ [m] /\ ((sy.th k = NONE /\ ?r. v = SOME r /\ r.st.stat = Running) \/
                                (v = NONE /\ ?r. sy.th k = SOME r /\ r.st.stat <> Running /\ ~has_handles r)))`
    by fs[eff_ok_def] >>
  `!c v. MEM (c, v) e.ecs ==>
         ?k'. v = SOME k' /\ new_owner sy j k'.tx /\
              ((tx_held sy j c /\ ?k. sy.cs c = SOME k /\ k.sent <= k'.sent /\ !x. x < k.sent ==> k'.log x = k.log x) \/
               (?m. c = j ++ [m] /\ sy.cs c = NONE))` by fs[eff_ok_def] >>
  `!c v. MEM (c, v) e.ecr ==>
         ?k'. v = SOME k' /\ new_owner sy j k'.rx /\
              ((rx_held sy j c /\ ?k. sy.cr c = SOME k /\ k.recvd <= k'.recvd) \/
               (?m. c = j ++ [m] /\ sy.cr c = NONE))` by fs[eff_ok_def] >>
  `!k'. new_owner sy j k' ==> k' <> Held i` by (rw[new_owner_def] >> strip_tac >> gvs[]) >>
  rw[agree_def, apply_eff_def, upds_alookup, tx_held_def, rx_held_def, sv_def, rv_def, gone_def, logof_def] >>
  rpt (CASE_TAC >> gvs[]) >> imp_res_tac ALOOKUP_MEM >> res_tac >> gvs[snoc_11] >>
  rpt (CASE_TAC >> gvs[]) >> res_tac >> gvs[] >>
  TRY (Cases_on `k'.tx = Held i` >> gvs[tx_held_def, rx_held_def]) >>
  TRY (Cases_on `k'.rx = Held i` >> gvs[tx_held_def, rx_held_def])
QED

Theorem agree_enabled:
  agree i sy S' /\ enabled cfg sy i ==> enabled cfg S' i
Proof
  strip_tac >> drule enabled_some >> strip_tac >>
  `S'.th i = SOME r` by fs[agree_def] >>
  `tx_held S' i = tx_held sy i /\ rx_held S' i = rx_held sy i` by fs[agree_def, FUN_EQ_THM] >>
  `!c. tx_held sy i c ==> sv S' c = sv sy c /\ capof S' c = capof sy c /\ rv sy c <= rv S' c /\ (gone sy c ==> gone S' c)`
    by (rw[] >> fs[agree_def] >> res_tac >> simp[sv_def, capof_def]) >>
  `!c. rx_held sy i c ==> rv S' c = rv sy c /\ sv sy c <= sv S' c` by (rw[] >> fs[agree_def] >> res_tac >> simp[rv_def]) >>
  `!n. S'.th (i ++ [n]) = NONE <=> sy.th (i ++ [n]) = NONE` by fs[agree_def] >>
  `!n k. sy.th (i ++ [n]) = SOME k /\ k.st.stat <> Running /\ ~has_handles k ==> S'.th (i ++ [n]) = SOME k` by fs[agree_def] >>
  gvs[enabled_def] >> Cases_on `r.st.stat = Running` >> gvs[] >> conj_tac
  >- (gvs[wait_ok_def] >> Cases_on `r.wait` >> gvs[] >> Cases_on `tx_held sy i x` >> gvs[] >>
      first_x_assum drule >> strip_tac >> gvs[] >> decide_tac) >>
  gvs[blocked_def] >> Cases_on `thread_op cfg r.pg r.st` >> gvs[] >> rename1 `SOME op` >> Cases_on `op` >> gvs[] >>
  TRY (Cases_on `sy.th (i ++ [w2n (r.st.regs 1)])` >> gvs[]
       >- (`S'.th (i ++ [w2n (r.st.regs 1)]) = NONE` by metis_tac[] >> simp[])
       >- (`S'.th (i ++ [w2n (r.st.regs 1)]) = SOME x` by metis_tac[] >> simp[]) >> NO_TAC) >>
  gvs[send_blocked_def] >> every_case_tac >> gvs[] >> CCONTR_TAC >> gvs[] >>
  TRY (qpat_x_assum `!c. tx_held sy i c ==> _` drule >> strip_tac) >>
  TRY (qpat_x_assum `!c. rx_held sy i c ==> _` drule >> strip_tac) >>
  gvs[] >> decide_tac
QED

Theorem spawn_agree:
  (!hl. can_move S' i t hl <=> can_move sy i t hl) /\ (!n. S'.th (i ++ [n]) = NONE <=> sy.th (i ++ [n]) = NONE) /\
  (!c. tx_held sy i c ==> THE (S'.cs c) = THE (sy.cs c)) /\ (!c. rx_held sy i c ==> THE (S'.cr c) = THE (sy.cr c)) ==>
  spawn_eff cfg S' i t s1 = spawn_eff cfg sy i t s1
Proof
  rpt strip_tac >> simp[spawn_eff_def] >> rpt (IF_CASES_TAC >> gvs[]) >>
  simp[fetch "-" "eff_component_equality"] >> rw[MAP_EQ_f] >>
  TRY (rename1 `MEM c (txs _)` >> `tx_held sy i c` by (irule can_move_tx >> gvs[mem_txs] >> metis_tac[]) >> metis_tac[] >> NO_TAC) >>
  TRY (rename1 `MEM c (rxs _)` >> `rx_held sy i c` by (irule can_move_rx >> gvs[mem_rxs] >> metis_tac[]) >> metis_tac[] >> NO_TAC)
QED

Theorem agree_step_eff:
  agree i sy S' /\ enabled cfg sy i ==> step_eff cfg S' i = step_eff cfg sy i
Proof
  strip_tac >> drule enabled_some >> strip_tac >>
  `S'.th i = SOME r` by fs[agree_def] >>
  `tx_held S' i = tx_held sy i /\ rx_held S' i = rx_held sy i` by fs[agree_def, FUN_EQ_THM] >>
  `!c. tx_held sy i c ==> sv S' c = sv sy c /\ capof S' c = capof sy c /\ logof S' c = logof sy c /\
                         THE (S'.cs c) = THE (sy.cs c) /\ rv sy c <= rv S' c /\ (gone sy c ==> gone S' c)`
    by (rw[] >> fs[agree_def] >> res_tac >> simp[sv_def, capof_def, logof_def]) >>
  `!c. rx_held sy i c ==> rv S' c = rv sy c /\ THE (S'.cr c) = THE (sy.cr c) /\ sv sy c <= sv S' c /\
                         !x. x < sv sy c ==> logof S' c x = logof sy c x`
    by (rw[] >> fs[agree_def] >> res_tac >> simp[rv_def]) >>
  `!n. (S'.cs (i ++ [n]) = NONE <=> sy.cs (i ++ [n]) = NONE) /\ (S'.cr (i ++ [n]) = NONE <=> sy.cr (i ++ [n]) = NONE) /\
       (S'.th (i ++ [n]) = NONE <=> sy.th (i ++ [n]) = NONE)` by fs[agree_def] >>
  `!n k. sy.th (i ++ [n]) = SOME k /\ k.st.stat <> Running /\ ~has_handles k ==> S'.th (i ++ [n]) = SOME k`
    by fs[agree_def] >>
  `!hl. can_move S' i (r with wait := NONE) hl <=> can_move sy i (r with wait := NONE) hl` by simp[can_move_def] >>
  simp[step_eff_def] >> IF_CASES_TAC >> gvs[] >>
  TRY (simp[release_eff_def, fetch "-" "eff_component_equality"] >> rpt conj_tac >> irule MAP_CONG >> rw[MEM_FILTER] >>
       metis_tac[] >> NO_TAC) >>
  `~blocked cfg sy i r` by gvs[enabled_def] >>
  CASE_TAC >> simp[] >> rename1 `thread_op cfg _ _ = SOME op` >>
  Cases_on `op` >> simp[op_eff_def] >> rpt (CASE_TAC >> gvs[]) >>
  TRY (simp[send_eff_def, sent_side_def] >> res_tac >> gvs[] >> NO_TAC) >>
  TRY (gvs[blocked_def, AllCaseEqs()] >> res_tac >> gvs[] >> NO_TAC) >>
  irule spawn_agree >> rpt conj_tac >> metis_tac[]
QED

Theorem agree_step:
  agree i sy S' /\ enabled cfg sy i ==> enabled cfg S' i /\ step_eff cfg S' i = step_eff cfg sy i
Proof
  metis_tac[agree_enabled, agree_step_eff]
QED

(* ==== Steps of different threads commute ==== *)

Theorem tstep_eff:
  enabled cfg sy i ==> tstep cfg sy i = apply_eff (step_eff cfg sy i) sy
Proof
  simp[tstep_def]
QED

Theorem other_agree:
  i <> j /\ enabled cfg sy i /\ enabled cfg sy j ==> agree i sy (tstep cfg sy j)
Proof
  rw[tstep_def] >> metis_tac[agree_eff, step_eff_ok]
QED

Theorem enabled_persists:
  i <> j /\ enabled cfg sy i /\ enabled cfg sy j ==> enabled cfg (tstep cfg sy j) i
Proof
  metis_tac[other_agree, agree_step]
QED

Theorem keys_disjoint:
  eff_ok i sy e1 /\ eff_ok j sy e2 /\ i <> j ==>
  (!k. MEM k (MAP FST e1.eth) ==> ~MEM k (MAP FST e2.eth)) /\
  (!c. MEM c (MAP FST e1.ecs) ==> ~MEM c (MAP FST e2.ecs)) /\
  (!c. MEM c (MAP FST e1.ecr) ==> ~MEM c (MAP FST e2.ecr))
Proof
  rw[MEM_MAP] >> rpt strip_tac >> Cases_on `y` >> Cases_on `y'` >> gvs[eff_ok_def] >>
  res_tac >> gvs[snoc_11, tx_held_def, rx_held_def, AllCaseEqs()] >> res_tac >> gvs[]
QED

(* Two threads that can both move: taking one step of each, in either order, gives the same system, and the second can still move
   after the first has. *)
Theorem tstep_commute:
  i <> j /\ enabled cfg sy i /\ enabled cfg sy j ==>
  tstep cfg (tstep cfg sy j) i = tstep cfg (tstep cfg sy i) j /\ enabled cfg (tstep cfg sy j) i
Proof
  strip_tac >>
  `agree i sy (tstep cfg sy j) /\ agree j sy (tstep cfg sy i)` by metis_tac[other_agree] >>
  `enabled cfg (tstep cfg sy j) i /\ step_eff cfg (tstep cfg sy j) i = step_eff cfg sy i /\
   enabled cfg (tstep cfg sy i) j /\ step_eff cfg (tstep cfg sy i) j = step_eff cfg sy j` by metis_tac[agree_step] >>
  simp[] >>
  `tstep cfg (tstep cfg sy j) i = apply_eff (step_eff cfg sy i) (tstep cfg sy j) /\
   tstep cfg (tstep cfg sy i) j = apply_eff (step_eff cfg sy j) (tstep cfg sy i)` by metis_tac[tstep_eff] >>
  `tstep cfg sy j = apply_eff (step_eff cfg sy j) sy /\ tstep cfg sy i = apply_eff (step_eff cfg sy i) sy`
    by metis_tac[tstep_eff] >>
  simp[] >> irule apply_eff_commute >> metis_tac[keys_disjoint, step_eff_ok]
QED

(* ==== Kahn's rule: the same ending on every schedule ==== *)

Theorem trun_final:
  !l sy. final cfg sy ==> trun cfg l sy = sy
Proof
  Induct >> rw[trun_def, tstep_def] >> fs[final_def]
QED

Theorem pull_step:
  !l sy i. enabled cfg sy i /\ final cfg (trun cfg l sy) ==> ?l'. trun cfg l sy = trun cfg l' (tstep cfg sy i)
Proof
  Induct >- (rw[trun_def, final_def] >> metis_tac[]) >>
  rw[trun_def] >> Cases_on `h = i` >- (qexists_tac `l` >> simp[]) >>
  Cases_on `enabled cfg sy h`
  >- (`enabled cfg (tstep cfg sy h) i` by metis_tac[enabled_persists] >>
      first_x_assum (qspecl_then [`tstep cfg sy h`, `i`] mp_tac) >> simp[] >> strip_tac >>
      qexists_tac `h :: l'` >> simp[trun_def] >> metis_tac[tstep_commute])
  >- (`tstep cfg sy h = sy` by simp[tstep_def] >> gvs[])
QED

(* Every schedule that reaches an ending, every thread stopped or waiting, reaches the same one: the same threads in the same states,
   with the same messages, whichever core was faster. *)
Theorem kahn_determinism:
  !l1 l2 sy. final cfg (trun cfg l1 sy) /\ final cfg (trun cfg l2 sy) ==> trun cfg l1 sy = trun cfg l2 sy
Proof
  Induct >- (rw[trun_def] >> metis_tac[trun_final]) >>
  rw[trun_def] >> Cases_on `enabled cfg sy h`
  >- (qspecl_then [`l2`, `sy`, `h`] mp_tac pull_step >> simp[] >> strip_tac >> gvs[])
  >- (`tstep cfg sy h = sy` by simp[tstep_def] >> gvs[])
QED

(* ==== A thread that does no thread operation runs as the machine ==== *)

Theorem tstep_plain:
  sy.th i = SOME t /\ t.st.stat = Running /\ t.wait = NONE /\ thread_op cfg t.pg t.st = NONE ==>
  (tstep cfg sy i).th i = SOME (t with <| st := FST (step cfg.fo cfg.host t.pg t.st t.wld) ;
                                         wld := SND (step cfg.fo cfg.host t.pg t.st t.wld) |>)
Proof
  rw[tstep_def, enabled_def, wait_ok_def, blocked_def, step_eff_def, own_def, apply_eff_def, upds_def,
     combinTheory.APPLY_UPDATE_THM] >>
  `t with wait := NONE = t` by simp[thr_component_equality] >> gvs[] >> simp[thr_component_equality]
QED

(* ==== Level 3: a handed-over block reads as Undefined to its sender ==== *)

Theorem load_le_shift_gen:
  !n m a b. load_le m (a + b) n = load_le (\x. m (a + x)) b n
Proof
  Induct >> rw[load_le_def] >> first_x_assum (qspecl_then [`m`, `a`, `b + 1`] mp_tac) >> simp[]
QED

Theorem load_le_shift:
  !n m a. load_le m a n = load_le (\x. m (a + x)) 0 n
Proof
  rpt gen_tac >> qspecl_then [`n`, `m`, `a`, `0`] mp_tac load_le_shift_gen >> simp[]
QED

Theorem load_le_ext:
  !n m m' a. (!k. k < n ==> m (a + k) = m' (a + k)) ==> load_le m a n = load_le m' a n
Proof
  Induct >> rw[load_le_def] >>
  `m a = m' a` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  `load_le m (a + 1) n = load_le m' (a + 1) n`
    by (first_x_assum irule >> rw[] >> first_x_assum (qspec_then `SUC k` mp_tac) >> simp[arithmeticTheory.ADD1]) >>
  pop_assum SUBST1_TAC >> pop_assum SUBST1_TAC >> REFL_TAC
QED

(* Any aligned 64-bit read of a handed-over block, by the thread that sent it, gives the Undefined word. *)
Theorem move_reads_undefined:
  8 * q + 8 <= n ==> load_le (write_bytes m a (poison n)) (a + 8 * q) 8 = undefined_word
Proof
  strip_tac >> once_rewrite_tac[load_le_shift] >>
  `load_le (\x. write_bytes m a (poison n) (a + 8 * q + x)) 0 8 = load_le (\x. byte_of undefined_word x) 0 8`
    by (irule load_le_ext >> rw[write_bytes_def, poison_def, EL_GENLIST] >>
        `(8 * q + k) MOD 8 = k` by (qspecl_then [`8`, `k`] mp_tac arithmeticTheory.MOD_MULT >> simp[]) >> simp[]) >>
  simp[] >> EVAL_TAC
QED

(* A hand-over: the message carries the block's bytes as they were, and the sender's copy is overwritten with the Undefined word. *)
Theorem move_poisons:
  enabled cfg sy i /\ sy.th i = SOME t /\ thread_op cfg t.pg t.st = SOME (TSend T) /\
  in_trap t.pg t.st = NONE /\ t.hs (w2n (t.st.regs 5)) = SOME (Tx c) /\ tx_held sy i c ==>
  ?t'. (tstep cfg sy i).th i = SOME t' /\
       t'.st.mem = write_bytes t.st.mem (w2n (t.st.regs 1)) (poison (w2n (t.st.regs 2))) /\
       (tstep cfg sy i).cs c = SOME (sent_side sy c (MBytes (read_bytes t.st.mem (w2n (t.st.regs 1)) (w2n (t.st.regs 2)))))
Proof
  rw[tstep_def, step_eff_def] >>
  `t.st.stat = Running` by gvs[thread_op_def, AllCaseEqs()] >>
  `in_trap t.pg (t.st with fuel := t.st.fuel - step_cost t.pg t.st.pc) = NONE` by gvs[in_trap_def] >>
  simp[op_eff_def, send_eff_def, apply_eff_def, upds_def, combinTheory.APPLY_UPDATE_THM, in_bytes_def, fin_def] >>
  rw[]
QED


(* ==== Level 2: a block nobody holds is never held again ==== *)

Definition held_th_def:
  held_th sy n <=> ?t r h bs. sy.th t = SOME r /\ r.hs h = SOME (Shr n bs)
End

Definition held_msg_def:
  held_msg sy n <=> ?c k x bs. sy.cs c = SOME k /\ ~gone sy c /\ rv sy c <= x /\ x < k.sent /\ k.log x = MShr n bs
End

(* Block n is held through a handle, or by a message still to be taken by a receiving end that is not gone. *)
Definition holds_def:
  holds sy n <=> held_th sy n \/ held_msg sy n
End

(* What a step of thread i keeps, for block n: every handle to n it writes was held before or names a block it makes, a receiving end
   it leaves not gone was not gone and has taken no fewer messages, and a log it writes only appends, with n only where n was held. *)
Definition keeps_def:
  keeps sy i e n <=>
    (!k r h bs. MEM (k, SOME r) e.eth /\ r.hs h = SOME (Shr n bs) ==>
                holds sy n \/ ?t. sy.th i = SOME t /\ n = i ++ [t.cnt]) /\
    (!c. ~gone (apply_eff e sy) c ==> ~gone sy c /\ rv sy c <= rv (apply_eff e sy) c) /\
    (!c k'. (apply_eff e sy).cs c = SOME k' ==>
            (sy.cs c = NONE /\ !x m bs. k'.log x <> MShr m bs) \/
            (?k. sy.cs c = SOME k /\ k.sent <= k'.sent /\ (!x. x < k.sent ==> k'.log x = k.log x) /\
                 (!x bs. k.sent <= x /\ x < k'.sent /\ k'.log x = MShr n bs ==> held_th sy n)))
End

Theorem th_apply:
  (apply_eff e sy).th t = SOME r ==> MEM (t, SOME r) e.eth \/ sy.th t = SOME r
Proof
  rw[apply_eff_def, upds_alookup] >> gvs[AllCaseEqs()] >> imp_res_tac ALOOKUP_MEM >> simp[]
QED

Theorem keeps_holds:
  keeps sy i e n /\ holds (apply_eff e sy) n ==> holds sy n \/ ?t. sy.th i = SOME t /\ n = i ++ [t.cnt]
Proof
  strip_tac >> qpat_x_assum `holds _ _` (strip_assume_tac o REWRITE_RULE [holds_def])
  >- (gvs[held_th_def, keeps_def] >> drule th_apply >> strip_tac
      >- (first_x_assum drule_all >> simp[])
      >- (disj1_tac >> simp[holds_def, held_th_def] >> disj1_tac >> qexistsl_tac [`t`, `r`, `h`, `bs`] >> simp[])) >>
  gvs[held_msg_def, keeps_def] >>
  `~gone sy c /\ rv sy c <= rv (apply_eff e sy) c` by (first_x_assum drule >> simp[]) >>
  qpat_x_assum `!c k'. (apply_eff e sy).cs c = SOME k' ==> _` (qspecl_then [`c`, `k`] mp_tac) >> simp[] >> strip_tac
  >- (first_x_assum (qspecl_then [`x`, `n`, `bs`] mp_tac) >> simp[]) >>
  disj1_tac >> simp[holds_def] >> Cases_on `x < k'.sent`
  >- (disj2_tac >> simp[held_msg_def] >> `k'.log x = MShr n bs` by metis_tac[] >> `rv sy c <= x` by decide_tac >>
      qexistsl_tac [`c`, `k'`, `x`, `bs`] >> simp[])
  >- (disj1_tac >> first_x_assum irule >> qexistsl_tac [`bs`, `x`] >> gvs[])
QED

Theorem upds_map:
  !l. upds (MAP (\c. (c, f c)) l) g x = if MEM x l then f x else g x
Proof
  Induct >> rw[upds_def, combinTheory.APPLY_UPDATE_THM] >> gvs[]
QED

Theorem can_move_el:
  can_move sy i t hl /\ j < LENGTH hl ==> t.hs (EL j hl) = SOME (THE (t.hs (EL j hl)))
Proof
  rw[can_move_def, EVERY_EL] >> first_x_assum drule >> Cases_on `t.hs (EL j hl)` >> simp[]
QED

Theorem keeps_own:
  (!h bs. t.hs h = SOME (Shr n bs) ==> holds sy n \/ ?t0. sy.th i = SOME t0 /\ n = i ++ [t0.cnt]) ==>
  keeps sy i (own i t) n
Proof
  strip_tac >> simp[keeps_def, own_def, apply_eff_def, upds_def] >> rw[gone_def, rv_def] >> gvs[] >> metis_tac[]
QED

Theorem keeps_send:
  tx_held sy i c /\ (!bs. m = MShr n bs ==> held_th sy n) /\
  (!h bs. t.hs h = SOME (Shr n bs) ==> holds sy n \/ ?t0. sy.th i = SOME t0 /\ n = i ++ [t0.cnt]) ==>
  keeps sy i (send_eff sy i c m t) n
Proof
  strip_tac >> `?k. sy.cs c = SOME k` by (gvs[tx_held_def] >> Cases_on `sy.cs c` >> gvs[]) >>
  simp[keeps_def, send_eff_def, apply_eff_def, upds_def] >> rpt conj_tac
  >- (rw[] >> Cases_on `capof sy c = 0` >> gvs[] >> metis_tac[])
  >- simp[gone_def, rv_def]
  >- (rw[combinTheory.APPLY_UPDATE_THM] >> gvs[sent_side_def, sv_def, logof_def, combinTheory.APPLY_UPDATE_THM] >>
      rw[] >> gvs[] >> metis_tac[])
QED

Theorem keeps_spawn:
  sy.th i = SOME t0 /\ t.hs = t0.hs /\ t.cnt = t0.cnt /\ (!h bs. t0.hs h = SOME (Shr n bs) ==> holds sy n) ==>
  keeps sy i (spawn_eff cfg sy i t s1) n
Proof
  strip_tac >> simp[spawn_eff_def] >> rw[] >> TRY (irule keeps_own >> simp[ret_def, fin_def] >> metis_tac[] >> NO_TAC) >>
  qabbrev_tac `ws = words_at s1.mem (w2n (s1.regs 1)) (w2n (s1.regs 2) DIV 8)` >> qabbrev_tac `hl = MAP w2n (TL ws)` >> gvs[] >>
  `0 < w2n (s1.regs 2) DIV 8` by simp[arithmeticTheory.X_LT_DIV] >>
  `LENGTH hl = LENGTH ws - 1` by simp[Abbr`hl`, Abbr`ws`, words_at_def, LENGTH_TL] >>
  simp[keeps_def, apply_eff_def, upds_def, upds_map, combinTheory.APPLY_UPDATE_THM, gone_def, rv_def] >> rw[] >> gvs[] >>
  TRY (metis_tac[] >> NO_TAC) >>
  TRY (`?k. sy.cs c = SOME k` by (`MEM (Tx c) (MAP (\h. THE (t.hs h)) hl)` by gvs[mem_txs] >> drule_all can_move_tx >> rw[tx_held_def] >> Cases_on `sy.cs c` >> gvs[]) >>
       gvs[] >> rw[] >> fs[] >> NO_TAC) >>
  TRY (`MEM (Rx c) (MAP (\h. THE (t.hs h)) hl)` by gvs[mem_rxs] >> drule_all can_move_rx >> rw[rx_held_def] >> Cases_on `sy.cr c` >> gvs[] >> NO_TAC) >>
  TRY (drule can_move_el >> disch_then (qspec_then `h` mp_tac) >> gvs[EL_MAP] >> metis_tac[] >> NO_TAC)
QED

Theorem release_keeps:
  sy.th i = SOME t0 /\ (!h bs. t0.hs h = SOME (Shr n bs) ==> holds sy n) ==> keeps sy i (release_eff sy i t0) n
Proof
  rpt strip_tac >>
  simp[keeps_def, release_eff_def, apply_eff_def, upds_def, upds_map, combinTheory.APPLY_UPDATE_THM, MEM_FILTER] >>
  rw[gone_def, rv_def] >> gvs[tx_held_def, rx_held_def, upds_map, MEM_FILTER] >> every_case_tac >> gvs[] >> rw[] >> fs[]
QED

Theorem recv_held:
  sy.cs c = SOME k /\ sy.cr c = SOME k' /\ k'.rx = Held i /\ k'.recvd < k.sent /\ k.log k'.recvd = MShr m bs ==> holds sy m
Proof
  rw[holds_def, held_msg_def, gone_def, rv_def] >> disj2_tac >> qexistsl_tac [`c`, `k`, `k'.recvd`, `bs`] >> simp[]
QED

Theorem step_eff_keeps:
  enabled cfg sy i ==> keeps sy i (step_eff cfg sy i) n
Proof
  strip_tac >> drule enabled_some >> strip_tac >> rename1 `sy.th i = SOME t0` >>
  `!h bs. t0.hs h = SOME (Shr n bs) ==> holds sy n` by (rw[holds_def, held_th_def] >> metis_tac[]) >>
  simp[step_eff_def] >> reverse (Cases_on `t0.st.stat = Running`) >> simp[]
  >> TRY (irule release_keeps >> metis_tac[] >> NO_TAC) >>
  `~blocked cfg sy i t0` by gvs[enabled_def] >>
  CASE_TAC >> TRY (irule keeps_own >> simp[] >> metis_tac[] >> NO_TAC) >>
  rename1 `thread_op cfg _ _ = SOME op` >> Cases_on `op` >> simp[op_eff_def] >>
  rpt (TOP_CASE_TAC >> gvs[]) >>
  TRY (irule keeps_own >> rw[ret_def, ret2_def, fin_def, combinTheory.APPLY_UPDATE_THM] >> gvs[] >>
       metis_tac[holds_def, held_th_def] >> NO_TAC) >>
  TRY (irule keeps_send >> rw[ret_def, fin_def, combinTheory.APPLY_UPDATE_THM] >> gvs[held_th_def] >>
       metis_tac[holds_def, held_th_def] >> NO_TAC) >>
  TRY (irule keeps_spawn >> simp[] >> metis_tac[] >> NO_TAC) >>
  simp[keeps_def, apply_eff_def, upds_def, combinTheory.APPLY_UPDATE_THM] >>
  rw[gone_def, rv_def, ret_def, ret2_def, fin_def, combinTheory.APPLY_UPDATE_THM] >>
  gvs[tx_held_def, rx_held_def, blocked_def, sv_def, rv_def, logof_def] >>
  TRY (res_tac >> simp[] >> NO_TAC) >>
  TRY (Cases_on `sy.cr c` >> gvs[] >> NO_TAC) >>
  TRY (Cases_on `sy.cs l` >> Cases_on `sy.cr l` >> gvs[] >> disj1_tac >> irule recv_held >> metis_tac[] >> NO_TAC) >>
  TRY (Cases_on `sy.cs c` >> gvs[] >> rw[] >> fs[] >> NO_TAC)
QED

(* A block nobody holds, and that this step does not make, is held by nobody after it. So the last holder to let go of a shared
   block may free it. *)
Theorem unheld_stays_unheld:
  ~holds sy n /\ (!t r. sy.th t = SOME r ==> n <> t ++ [r.cnt]) ==> ~holds (tstep cfg sy i) n
Proof
  rw[tstep_def] >> strip_tac >>
  `keeps sy i (step_eff cfg sy i) n` by metis_tac[step_eff_keeps] >>
  drule_all keeps_holds >> metis_tac[]
QED

(* A name no thread can still make: not one of a thread's names past its counter, nor under one. *)
Definition fresh_def:
  fresh sy n <=> !t r m rest. sy.th t = SOME r /\ r.cnt <= m ==> n <> t ++ [m] ++ rest
End

(* A step writes thread i's record, with a counter no smaller, or a new child named from it. *)
Theorem step_cnt:
  sy.th i = SOME t0 /\ MEM (k, SOME r) (step_eff cfg sy i).eth ==> (k = i /\ t0.cnt <= r.cnt) \/ k = i ++ [t0.cnt]
Proof
  strip_tac >> qpat_x_assum `MEM _ _` mp_tac >> simp[step_eff_def, LET_THM] >>
  IF_CASES_TAC >- simp[release_eff_def] >>
  CASE_TAC >- simp[own_def] >>
  rename1 `thread_op cfg _ _ = SOME op` >> Cases_on `op` >>
  simp[op_eff_def, LET_THM, spawn_eff_def, send_eff_def, own_def] >>
  every_case_tac >> rw[ret_def, ret2_def, fin_def] >> simp[]
QED

Theorem fresh_step:
  fresh sy n ==> fresh (tstep cfg sy i) n
Proof
  Cases_on `enabled cfg sy i` >> simp[tstep_def] >> strip_tac >>
  drule enabled_some >> strip_tac >> rename1 `sy.th i = SOME t0` >>
  rw[fresh_def] >> drule th_apply >> strip_tac >>
  TRY (gvs[fresh_def] >> metis_tac[] >> NO_TAC) >>
  drule_all step_cnt >> strip_tac >> gvs[fresh_def] >>
  TRY (first_x_assum (qspecl_then [`i`, `t0`, `m`, `rest`] mp_tac) >> fs[] >> NO_TAC) >>
  TRY (first_x_assum (qspecl_then [`i`, `t0`, `t0.cnt`, `[m] ++ rest`] mp_tac) >> fs[] >> NO_TAC)
QED

(* Over a whole run: a block nobody holds, whose name no thread can still make, is never held again. *)
Theorem unheld_stays_unheld_run:
  !l sy. ~holds sy n /\ fresh sy n ==> ~holds (trun cfg l sy) n
Proof
  Induct >> simp[trun_def] >> rpt strip_tac >>
  `!t r. sy.th t = SOME r ==> n <> t ++ [r.cnt]`
    by (rpt strip_tac >> gvs[fresh_def] >> first_x_assum (qspecl_then [`t`, `r`, `r.cnt`, `[]`] mp_tac) >> fs[]) >>
  `~holds (tstep cfg sy h) n` by metis_tac[unheld_stays_unheld] >>
  `fresh (tstep cfg sy h) n` by metis_tac[fresh_step] >> metis_tac[]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("tstep_commute", tstep_commute), ("kahn_determinism", kahn_determinism), ("tstep_plain", tstep_plain),
           ("move_reads_undefined", move_reads_undefined), ("move_poisons", move_poisons),
           ("unheld_stays_unheld", unheld_stays_unheld), ("unheld_stays_unheld_run", unheld_stays_unheld_run)];
