(* The net capabilities are just capability numbers. The machine in machineScript.sml is generic over the capability of a HostIo call, so
   the generic hostio/isolation/loader theorems already cover net with no new model and no new escape-safety proof. This theory records the
   two reserved net capability numbers and instantiates those theorems at them, so "net is safe by construction" is machine-checked rather
   than asserted. There is NO VM-model edit: net adds nothing to machineScript.sml. The raw-socket host handler lives in microFahr's
   host/mfrun.c (a separate host-side task); nothing here depends on it. *)
Theory netCaps
Ancestors
  machine theorems isolation file endToEnd
Libs
  wordsLib

(* The two reserved net capability numbers (net-capability-design.md, owner-ruled; host-caps-reland-done.md registry: caps 1-9 live,
   CAP_FS = 10, TABLE_LEN = 16). CAP_NET_TCP = plain TCP sockets; CAP_NET_UDP = UDP datagrams. v1 is plain/raw sockets, TLS deferred. *)
Definition CAP_NET_TCP_def:
  CAP_NET_TCP = 11n
End

Definition CAP_NET_UDP_def:
  CAP_NET_UDP = 12n
End

(* ---- Ungranted net call traps BadCap, host never runs ---- *)

Theorem net_tcp_denied:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\
  fetch p s.pc = SOME (HostIo CAP_NET_TCP) /\ ~p.granted CAP_NET_TCP ==>
  step fo host p s w = (charged p s with stat := Trapped BadCap, w)
Proof
  MATCH_ACCEPT_TAC hostio_denied
QED

Theorem net_udp_denied:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\
  fetch p s.pc = SOME (HostIo CAP_NET_UDP) /\ ~p.granted CAP_NET_UDP ==>
  step fo host p s w = (charged p s with stat := Trapped BadCap, w)
Proof
  MATCH_ACCEPT_TAC hostio_denied
QED

(* ---- A granted net call exchanges bytes only through io_buf ---- *)
(* The host is handed exactly the input range, and on success its only effects are r0, r1, the output range and the world: a socket op
   never reads or writes guest memory directly. *)

Theorem net_tcp_exact:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\
  fetch p s.pc = SOME (HostIo CAP_NET_TCP) /\ p.granted CAP_NET_TCP /\ hostio_ok p s ==>
  step fo host p s w =
    let ((ret, out), w') = host.h_bytes CAP_NET_TCP (s.regs 5) (read_bytes s.mem (w2n (s.regs 1)) (w2n (s.regs 2))) (w2n (s.regs 4)) w in
    if w2n (s.regs 4) < LENGTH out then (charged p s with stat := Trapped HostFault, w')
    else (goto p (set_reg (set_reg s.regs 0 ret) 1 (n2w (LENGTH out))) (write_bytes s.mem (w2n (s.regs 3)) out) (charged p s) (s.pc + 1), w')
Proof
  MATCH_ACCEPT_TAC hostio_exact
QED

Theorem net_udp_exact:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\
  fetch p s.pc = SOME (HostIo CAP_NET_UDP) /\ p.granted CAP_NET_UDP /\ hostio_ok p s ==>
  step fo host p s w =
    let ((ret, out), w') = host.h_bytes CAP_NET_UDP (s.regs 5) (read_bytes s.mem (w2n (s.regs 1)) (w2n (s.regs 2))) (w2n (s.regs 4)) w in
    if w2n (s.regs 4) < LENGTH out then (charged p s with stat := Trapped HostFault, w')
    else (goto p (set_reg (set_reg s.regs 0 ret) 1 (n2w (LENGTH out))) (write_bytes s.mem (w2n (s.regs 3)) out) (charged p s) (s.pc + 1), w')
Proof
  MATCH_ACCEPT_TAC hostio_exact
QED

(* ---- A net handler that answers more than its limit writes nothing ---- *)

Theorem net_tcp_bad_host_writes_nothing:
  s.stat = Running /\ step_cost p s.pc <= s.fuel /\ s.pc < p.code_len /\
  fetch p s.pc = SOME (HostIo CAP_NET_TCP) /\ p.granted CAP_NET_TCP /\ hostio_ok p s /\
  host.h_bytes CAP_NET_TCP (s.regs 5) (read_bytes s.mem (w2n (s.regs 1)) (w2n (s.regs 2))) (w2n (s.regs 4)) w = ((ret, out), w') /\
  w2n (s.regs 4) < LENGTH out ==>
  step fo host p s w = (charged p s with stat := Trapped HostFault, w')
Proof
  MATCH_ACCEPT_TAC hostio_bad_host_writes_nothing
QED

(* ---- The loader gates the net caps: a loaded program holds a net cap only if the host allowed it ---- *)

Theorem net_tcp_loader_gated:
  grant_ok allow f i /\ (loaded_prog f i).granted CAP_NET_TCP ==> allowed allow CAP_NET_TCP
Proof
  MATCH_ACCEPT_TAC grant_within_allowed
QED

Theorem net_udp_loader_gated:
  grant_ok allow f i /\ (loaded_prog f i).granted CAP_NET_UDP ==> allowed allow CAP_NET_UDP
Proof
  MATCH_ACCEPT_TAC grant_within_allowed
QED

Theorem net_caps_only_if_requested:
  (~requested f i CAP_NET_TCP ==> ~(loaded_prog f i).granted CAP_NET_TCP) /\
  (~requested f i CAP_NET_UDP ==> ~(loaded_prog f i).granted CAP_NET_UDP)
Proof
  metis_tac[grant_only_requested]
QED

(* ---- Net is just another capability: the end-to-end file guarantee already covers it ---- *)
(* For every accepted, granted .nfb file, the net caps obey the host's allow table, and the file's memory confinement and termination hold
   whatever the host (hence whatever the sockets do). This is file_safety, read at the net caps; no clause is net-specific. *)

Theorem net_is_just_a_capability:
  parse l f = Accepted i /\ grant_ok allow f i ==>
  ((loaded_prog f i).granted CAP_NET_TCP ==> allowed allow CAP_NET_TCP) /\
  ((loaded_prog f i).granted CAP_NET_UDP ==> allowed allow CAP_NET_UDP) /\
  (!n x. (loaded_prog f i).mem_size <= x ==> (FST (run fo host n (loaded_prog f i) (loaded_state f i fuel) w)).mem x = 0w) /\
  (FST (run fo host (SUC fuel) (loaded_prog f i) (loaded_state f i fuel) w)).stat <> Running
Proof
  strip_tac >> drule_all file_safety >> strip_tac >> metis_tac[]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("net_tcp_denied", net_tcp_denied), ("net_udp_denied", net_udp_denied),
           ("net_tcp_exact", net_tcp_exact), ("net_udp_exact", net_udp_exact),
           ("net_tcp_bad_host_writes_nothing", net_tcp_bad_host_writes_nothing),
           ("net_tcp_loader_gated", net_tcp_loader_gated), ("net_udp_loader_gated", net_udp_loader_gated),
           ("net_caps_only_if_requested", net_caps_only_if_requested),
           ("net_is_just_a_capability", net_is_just_a_capability)];
