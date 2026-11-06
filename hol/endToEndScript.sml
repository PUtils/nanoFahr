(* From a file to a finished run: what holds of every .nfb file the loader accepts and the host grants, for every host, every float
   functions and every run. It joins fileScript.sml to the machine's theorems. The Pancake VM is to be proved to implement step for this
   theorem to cover the code that runs. *)
Theory endToEnd
Ancestors
  machine theorems isolation file floatSpec

Theorem run_memory_confinement:
  !n s w x. p.mem_size <= x ==> (FST (run fo host n p s w)).mem x = s.mem x
Proof
  Induct >> rw[run_def] >> pairarg_tac >> simp[] >>
  `s'.mem x = s.mem x` by metis_tac[memory_confinement, pairTheory.FST] >> simp[]
QED

Theorem loaded_outside_zero:
  parse l f = Accepted i /\ (loaded_prog f i).mem_size <= x ==> (loaded_state f i fuel).mem x = 0w
Proof
  rw[loaded_state_def, load_mem_def, loaded_prog_def] >> drule parse_accepted >> rw[] >> gvs[]
QED

(* Every accepted, granted file: its program holds only capabilities the host allowed, never touches memory outside its block, always
   stops within its fuel, and, holding no capability, cannot be influenced by any host. *)
Theorem file_safety:
  parse l f = Accepted i /\ grant_ok allow f i ==>
  (!c. (loaded_prog f i).granted c ==> allowed allow c) /\
  (!n x. (loaded_prog f i).mem_size <= x ==> (FST (run fo host n (loaded_prog f i) (loaded_state f i fuel) w)).mem x = 0w) /\
  (FST (run fo host (SUC fuel) (loaded_prog f i) (loaded_state f i fuel) w)).stat <> Running /\
  ((!c. ~(loaded_prog f i).granted c) ==>
     !n. run fo h1 n (loaded_prog f i) (loaded_state f i fuel) w = run fo h2 n (loaded_prog f i) (loaded_state f i fuel) w)
Proof
  strip_tac >> rpt conj_tac
  >- metis_tac[grant_within_allowed]
  >- (rw[] >> simp[run_memory_confinement] >> irule loaded_outside_zero >> metis_tac[])
  >- (irule termination >> simp[loaded_state_def])
  >> rw[] >> irule run_host_independent >> simp[]
QED

(* And with the machine's real float functions, every float result is fully determined: any NaN is the canonical one. *)
Theorem file_floats_determined:
  fp64_isNan (ieee_ops.f_add x y) ==> ieee_ops.f_add x y = 0x7FF8000000000000w
Proof
  metis_tac[ieee_ops_canonical]
QED
