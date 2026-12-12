(* fast.pnk's prep_one against the machine: from the eight bytes of instruction i, it writes the two words prep_entry gives. One theorem
   per opcode that can have an entry, each evaluated with the opcode known, and one for every other byte, which writes (0, 0). *)
Theory fastPrep
Ancestors
  panSem panLang vmProg fastProg machine arith helpers calls funs vmStep fastSpec
Libs
  preamble wordsLib blastLib vmTacsLib vmOpsLib

val i1 = prove(``i < n /\ n < 2 ** 64 ==> ((n2w i + 1w : word64) = n2w n <=> i + 1 = n)``,
  rw[word_add_n2w] >> `i + 1 < 2 ** 64 \/ i + 1 = 2 ** 64` by decide_tac >> fs[]);

val prep_hyp = ``(t : (64, 'ffi) panSem$state).locals = FEMPTY |+ («ia», ValWord (c + n2w (8 * i))) |+ («i», ValWord (n2w i)) |+
      («clen», ValWord (n2w p.code_len)) |+ («e», ValWord e) /\ core_in t.code /\ t.clock <> 0 /\
  (!j. j < 8 ==> mem_load_byte t.memory t.memaddrs t.be (c + n2w (8 * i) + n2w j) = SOME (p.code_byte (8 * i + j))) /\
  e IN t.memaddrs /\ e + 8w IN t.memaddrs /\ i < p.code_len /\ p.code_len < 2 ** 64``;

val prep_concl = ``evaluate (prep_one_body, (t : (64, 'ffi) panSem$state)) = (SOME (Return (ValWord 0w)),
      t with <| locals := FEMPTY; clock := t.clock - 1;
                memory := ((e + 8w) =+ Word (SND (prep_entry p i))) ((e =+ Word (FST (prep_entry p i))) t.memory) |>)``;

fun op_goal n = ``^prep_hyp /\ p.code_byte (8 * i) = n2w ^(numSyntax.term_of_int n) ==> ^prep_concl``;

(* The eight bytes in the forms the loads meet, then the body run, then the machine's decode and entry_of on the same bytes. *)
val bytes_tac = rpt strip_tac >>
  qpat_x_assum `!j. j < 8 ==> _` (fn th =>
    map_every (fn j => mp_tac (Q.SPEC j th) >> simp_tac (srw_ss()) [] >> strip_tac) [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`]) >>
  simp[prep_one_body_def];

val prep_leaf = simp[panSemTheory.state_component_equality, prep_entry_def, fetch_def, LET_THM, module_on_def, decode_def,
    is_reg_def, alu_of_opcode_def, entry_of_def, alu_kind_def, ld_kind_def, st_kind_def, fl_def, imm_forms] >>
  rw[] >> fs[imm_forms, w2w32_0, WORD_LO, n2w_w2n] >> rfs[];

val prep_tac = bytes_tac >> run_tac [call_sext32] (i1 :: mem_ss) >> prep_leaf;

val fast_op_nums = [2, 3, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 48, 49, 50, 51];

val _ = List.app (fn n => ignore (save_thm ("prep_one_op" ^ Int.toString n, prove (op_goal n, prep_tac)))) fast_op_nums;

(* Every other opcode gets (0, 0): a byte decode does not know fetches nothing, and each of the 27 it knows has no entry. *)
val slow_nums = [1, 4, 5, 6, 7, 26, 27, 30, 31, 64, 65, 80, 81, 82, 83, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108];
(* What the vector decoder gives never has an entry. *)
val vdecode_entry = GEN_ALL (prove(``vdecode op a b c imm = SOME x ==> entry_of n i x = (NONE : (word64 # word64) option)``,
  rw[vdecode_def] >> every_case_tac >> gvs[entry_of_def]));
val byte_eq = prove(``w2n (b : word8) = n ==> b = n2w n``, rw[] >> simp[]);
val slow_thms = map (fn n => prove (``w2n (p.code_byte (8 * i)) = ^(numSyntax.term_of_int n) ==> prep_entry p i = (0w, 0w)``,
  strip_tac >> imp_res_tac byte_eq >> simp[prep_entry_def, fetch_def, LET_THM, module_on_def] >> rw[] >>
  simp[decode_def, LET_THM, alu_of_opcode_def, is_reg_def] >> rw[] >> simp[entry_of_def, alu_kind_def])) slow_nums @
  (* The v128 module's: whatever they decode to, a vector instruction has no entry. *)
  map (fn n => prove (``w2n (p.code_byte (8 * i)) = ^(numSyntax.term_of_int n) ==> prep_entry p i = (0w, 0w)``,
  strip_tac >> imp_res_tac byte_eq >> simp[prep_entry_def, fetch_def, LET_THM, module_on_def] >> rw[] >>
  simp[decode_def, LET_THM] >> every_case_tac >> imp_res_tac vdecode_entry >> fs[] >> fs[entry_of_def]))
    [128, 129, 130, 131, 132, 133];

Theorem prep_entry_slow:
  ~MEM (w2n (p.code_byte (8 * i))) fast_ops ==> prep_entry p i = (0w, 0w)
Proof
  strip_tac >> Cases_on `MEM (w2n (p.code_byte (8 * i))) known_ops`
  >- (qpat_x_assum `~MEM _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [fast_ops_def]) >>
      qpat_x_assum `MEM _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [known_ops_def]) >>
      fs[] >> FIRST (map (fn th => irule th >> simp[] >> NO_TAC) slow_thms))
  >> drule fetch_unknown >> simp[prep_entry_def]
QED

(* Every other byte: no opcode test in prep_one passes, so it writes (0, 0), which is prep_entry_slow's. The opcode is not known here,
   so its 27 exclusions are kept as byte disequalities: as numbers, the arithmetic over them does not end. *)
val byte_iff = prove(``!b:word8 n. n < 256 ==> (w2n b = n <=> b = n2w n)``, rw[] >> eq_tac >> rw[] >> simp[]);
val b8w = prove(``!b:word8 n. n < 256 ==> (((n2w (w2n b) : word64) = n2w n) <=> b = n2w n)``,
  rw[] >> `w2n b < 256` by (mp_tac (Q.ISPEC `b:word8` w2n_lt) >> simp[]) >> eq_tac >> rw[] >> fs[] >> simp[]);
val slow_ss = i1 :: b8w :: List.filter (fn th => not (aconv (concl th) (concl small8))) mem_ss;

Theorem prep_one_slow:
  ^prep_hyp /\ ~MEM (w2n (p.code_byte (8 * i))) fast_ops ==> ^prep_concl
Proof
  strip_tac >> drule prep_entry_slow >> strip_tac >> pop_assum SUBST1_TAC >>
  qpat_x_assum `~MEM _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [fast_ops_def, byte_iff]) >>
  qpat_x_assum `!j. j < 8 ==> _` (fn th =>
    map_every (fn j => mp_tac (Q.SPEC j th) >> simp_tac (srw_ss()) [] >> strip_tac) [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`]) >>
  simp[prep_one_body_def] >> run_tac [call_sext32] slow_ss >>
  simp[panSemTheory.state_component_equality]
QED
