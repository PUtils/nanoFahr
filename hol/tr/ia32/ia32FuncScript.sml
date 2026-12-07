(* NTL to IA-32 (docs/design/translator-ia32.md): the function around the blocks, on the abstract state.

   After the entry, the code is at res: it reads the status from the control block and leaves when it is not 0, reads the pc and
   goes through the jr table to its block when it is a pc of the code, and to the hand-over otherwise. The hand-over writes the pc
   (hp), calls the step with k and a zero above it (hp0), and comes back to res. blocks_correct: from a block, the code runs block to
   block, one NTL step each, until one hands over. *)
Theory ia32Func
Ancestors
  words machine theorems ntl ia32Ins ia32Ops ia32Data ia32Check ia32Block
Libs
  wordsLib blastLib

(* ---- What the blocks keep ---- *)

(* A byte the blocks never write: not the fuel's, not the instance's. *)
Definition outside_def:
  outside p A (c : word32) <=> ~fuel_byte A c /\ !y. y < p.mem_size ==> c <> A.R ESI + n2w y
End

Definition word_out_def:
  word_out p A a <=> !k. k < 4 ==> outside p A (a + n2w k)
End

Theorem frame_out:
  frame p A A' ==> (word_out p A' a <=> word_out p A a)
Proof
  rw [frame_def, keeps_def, word_out_def, outside_def, fuel_byte_def]
QED

Theorem rd4_frame:
  frame p A A' /\ word_out p A a ==> (rd_ok4 A' a <=> rd_ok4 A a) /\ rd4 A' a = rd4 A a
Proof
  strip_tac >> `!k. k < 4 ==> A'.M (a + n2w k) = A.M (a + n2w k)` by (fs [frame_def, word_out_def, outside_def] >> metis_tac []) >>
  fs [frame_def, rd_ok4_def, rd4_def] >>
  first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >> first_assum (qspec_then `2` mp_tac) >>
  first_x_assum (qspec_then `3` mp_tac) >> simp []
QED

(* The jr table, after the code: the offset of each pc's block, a word each. *)
Definition tab_at_def:
  tab_at p A base t loc <=>
    !i. i < p.code_len ==> word_out p A (base + n2w t + n2w (4 * i)) /\ rd_ok4 A (base + n2w t + n2w (4 * i)) /\
                           rd4 A (base + n2w t + n2w (4 * i)) = n2w (loc i)
End

(* Above the limits on the stack: where the code starts, and the hand-over's address. *)
Definition fr_at_def:
  fr_at p A base stp <=>
    word_out p A (A.R ESP + 16w) /\ rd_ok4 A (A.R ESP + 16w) /\ rd4 A (A.R ESP + 16w) = base /\
    word_out p A (A.R ESP + 20w) /\ rd_ok4 A (A.R ESP + 20w) /\ rd4 A (A.R ESP + 20w) = stp
End

Theorem tab_frame:
  frame p A A' /\ tab_at p A base t loc ==> tab_at p A' base t loc
Proof
  rw [tab_at_def] >> metis_tac [rd4_frame, frame_out]
QED

Theorem fr_frame:
  frame p A A' /\ fr_at p A base stp ==> fr_at p A' base stp
Proof
  strip_tac >> `A'.R ESP = A.R ESP` by fs [frame_def, keeps_def] >> fs [fr_at_def] >> metis_tac [rd4_frame, frame_out]
QED

(* ---- The jr table ---- *)

(* At jp with the pc in EAX: the block's offset from the table, plus where the code starts. *)
Definition jp_code_def:
  jp_code t = [LdD EBX ESP 16; LdT ECX (n2w t); OpR BAdd ECX EBX; JmpR ECX]
End

Theorem rd_upd:
  (rd4 (A with R := r) a = rd4 A a) /\ (rd4 (A with E := e) a = rd4 A a) /\ (rd4 (A with F := f) a = rd4 A a) /\
  (rd_ok4 (A with R := r) a <=> rd_ok4 A a) /\ (rd_ok4 (A with E := e) a <=> rd_ok4 A a) /\
  (rd_ok4 (A with F := f) a <=> rd_ok4 A a)
Proof
  simp [rd4_def, rd_ok4_def]
QED

Theorem table_in:
  code_has cs jp (jp_code t) /\ A.E = base + n2w jp /\ LENGTH (bytes cs) < 4294967296 /\ A.R EAX = n2w i /\
  i < p.code_len /\ fr_at p A base stp /\ tab_at p A base t loc ==>
  ?A'. arun 4 base cs A = SOME A' /\ A'.E = base + n2w (loc i) /\ keeps A A' /\ A'.B = A.B /\ A'.M = A.M /\
       A'.RD = A.RD /\ A'.WR = A.WR
Proof
  strip_tac >> fs [fr_at_def, tab_at_def] >> first_x_assum (qspec_then `i` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
  `4w * n2w i + base + n2w t = base + n2w t + n2w (4 * i) : word32` by
    (rewrite_tac [word_mul_n2w] >> qabbrev_tac `X = (n2w (4 * i) : word32)` >> qabbrev_tac `TT = (n2w t : word32)` >>
     metis_tac [WORD_ADD_COMM, WORD_ADD_ASSOC]) >>
  `?A'. aseq ([LdD EBX ESP 16; LdT ECX (n2w t); OpR BAdd ECX EBX] ++ [JmpR ECX]) A = SOME A' /\ A'.E = base + n2w (loc i) /\
         keeps A A' /\ A'.B = A.B /\ A'.M = A.M /\ A'.RD = A.RD /\ A'.WR = A.WR` by
    (asm_simp_tac (srw_ss ()) [aseq_def, aexec_def, put_def, next_def, scratch_def, dbase_def, baddr_def, taddr_def, bop_do_def,
                               bop_ok_def, bop_res_def, combinTheory.APPLY_UPDATE_THM, keeps_def] >>
     fs [rd_upd] >> simp [combinTheory.APPLY_UPDATE_THM]) >>
  qexists_tac `A'` >> asm_rewrite_tac [] >>
  mp_tac (Q.INST [`h` |-> `jp`, `is` |-> `[LdD EBX ESP 16; LdT ECX (n2w t); OpR BAdd ECX EBX]`, `j` |-> `JmpR ECX`] seq_last) >>
  impl_tac >- fs [jp_code_def, is_je_def] >> simp []
QED


(* ---- From block to block ---- *)

Theorem run_1:
  run fo host 1 p s w = step fo host p s w
Proof
  rewrite_tac [arithmeticTheory.ONE, run_def] >> Cases_on `step fo host p s w` >> simp [run_def]
QED

Theorem run_add:
  !m n s w. run fo host (m + n) p s w = let (s', w') = run fo host m p s w in run fo host n p s' w'
Proof
  Induct >> simp [run_def, arithmeticTheory.ADD_CLAUSES] >> rpt gen_tac >> pairarg_tac >> simp []
QED

(* A step that leaves the machine running took fuel. *)
Theorem step_fuel_lt:
  step fo host p s w = (s', w') /\ s.stat = Running /\ s'.stat = Running ==> s'.fuel < s.fuel
Proof
  strip_tac >> `0 < step_cost p s.pc` by (rw [step_cost_def] >> CASE_TAC >> simp [cost_def, opcode_cost_def]) >>
  `step_cost p s.pc <= s.fuel` by (CCONTR_TAC >> fs [step_def, arithmeticTheory.NOT_LESS_EQUAL] >> gvs []) >>
  `s'.fuel = s.fuel - step_cost p s.pc` by metis_tac [theoremsTheory.fuel_decreases, pairTheory.FST] >> decide_tac
QED

(* From the block of a running state, or the jr table with its pc, to the hand-over, after some NTL steps. *)
Theorem blocks_correct:
  !f s A (w : 'w).
    s.fuel = f /\ arrive p base loc jp s A /\ codes cs loc hp jp p /\ code_has cs jp (jp_code t) /\
    fr_at p A base stp /\ tab_at p A base t loc ==>
    ?n j s' A'. arun n base cs A = SOME A' /\ frame p A A' /\ run fo host j p s w = (s', w) /\ hand p base hp s' A'
Proof
  completeInduct_on `f` >> rpt strip_tac >>
  `?m A1. arun m base cs A = SOME A1 /\ frame p A A1 /\ A1.E = base + n2w (loc s.pc) /\ ia_rel p s A1 /\
          fr_at p A1 base stp /\ tab_at p A1 base t loc` by
    (qpat_assum `arrive _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [arrive_def])
     >- (qexistsl_tac [`0`, `A`] >> simp [arun_def, frame_refl])
     >> mp_tac (Q.INST [`i` |-> `s.pc`] table_in) >> impl_tac >- fs [codes_def] >> strip_tac >>
        `frame p A A'` by (irule frame_pure >> simp []) >>
        qexistsl_tac [`4`, `A'`] >> simp [] >> rpt conj_tac
        >- (irule rel_frame >> qexists_tac `A` >> simp [])
        >- metis_tac [fr_frame]
        >> metis_tac [tab_frame]) >>
  `s.stat = Running /\ s.pc < p.code_len` by fs [arrive_def] >>
  mp_tac (Q.INST [`A` |-> `A1`] (INST_TYPE [alpha |-> ``:'w``] block_correct)) >> impl_tac >- simp [] >>
  disch_then (qx_choosel_then [`n`, `A2`] strip_assume_tac)
  >- (qexistsl_tac [`m + SUC n`, `0`, `s`, `A2`] >> simp [run_def] >> metis_tac [arun_chain, frame_trans]) >>
  `s'.stat = Running` by fs [arrive_def] >> `s'.fuel < s.fuel` by metis_tac [step_fuel_lt] >>
  `frame p A A2` by metis_tac [frame_trans] >>
  first_x_assum (qspec_then `s'.fuel` mp_tac) >> impl_tac >- simp [] >>
  disch_then (qspecl_then [`s'`, `A2`, `w`] mp_tac) >> impl_tac >- metis_tac [fr_frame, tab_frame] >>
  disch_then (qx_choosel_then [`n2`, `j2`, `s2`, `A3`] strip_assume_tac) >>
  qexistsl_tac [`m + SUC n + n2`, `1 + j2`, `s2`, `A3`] >> rpt conj_tac
  >- metis_tac [arun_chain]
  >- metis_tac [frame_trans]
  >- asm_simp_tac std_ss [run_add, run_1, LET_THM]
  >> simp []
QED

Theorem wr_upd:
  (wr_ok4 (A with R := r) a <=> wr_ok4 A a) /\ (wr_ok4 (A with E := e) a <=> wr_ok4 A a) /\
  (wr_ok4 (A with F := f) a <=> wr_ok4 A a)
Proof
  simp [wr_ok4_def]
QED

Theorem wr4_upd:
  wr4 (A with R := r) a w = wr4 A a w with R := r /\ wr4 (A with E := e) a w = wr4 A a w with E := e /\
  wr4 (A with F := f) a w = wr4 A a w with F := f
Proof
  simp [wr4_def]
QED


(* ---- The hand-over ---- *)

(* Two words with no byte in common. *)
Definition apart4_def:
  apart4 (a : word32) b <=> !k j. k < 4 /\ j < 4 ==> a + n2w k <> b + n2w j
End

Theorem rd4_wr4_apart:
  apart4 a b ==> rd4 (wr4 A a w) b = rd4 A b
Proof
  rw [apart4_def, rd4_def, wr4_def, combinTheory.APPLY_UPDATE_THM] >>
  first_assum (qspecl_then [`0`, `0`] mp_tac) >> first_assum (qspecl_then [`0`, `1`] mp_tac) >>
  first_assum (qspecl_then [`0`, `2`] mp_tac) >> first_assum (qspecl_then [`0`, `3`] mp_tac) >>
  first_assum (qspecl_then [`1`, `0`] mp_tac) >> first_assum (qspecl_then [`1`, `1`] mp_tac) >>
  first_assum (qspecl_then [`1`, `2`] mp_tac) >> first_assum (qspecl_then [`1`, `3`] mp_tac) >>
  first_assum (qspecl_then [`2`, `0`] mp_tac) >> first_assum (qspecl_then [`2`, `1`] mp_tac) >>
  first_assum (qspecl_then [`2`, `2`] mp_tac) >> first_assum (qspecl_then [`2`, `3`] mp_tac) >>
  first_assum (qspecl_then [`3`, `0`] mp_tac) >> first_assum (qspecl_then [`3`, `1`] mp_tac) >>
  first_assum (qspecl_then [`3`, `2`] mp_tac) >> first_x_assum (qspecl_then [`3`, `3`] mp_tac) >> simp []
QED

(* At hp with the pc in EAX: the pc to the control block. At hp + 11 (hp0), with the pc there: the call of the hand-over, its
   argument k and a zero above it, the return to hp + 24. *)
Definition hp_code_def:
  hp_code = [StD EDI 0 EAX; MovI EAX 0w; StD EDI 4 EAX]
End

Definition call_code_def:
  call_code = [MovI EAX 0w; Push EAX; Push EDI; LdD EAX ESP 28; CallR EAX]
End

(* The call, from hp0: the state the hand-over is called in. *)
Definition called_def:
  called A base ret stp =
    wr4 (wr4 (wr4 A (A.R ESP - 4w) 0w) (A.R ESP - 8w) (A.R EDI)) (A.R ESP - 12w) (base + n2w ret) with
      <| R := (ESP =+ A.R ESP - 12w) ((EAX =+ stp) A.R); E := stp |>
End


(* Two words at fixed offsets from one register. *)
val apart_tac =
  rw [apart4_def] >> simp_tac (srw_ss () ++ wordsLib.WORD_ARITH_EQ_ss) [] >>
  `(k = 0 \/ k = 1 \/ k = 2 \/ k = 3) /\ (j = 0 \/ j = 1 \/ j = 2 \/ j = 3)` by decide_tac >> rw [] >> EVAL_TAC;

Theorem call_seq:
  wr_ok4 A (A.R ESP - 4w) /\ wr_ok4 A (A.R ESP - 8w) /\ wr_ok4 A (A.R ESP - 12w) /\
  rd_ok4 A (A.R ESP + 20w) /\ rd4 A (A.R ESP + 20w) = stp /\ A.E = base + n2w h ==>
  aseq call_code A = SOME (called A base (h + 13) stp)
Proof
  strip_tac >>
  `apart4 (A.R ESP + 0xFFFFFFFCw) (A.R ESP + 20w) /\ apart4 (A.R ESP + 0xFFFFFFF8w) (A.R ESP + 20w)` by
    (conj_tac >> apart_tac) >>
  fs [call_code_def, called_def, aseq_def, aexec_def, put_def, next_def, scratch_def, dbase_def, baddr_def,
      combinTheory.APPLY_UPDATE_THM, wr4_fields, rd4_wr4_apart, wr_upd, rd_upd, wr4_upd, enc_length] >>
  `base + n2w h + 13w = base + n2w (h + 13)` by rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  simp [ia32InsTheory.ast_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw []
QED


fun n2w_abbr_tac (asl, w) =
  let val ts = HOLset.listItems (HOLset.addList (HOLset.empty Term.compare,
                 find_terms (fn t => wordsSyntax.is_n2w t andalso is_var (rand t)) w))
  in MAP_EVERY (fn t => Q.ABBREV_TAC [ANTIQUOTE (mk_eq (mk_var ("N_" ^ fst (dest_var (rand t)), type_of t), t))]) ts (asl, w) end;

Theorem call_in:
  code_has cs h call_code /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\
  wr_ok4 A (A.R ESP - 4w) /\ wr_ok4 A (A.R ESP - 8w) /\ wr_ok4 A (A.R ESP - 12w) /\
  rd_ok4 A (A.R ESP + 20w) /\ rd4 A (A.R ESP + 20w) = stp ==>
  arun 5 base cs A = SOME (called A base (h + 13) stp)
Proof
  strip_tac >> drule_all call_seq >> strip_tac >>
  mp_tac (Q.INST [`is` |-> `[MovI EAX 0w; Push EAX; Push EDI; LdD EAX ESP 28]`, `j` |-> `CallR EAX`,
                  `A'` |-> `called A base (h + 13) stp`] seq_last) >>
  impl_tac >- fs [call_code_def, is_je_def] >> simp []
QED

(* A test, then a jcc: on to its target or past it. *)
Theorem branch3:
  code_has cs h (is ++ [jcc_to c (h + LENGTH (bytes is)) t]) /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\
  EVERY (\i. ~is_je i) is /\ aseq is A = SOME A1 /\ A1.E = base + n2w (h + LENGTH (bytes is)) /\ cnd_ok c A1.F ==>
  arun (LENGTH is + 1) base cs A =
    SOME (A1 with E := if cnd_val c A1.F then base + n2w t else base + n2w (h + LENGTH (bytes is) + 6))
Proof
  strip_tac >>
  qabbrev_tac `A2 = A1 with E := if cnd_val c A1.F then base + n2w t else base + n2w (h + LENGTH (bytes is) + 6)` >>
  `aseq (is ++ [jcc_to c (h + LENGTH (bytes is)) t]) A = SOME A2` by
    (asm_simp_tac std_ss [aseq_append, aseq_def, optionTheory.option_case_def] >>
     simp [Abbr `A2`, jcc_to_def, aexec_def, next_def, enc_length] >>
     rewrite_tac [neg_mod, GSYM word_add_n2w] >> qabbrev_tac `L = LENGTH (bytes is)` >> n2w_abbr_tac >> simp [WORD_NEG_ADD]) >>
  mp_tac (Q.INST [`j` |-> `jcc_to c (h + LENGTH (bytes is)) t`, `A'` |-> `A2`] seq_last) >>
  impl_tac >- asm_rewrite_tac [] >> simp []
QED


(* ---- The status and the pc ---- *)

(* At h: to h + 57 (out) when the status is not 0, else to h + 79 (the hand-over) when the pc is not a pc of the code, else on
   to h + 42 (the jr table) with the pc in EAX. *)
Definition res_code_def:
  res_code h n = [LdD EAX EDI 16; OpS BOr EAX EDI 20; jcc_to CNE (h + 6) (h + 57);
                  LdD EAX EDI 4; OpI BCmp EAX 0w; jcc_to CNE (h + 21) (h + 79);
                  LdD EAX EDI 0; OpI BCmp EAX (n2w n); jcc_to CNB (h + 36) (h + 79)]
End

val flag_rw = [aseq_def, aexec_def, put_def, next_def, scratch_def, dbase_def, baddr_def, enc_length, bop_do_def, bop_ok_def,
               bop_res_def, bop_flags_def, arith_flags_def, logic_flags_def, pzs_def, cnd_ok_def, cnd_val_def,
               x86_opsemTheory.sub_with_borrow_out_def, combinTheory.APPLY_UPDATE_THM, ia32InsTheory.ast_component_equality,
               rd_upd];

Theorem res_in:
  code_has cs h (res_code h n) /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\ n < 4294967296 /\
  rd_ok4 A (A.R EDI) /\ rd_ok4 A (A.R EDI + 4w) /\ rd_ok4 A (A.R EDI + 16w) /\ rd_ok4 A (A.R EDI + 20w) /\
  rd4 A (A.R EDI) = w2w (pc : word64) /\ rd4 A (A.R EDI + 4w) = w2w (pc >>> 32) /\
  rd4 A (A.R EDI + 16w) = w2w (st : word64) /\ rd4 A (A.R EDI + 20w) = w2w (st >>> 32) ==>
  ?m A'. arun (SUC m) base cs A = SOME A' /\ keeps A A' /\ A'.B = A.B /\ A'.M = A.M /\ A'.RD = A.RD /\ A'.WR = A.WR /\
         A'.E = base + n2w (if st <> 0w then h + 57 else if w2n pc < n then h + 42 else h + 79) /\
         (st = 0w /\ w2n pc < n ==> A'.R EAX = n2w (w2n pc))
Proof
  strip_tac >>
  `res_code h n = ([LdD EAX EDI 16; OpS BOr EAX EDI 20] ++ [jcc_to CNE (h + 6) (h + 57)]) ++
                  (([LdD EAX EDI 4; OpI BCmp EAX 0w] ++ [jcc_to CNE (h + 21) (h + 79)]) ++
                   ([LdD EAX EDI 0; OpI BCmp EAX (n2w n)] ++ [jcc_to CNB (h + 36) (h + 79)]))` by simp [res_code_def] >>
  pop_assum SUBST_ALL_TAC >> drule code_split >> strip_tac >> drule code_split >> strip_tac >>
  `LENGTH (bytes [LdD EAX EDI 16; OpS BOr EAX EDI 20]) = 6 /\ LENGTH (bytes [LdD EAX EDI 4; OpI BCmp EAX 0w]) = 9 /\
   LENGTH (bytes [LdD EAX EDI 0; OpI BCmp EAX (n2w n)]) = 9 /\
   LENGTH (bytes ([LdD EAX EDI 16; OpS BOr EAX EDI 20] ++ [jcc_to CNE (h + 6) (h + 57)])) = 12 /\
   LENGTH (bytes ([LdD EAX EDI 4; OpI BCmp EAX 0w] ++ [jcc_to CNE (h + 21) (h + 79)])) = 15` by
    simp [bytes_def, enc_length, jcc_to_def] >>
  qpat_x_assum `code_has cs (h + _) (_ ++ _)` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
  drule code_split >> asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `sw = (w2w st || w2w (st >>> 32) : word32)` >>
  `(sw = 0w) <=> (st = 0w)` by (qunabbrev_tac `sw` >> rewrite_tac [or_zero]) >>
  qabbrev_tac `A1 = A with <| R := (EAX =+ sw) A.R; F := logic_flags A.F sw; E := base + n2w (h + 6) |>` >>
  `aseq [LdD EAX EDI 16; OpS BOr EAX EDI 20] A = SOME A1` by
    (simp ([Abbr `A1`, Abbr `sw`] @ flag_rw) >> asm_rewrite_tac [GSYM word_add_n2w, GSYM WORD_ADD_ASSOC] >> simp []) >>
  mp_tac (Q.INST [`is` |-> `[LdD EAX EDI 16; OpS BOr EAX EDI 20]`, `c` |-> `CNE`, `t` |-> `h + 57`, `A1` |-> `A1`] branch3) >>
  impl_tac >- (asm_rewrite_tac [] >> simp [Abbr `A1`, is_je_def, cnd_ok_def, logic_flags_def, pzs_def,
                                          combinTheory.APPLY_UPDATE_THM]) >>
  `cnd_val CNE A1.F <=> st <> 0w` by simp [Abbr `A1`, cnd_val_def, logic_flags_def, pzs_def, combinTheory.APPLY_UPDATE_THM] >>
  asm_rewrite_tac [] >> simp_tac std_ss [listTheory.LENGTH] >> strip_tac >>
  Cases_on `st <> 0w`
  >- (qexistsl_tac [`2`, `A1 with E := base + n2w (h + 57)`] >> rfs [Abbr `A1`, keeps_def, combinTheory.APPLY_UPDATE_THM]) >>
  `st = 0w` by metis_tac [] >>
  qpat_x_assum `arun 3 _ _ _ = _` mp_tac >> asm_rewrite_tac [] >> simp_tac std_ss [] >> strip_tac >>
  qabbrev_tac `B1 = A1 with E := base + n2w (h + 12)` >>
  `arun 3 base cs A = SOME B1` by (qpat_x_assum `arun 3 _ _ _ = _` mp_tac >> simp [Abbr `B1`]) >>
  qabbrev_tac `hw = (w2w (pc >>> 32) : word32)` >> qabbrev_tac `lw = (w2w pc : word32)` >>
  `w2n pc < n <=> hw = 0w /\ lw <+ n2w n` by (qunabbrev_tac `hw` >> qunabbrev_tac `lw` >> irule jr_fits >> simp []) >>
  qabbrev_tac `A2 = B1 with <| R := (EAX =+ hw) B1.R; F := bop_flags BCmp B1.F hw 0w; E := base + n2w (h + 21) |>` >>
  `aseq [LdD EAX EDI 4; OpI BCmp EAX 0w] B1 = SOME A2` by
    (simp ([Abbr `A2`, Abbr `B1`, Abbr `A1`] @ flag_rw) >> asm_rewrite_tac [GSYM word_add_n2w, GSYM WORD_ADD_ASSOC] >> simp []) >>
  `h + 12 + LENGTH (bytes [LdD EAX EDI 4; OpI BCmp EAX 0w]) = h + 21` by simp [] >>
  mp_tac (Q.INST [`is` |-> `[LdD EAX EDI 4; OpI BCmp EAX 0w]`, `c` |-> `CNE`, `t` |-> `h + 79`, `A1` |-> `A2`,
                  `h` |-> `h + 12`, `A` |-> `B1`] branch3) >>
  impl_tac >- (asm_rewrite_tac [] >> simp [Abbr `A2`, Abbr `B1`, is_je_def, cnd_ok_def, bop_flags_def, arith_flags_def, pzs_def,
                                          x86_opsemTheory.sub_with_borrow_out_def, combinTheory.APPLY_UPDATE_THM]) >>
  `cnd_val CNE A2.F <=> hw <> 0w` by
    simp [Abbr `A2`, Abbr `B1`, cnd_val_def, bop_flags_def, arith_flags_def, pzs_def, x86_opsemTheory.sub_with_borrow_out_def,
          combinTheory.APPLY_UPDATE_THM] >>
  asm_rewrite_tac [] >> simp_tac std_ss [listTheory.LENGTH] >> strip_tac >>
  Cases_on `hw <> 0w`
  >- (qexistsl_tac [`5`, `A2 with E := base + n2w (h + 79)`] >>
      `arun (SUC 5) base cs A = SOME (A2 with E := base + n2w (h + 79))` by
        (rewrite_tac [DECIDE ``SUC 5 = 3 + 3``] >> irule arun_chain >> qexists_tac `B1` >> asm_rewrite_tac [] >>
         qpat_x_assum `arun 3 _ _ B1 = _` mp_tac >> asm_simp_tac std_ss []) >>
      asm_rewrite_tac [] >> simp [Abbr `A2`, Abbr `B1`, Abbr `A1`, keeps_def, combinTheory.APPLY_UPDATE_THM]) >>
  `hw = 0w` by metis_tac [] >>
  qabbrev_tac `B2 = A2 with E := base + n2w (h + 27)` >>
  `arun 3 base cs B1 = SOME B2` by
    (qpat_x_assum `arun 3 _ _ B1 = _` mp_tac >> simp [Abbr `B2`]) >>
  qabbrev_tac `A3 = B2 with <| R := (EAX =+ lw) B2.R; F := bop_flags BCmp B2.F lw (n2w n); E := base + n2w (h + 36) |>` >>
  `aseq [LdD EAX EDI 0; OpI BCmp EAX (n2w n)] B2 = SOME A3` by
    (simp ([Abbr `A3`, Abbr `B2`, Abbr `A2`, Abbr `B1`, Abbr `A1`] @ flag_rw) >>
     asm_rewrite_tac [GSYM word_add_n2w, GSYM WORD_ADD_ASSOC] >> simp []) >>
  `h + 27 + LENGTH (bytes [LdD EAX EDI 0; OpI BCmp EAX (n2w n)]) = h + 36` by simp [] >>
  `code_has cs (h + 27) ([LdD EAX EDI 0; OpI BCmp EAX (n2w n)] ++ [jcc_to CNB (h + 36) (h + 79)])` by
    (qpat_x_assum `code_has cs (h + LENGTH _ + LENGTH _) _` mp_tac >> asm_rewrite_tac [] >> simp []) >>
  mp_tac (Q.INST [`is` |-> `[LdD EAX EDI 0; OpI BCmp EAX (n2w n)]`, `c` |-> `CNB`, `t` |-> `h + 79`, `A1` |-> `A3`,
                  `h` |-> `h + 27`, `A` |-> `B2`] branch3) >>
  impl_tac >- (asm_rewrite_tac [] >> simp [Abbr `A3`, Abbr `B2`, is_je_def, cnd_ok_def, bop_flags_def, arith_flags_def, pzs_def,
                                          x86_opsemTheory.sub_with_borrow_out_def, combinTheory.APPLY_UPDATE_THM]) >>
  `cnd_val CNB A3.F <=> ~(lw <+ n2w n)` by
    simp [Abbr `A3`, Abbr `B2`, cnd_val_def, bop_flags_def, arith_flags_def, pzs_def, x86_opsemTheory.sub_with_borrow_out_def,
          combinTheory.APPLY_UPDATE_THM, WORD_LO] >>
  asm_rewrite_tac [] >> simp_tac std_ss [listTheory.LENGTH] >> strip_tac >>
  `arun 6 base cs A = SOME B2` by (rewrite_tac [DECIDE ``(6:num) = 3 + 3``] >> metis_tac [arun_chain]) >>
  qexistsl_tac [`8`, `A3 with E := if ~(lw <+ n2w n) then base + n2w (h + 79) else base + n2w (h + 42)`] >>
  conj_tac
  >- (rewrite_tac [DECIDE ``SUC 8 = 6 + 3``] >> irule arun_chain >> qexists_tac `B2` >> asm_rewrite_tac [] >>
      qpat_x_assum `arun 3 _ _ B2 = _` mp_tac >> simp []) >>
  Cases_on `lw <+ n2w n` >>
  simp [Abbr `A3`, Abbr `B2`, Abbr `A2`, Abbr `B1`, Abbr `A1`, keeps_def, combinTheory.APPLY_UPDATE_THM] >>
  simp [Abbr `lw`, w2w_def]
QED


Theorem hp_in:
  code_has cs h hp_code /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\
  wr_ok4 A (A.R EDI) /\ wr_ok4 A (A.R EDI + 4w) ==>
  arun 3 base cs A =
    SOME (wr4 (wr4 A (A.R EDI) (A.R EAX)) (A.R EDI + 4w) 0w with <| R := (EAX =+ 0w) A.R; E := base + n2w (h + 11) |>)
Proof
  strip_tac >>
  `aseq hp_code A =
     SOME (wr4 (wr4 A (A.R EDI) (A.R EAX)) (A.R EDI + 4w) 0w with <| R := (EAX =+ 0w) A.R; E := base + n2w (h + 11) |>)` by
    (fs [hp_code_def, aseq_def, aexec_def, put_def, next_def, scratch_def, dbase_def, baddr_def, combinTheory.APPLY_UPDATE_THM,
         wr4_fields, wr_upd, wr4_upd, enc_length] >>
     `base + n2w h + 11w = base + n2w (h + 11)` by rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >>
     simp [ia32InsTheory.ast_component_equality]) >>
  drule_at (Pos last) seq_straight >> disch_then (qspecl_then [`h`, `cs`, `base`] mp_tac) >>
  impl_tac >- fs [hp_code_def, is_je_def] >> simp [hp_code_def]
QED

(* After the call: the two arguments off the stack, and back to the status. *)
Definition ret_code_def:
  ret_code r h = [SpOp BAdd 8w; jmp_to (h + 6) r]
End

Theorem ret_in:
  code_has cs h (ret_code r h) /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 ==>
  arun 2 base cs A =
    SOME (A with <| R := (ESP =+ A.R ESP + 8w) A.R; F := bop_flags BAdd A.F (A.R ESP) 8w; E := base + n2w r |>)
Proof
  strip_tac >>
  `aseq ([SpOp BAdd 8w] ++ [jmp_to (h + 6) r]) A =
     SOME (A with <| R := (ESP =+ A.R ESP + 8w) A.R; F := bop_flags BAdd A.F (A.R ESP) 8w; E := base + n2w r |>)` by
    (asm_rewrite_tac [jmp_to_def, GSYM word_add_n2w] >> n2w_abbr_tac >>
     simp [aseq_def, aexec_def, next_def, enc_length, bop_res_def, ia32InsTheory.ast_component_equality,
           WORD_LEFT_ADD_DISTRIB]) >>
  drule_at (Pos last) seq_last >> disch_then (qspecl_then [`h`, `cs`, `base`] mp_tac) >>
  impl_tac >- fs [ret_code_def, is_je_def] >> simp []
QED

