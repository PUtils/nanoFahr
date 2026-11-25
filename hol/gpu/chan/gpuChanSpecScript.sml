(* Facts about chan_step that chan.pnk relies on, before any Pancake: a dispatch of no threads changes nothing; the rank and the work
   held at a cap c compute the same comparisons with c as the numbers themselves; and a kernel's cells are at most four per word of
   its body, which sizes the loader's slack. *)
Theory gpuChanSpec
Ancestors
  gpuMachine gpuChannel words list rich_list arithmetic indexedLists
Libs
  wordsLib

(* ---- No threads ---- *)

Theorem write_back_buf_mem:
  write_back (buf_mem bufs) bufs = bufs
Proof
  rw[write_back_def, LIST_EQ_REWRITE, EL_MAPi] >> rw[LIST_EQ_REWRITE, buf_mem_def]
QED

Theorem dispatch_no_threads:
  ng * gs = 0 ==> dispatch k bufs hs bs ng gs = bufs
Proof
  rw[dispatch_def, dispatch_fuel_def, denv_def, fixed_run_def, init_sys_def] >> fs[MULT_CLAUSES, write_back_buf_mem]
QED

(* ---- Numbers held at a cap ---- *)

Theorem le_mul[local]:
  (c : num) <= x /\ 0 < y ==> c <= x * y
Proof
  strip_tac >> Cases_on `y` >> fs[MULT_CLAUSES]
QED

Theorem min_mul:
  MIN (x * y) (c : num) = MIN (MIN x c * MIN y c) c
Proof
  Cases_on `y = 0` >- simp[] >> Cases_on `x = 0` >- simp[] >>
  Cases_on `x < c /\ y < c` >- simp[MIN_DEF] >>
  `c <= x * y /\ c <= MIN x c * MIN y c` suffices_by (rw[MIN_DEF] >> fs[]) >>
  fs[NOT_LESS]
  >- (`MIN x c = c` by rw[MIN_DEF] >> simp[] >> irule le_mul >> fs[])
  >- (`MIN y c = c` by rw[MIN_DEF] >> simp[] >> ONCE_REWRITE_TAC[MULT_COMM] >> irule le_mul >> fs[])
QED

Theorem min_seq:
  MIN (a + b + 1) (c : num) = MIN (MIN a c + MIN b c + 1) c
Proof
  rw[MIN_DEF]
QED

Theorem min_both[local]:
  (c : num) <= a /\ c <= b ==> MIN a c = MIN b c
Proof
  rw[MIN_DEF]
QED

Theorem le_add2[local]:
  (c : num) <= a ==> c <= a + 2
Proof
  decide_tac
QED

Theorem min_loop:
  MIN (b * (s + 2) + 2) (c : num) = MIN (MIN b c * (MIN s c + 2) + 2) c
Proof
  Cases_on `s < c`
  >- (`MIN s c = s` by rw[MIN_DEF] >> pop_assum SUBST1_TAC >> Cases_on `b < c`
      >- (`MIN b c = b` by rw[MIN_DEF] >> pop_assum SUBST1_TAC >> REFL_TAC) >>
      `MIN b c = c` by rw[MIN_DEF] >> pop_assum SUBST1_TAC >>
      irule min_both >> conj_tac >> irule le_add2 >> irule le_mul >> decide_tac) >>
  `MIN s c = c` by rw[MIN_DEF] >> pop_assum SUBST1_TAC >> Cases_on `b = 0`
  >- (`MIN b c = 0` by rw[MIN_DEF] >> asm_rewrite_tac[MULT_CLAUSES]) >>
  Cases_on `c = 0` >- (rw[MIN_DEF]) >>
  irule min_both >> conj_tac >> irule le_add2
  >- (ONCE_REWRITE_TAC[MULT_COMM] >> irule le_mul >> decide_tac)
  >- (ONCE_REWRITE_TAC[MULT_COMM] >> irule le_mul >> rw[MIN_DEF] >> decide_tac)
QED

(* The work chan.pnk compares with max_work: each factor held at c, the product held at c. *)
Theorem min_fuel:
  MIN (ng * gs * r) (c : num) = MIN (MIN (MIN ng c * MIN gs c) c * MIN r c) c
Proof
  `MIN (ng * gs) c = MIN (MIN ng c * MIN gs c) c` by MATCH_ACCEPT_TAC min_mul >>
  irule EQ_TRANS >> qexists_tac `MIN (MIN (ng * gs) c * MIN r c) c` >> conj_tac
  >- MATCH_ACCEPT_TAC min_mul >>
  pop_assum SUBST1_TAC >> REFL_TAC
QED

Theorem min_cap:
  (MIN x (m + 1) <= m <=> x <= (m : num)) /\ (MIN x (m + 1) = m + 1 <=> m < x)
Proof
  rw[MIN_DEF]
QED

(* ---- A kernel's cells against its words ---- *)

Theorem exp_cells_words:
  !f ws e r. dec_exp f ws = SOME (e, r) ==> exp_cells e + 2 * LENGTH r <= 2 * LENGTH ws
Proof
  Induct >> simp[dec_exp_def] >> rpt gen_tac >> Cases_on `ws` >> simp[] >> rw[] >> gvs[AllCaseEqs(), exp_cells_def] >>
  res_tac >> fs[]
QED

Theorem dec_space_len[local]:
  dec_space ws = SOME (sp, r) ==> LENGTH r + 1 = LENGTH ws
Proof
  rw[dec_space_def] >> gvs[AllCaseEqs()]
QED

Theorem stmt_cells_words:
  !f ws s r. dec_stmt f ws = SOME (s, r) ==> stmt_cells s + 4 * LENGTH r <= 4 * LENGTH ws
Proof
  Induct >> simp[dec_stmt_def] >> rpt gen_tac >> Cases_on `ws` >> simp[] >> rw[] >> gvs[AllCaseEqs(), stmt_cells_def] >>
  imp_res_tac exp_cells_words >> imp_res_tac dec_space_len >> res_tac >> fs[]
QED

Theorem kernel_cells_words:
  dec_kernel ws = SOME k ==> kernel_cells k <= 4 * LENGTH ws + 4
Proof
  rw[dec_kernel_def, kernel_cells_def] >> gvs[AllCaseEqs()] >> imp_res_tac stmt_cells_words >> fs[]
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "gpuChanSpec");
