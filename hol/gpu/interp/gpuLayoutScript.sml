(* The loaded dispatch: prep's cells in an arena apart from the rest (dgeom) are the layout interp_dispatch assumes (prep_layout),
   and a kernel load built and prep laid out is run as FahrGPU's dispatch says (loaded_dispatch). *)
Theory gpuLayout
Ancestors
  panSem panLang gpuMachine gpuRep gpuGrp gpuDisp gpuLoadProg gpuLoad
Libs
  preamble wordsLib gpuTacsLib proofManagerLib

(* From gpuLoad, where they are local. *)
val ix_lit = prove(``(b + 8w = ix b 1) /\ (b + 16w = ix b 2) /\ (b + 24w = ix b 3) /\ (b + 32w = ix b 4) /\
   (b + 40w = ix b 5) /\ (b + 48w = ix b 6) /\ (b + 56w = ix b 7) /\ (b + 64w = ix b 8) /\ (b + n2w (8 * j) = ix b j) /\
   ix (ix b i) j = ix b (i + j) /\ ix b 0 = b /\ b + ix c j = ix (b + c) j``,
  rewrite_tac[ix_def, GSYM WORD_ADD_ASSOC, word_add_n2w, LEFT_ADD_DISTRIB, WORD_ADD_0, MULT_CLAUSES] >> EVAL_TAC >> simp[WORD_ADD_ASSOC]);
val ix_inj = prove(``i < 2 ** 61 /\ j < 2 ** 61 ==> (ix b i = ix b j <=> i = j) /\ (ix b i = b <=> i = 0) /\ (b = ix b i <=> i = 0)``,
  strip_tac >> `8 * i < 18446744073709551616 /\ 8 * j < 18446744073709551616` by fs[] >>
  simp[ix_def, WORD_EQ_ADD_LCANCEL, n2w_11] >> rpt conj_tac >>
  TRY (`!a. (b + a = b <=> a = 0w) /\ (b = b + a <=> a = 0w)` by metis_tac[WORD_ADD_INV_0_EQ] >> simp[n2w_11]) >> simp[]);
val exp_at_frame = prove(``!e a. exp_at M ro a e /\ (!x. x IN ro ==> M' x = M x) ==> exp_at M' ro a e``,
  Induct >> rw[exp_at_def, cell_def] >> metis_tac[]);
val stmt_at_frame = prove(``!s a. stmt_at M ro a s /\ (!x. x IN ro ==> M' x = M x) ==> stmt_at M' ro a s``,
  Induct >> rw[stmt_at_def, cell_def] >> metis_tac[exp_at_frame]);
val ix_lit2 = prove(``(b + 72w = ix b 9) /\ (b + 80w = ix b 10) /\ (b + 88w = ix b 11) /\ (b + 96w = ix b 12) /\
   (b + 104w = ix b 13) /\ (b + 112w = ix b 14) /\ (b + 120w = ix b 15) /\ (b + 128w = ix b 16) /\ (b + 136w = ix b 17) /\
   (b + 144w = ix b 18) /\ (b + 152w = ix b 19) /\ (b + 160w = ix b 20) /\ (b + 168w = ix b 21) /\ (b + 176w = ix b 22) /\
   (b + 184w = ix b 23) /\ (b + 192w = ix b 24)``, rewrite_tac[ix_def] >> EVAL_TAC);

(* ---- Where things are ---- *)

(* regions *)
val kc_def = Define `kc k x <=> ?c. c < 25 /\ x = ix k c`;
val lc_def = Define `lc L cap x <=> ?i. i < cap /\ x = ix L i`;
val ac_def = Define `ac ar asz x <=> ?i. i < asz /\ x = ix ar i`;
val tc_def = Define `tc (bt : word64) n x <=> ?b. b < n /\ (x = bt + n2w (16 * b) \/ x = bt + n2w (16 * b + 8))`;
val bc_def = Define `bc (bd : word64) n x <=> ?b. b < n /\ x = bd + n2w (8 * b)`;
val wc_def = Define `wc (baddr : num -> word64) (env : denv) x <=> ?h i. MEM h env.handles /\ i < env.sizes h /\ x = baddr h + n2w (8 * i)`;
val apart_def = Define `apart P Q <=> !x : word64. P x ==> ~Q x`;
val dgeom_def = Define `
  dgeom dm k L cap ar asz bt bd baddr (env : denv) <=>
    asz < 2 ** 61 /\ (!x. ac ar asz x ==> x IN dm /\ x <> 0w) /\
    apart (ac ar asz) (kc k) /\ apart (ac ar asz) (lc L cap) /\ apart (ac ar asz) (tc bt (LENGTH env.handles)) /\
    apart (ac ar asz) (bc bd (LENGTH env.bounds)) /\ apart (ac ar asz) (wc baddr env) /\
    apart (kc k) (lc L cap) /\ apart (kc k) (tc bt (LENGTH env.handles)) /\ apart (kc k) (bc bd (LENGTH env.bounds)) /\
    apart (wc baddr env) (kc k) /\ apart (wc baddr env) (lc L cap) /\ apart (wc baddr env) (tc bt (LENGTH env.handles)) /\
    apart (wc baddr env) (bc bd (LENGTH env.bounds)) /\
    (!h i h' i'. MEM h env.handles /\ i < env.sizes h /\ MEM h' env.handles /\ i' < env.sizes h' /\
                 baddr h + n2w (8 * i) = baddr h' + n2w (8 * i') ==> h = h' /\ i = i') /\
    (!h i. MEM h env.handles /\ i < env.sizes h ==> baddr h + n2w (8 * i) <> 0w)`;
(* arithmetic *)
val lt_lem = prove(``j < g /\ a < (n:num) ==> n * j + a < n * g``,
  strip_tac >> `n * SUC j <= n * g` by (irule LESS_MONO_MULT2 >> decide_tac) >>
  pop_assum mp_tac >> rewrite_tac[MULT_SUC] >> strip_tac >> simp[]);
val div_lem = prove(``a < (n:num) /\ b < n /\ n * j + a = n * j' + b ==> j = j' /\ a = b``,
  strip_tac >> `0 < n` by decide_tac >>
  `(j * n + a) DIV n = j /\ (j' * n + b) DIV n = j' /\ (j * n + a) MOD n = a /\ (j' * n + b) MOD n = b` by
     simp[DIV_MULT, MOD_MULT] >> metis_tac[MULT_COMM]);
(* addresses *)
val ix_add = prove(``ix b a + n2w (8 * i) = ix b (a + i)``,
  rewrite_tac[ix_def, GSYM WORD_ADD_ASSOC, word_add_n2w] >> AP_TERM_TAC >> AP_TERM_TAC >> decide_tac);
val ix_add40 = prove(``ix b a + n2w (40 * i + 8 * c) = ix b (a + (5 * i + c))``,
  rewrite_tac[ix_def, GSYM WORD_ADD_ASSOC, word_add_n2w] >> AP_TERM_TAC >> AP_TERM_TAC >> decide_tac);
val trg_ix = prove(``trg b nr j = ix b (nr * j)``, rewrite_tac[trg_def, ix_def]);
val tfb_ix = prove(``tfb (ix b a) d j = ix b (a + 5 * (d * j))``,
  rewrite_tac[tfb_def, ix_def, GSYM WORD_ADD_ASSOC, word_add_n2w] >> AP_TERM_TAC >> AP_TERM_TAC >> simp[]);
val tsp_ix = prove(``tsp (ix b a) j = ix b (a + j)``, rewrite_tac[tsp_def, ix_add]);
val tix_def = Define `tix nr d F0 C0 (j:num) i <=>
  (?r. r < nr /\ i = nr * j + r) \/ (?a c. a < d /\ c < 5 /\ i = F0 + 5 * (d * j) + (5 * a + c)) \/ i = C0 + j`;
val tcell_tix = prove(``tcell (ix ar (nr * j)) nr (ix ar (F0 + 5 * (d * j))) d (ix ar (C0 + j)) x <=>
     ?i. tix nr d F0 C0 j i /\ x = ix ar i``,
  rw[tcell_def, tix_def, ix_add, ix_add40] >> metis_tac[]);
val five_lem = prove(``a < d /\ c < 5 ==> 5 * a + c < 5 * (d:num)``, decide_tac);
val fr_lt = prove(``j < gn /\ a < (d:num) /\ c < 5 ==> 5 * (d * j) + (5 * a + c) < gn * d * 5``,
  strip_tac >> drule_all five_lem >> strip_tac >> qspecl_then [`j`, `gn`, `5 * a + c`, `5 * d`] mp_tac (Q.GENL [`j`, `g`, `a`, `n`] lt_lem) >>
  simp[]);
val rg_lt = prove(``j < gn /\ r < nr ==> nr * j + r < gn * (nr:num)``,
  strip_tac >> qspecl_then [`j`, `gn`, `r`, `nr`] mp_tac (Q.GENL [`j`, `g`, `a`, `n`] lt_lem) >> simp[]);
val tix_lt = prove(``j < gn /\ tix nr d (gn * nr) (gn * nr + gn * d * 5) j i ==>
    i < gn * nr + gn * d * 5 + gn /\
    ((?r. r < nr /\ i = nr * j + r) ==> i < gn * nr) /\
    ((?a c. a < d /\ c < 5 /\ i = gn * nr + 5 * (d * j) + (5 * a + c)) ==> gn * nr <= i /\ i < gn * nr + gn * d * 5)``,
  rewrite_tac[tix_def] >> strip_tac >> rpt conj_tac >> rpt strip_tac >> rveq >>
  TRY (qspecl_then [`j`, `gn`, `r`, `nr`] mp_tac (Q.GENL [`j`, `gn`, `r`, `nr`] rg_lt) >> asm_rewrite_tac[] >> decide_tac) >>
  TRY (qspecl_then [`j`, `gn`, `a`, `d`, `c`] mp_tac (Q.GENL [`j`, `gn`, `a`, `d`, `c`] fr_lt) >> asm_rewrite_tac[] >> decide_tac) >>
  decide_tac);
val tix_apart = prove(``j < gn /\ j' < gn /\ j <> j' /\ tix nr d (gn * nr) (gn * nr + gn * d * 5) j i ==>
    ~tix nr d (gn * nr) (gn * nr + gn * d * 5) j' i``,
  rewrite_tac[tix_def] >> strip_tac >> rpt strip_tac >> rveq >>
  TRY (qspecl_then [`j`, `gn`, `r`, `nr`] mp_tac (Q.GENL [`j`, `gn`, `r`, `nr`] rg_lt) >> asm_rewrite_tac[] >> strip_tac) >>
  TRY (qspecl_then [`j'`, `gn`, `r'`, `nr`] mp_tac (Q.GENL [`j`, `gn`, `r`, `nr`] rg_lt) >> asm_rewrite_tac[] >> strip_tac) >>
  TRY (qspecl_then [`j'`, `gn`, `r`, `nr`] mp_tac (Q.GENL [`j`, `gn`, `r`, `nr`] rg_lt) >> asm_rewrite_tac[] >> strip_tac) >>
  TRY (qspecl_then [`j`, `gn`, `a`, `d`, `c`] mp_tac (Q.GENL [`j`, `gn`, `a`, `d`, `c`] fr_lt) >> asm_rewrite_tac[] >> strip_tac) >>
  TRY (qspecl_then [`j'`, `gn`, `a`, `d`, `c`] mp_tac (Q.GENL [`j`, `gn`, `a`, `d`, `c`] fr_lt) >> asm_rewrite_tac[] >> strip_tac) >>
  TRY (qspecl_then [`j'`, `gn`, `a'`, `d`, `c'`] mp_tac (Q.GENL [`j`, `gn`, `a`, `d`, `c`] fr_lt) >> asm_rewrite_tac[] >> strip_tac) >>
  TRY (decide_tac) >>
  TRY (qspecl_then [`r`, `nr`, `r'`, `j`, `j'`] mp_tac (Q.GENL [`a`, `n`, `b`, `j`, `j'`] div_lem) >> asm_rewrite_tac[] >> NO_TAC) >>
  TRY (qspecl_then [`5 * a + c`, `5 * d`, `5 * a' + c'`, `j`, `j'`] mp_tac (Q.GENL [`a`, `n`, `b`, `j`, `j'`] div_lem) >>
       imp_res_tac five_lem >> asm_rewrite_tac[] >> fs[] >> NO_TAC));
val drd_def = Define `drd ro k bt bd (env : denv) =
  ro UNION {x | kc k x \/ tc bt (LENGTH env.handles) x \/ bc bd (LENGTH env.bounds) x}`;
val ac_out = prove(``dgeom dm k L cap ar asz bt bd baddr env /\ (!x. x IN ro ==> lc L cap x) /\ i < asz ==>
    ix ar i IN dm /\ ix ar i <> 0w /\ ~(ix ar i IN drd ro k bt bd env) /\
    !h i'. MEM h env.handles /\ i' < env.sizes h ==> ix ar i <> baddr h + n2w (8 * i')``,
  rw[dgeom_def, drd_def, apart_def] >> `ac ar asz (ix ar i)` by (simp[ac_def] >> metis_tac[]) >>
  TRY (strip_tac >> res_tac >> NO_TAC) >> metis_tac[wc_def]);
val wc_out = prove(``dgeom dm k L cap ar asz bt bd baddr env /\ (!x. x IN ro ==> lc L cap x) /\ MEM h env.handles /\ i < env.sizes h ==>
    ~(baddr h + n2w (8 * i) IN drd ro k bt bd env)``,
  rw[dgeom_def, drd_def, apart_def] >> `wc baddr env (baddr h + n2w (8 * i))` by (simp[wc_def] >> metis_tac[]) >>
  strip_tac >> res_tac);
val kc_in = prove(``dgeom dm k L cap ar asz bt bd baddr env /\ (!x. x IN ro ==> lc L cap x) /\ c < 25 ==>
    ix k c IN drd ro k bt bd env /\ ~(ix k c IN ro) /\
    (!b. b < LENGTH env.handles ==> ix k c <> bt + n2w (16 * b) /\ ix k c <> bt + n2w (16 * b + 8)) /\
    (!b. b < LENGTH env.bounds ==> ix k c <> bd + n2w (8 * b))``,
  rw[dgeom_def, drd_def, apart_def] >> `kc k (ix k c)` by (simp[kc_def] >> metis_tac[]) >>
  TRY (metis_tac[]) >> strip_tac >> res_tac >> fs[tc_def, bc_def] >> metis_tac[]);
val ix_ne = prove(``a < 2 ** 61 /\ b < 2 ** 61 /\ a <> b ==> ix ar a <> ix ar b``, metis_tac[ix_inj]);
val W0 = ``env.gs * nr + env.gs * d * 5 + env.gs``;
val _ = g `dgeom dm k L cap ar asz bt bd baddr env /\ (!x. x IN ro ==> lc L cap x) /\ 0 < env.gs /\
   env.gs * nr + env.gs * d * 5 + env.gs + env.wsize <= asz ==>
   dlayout (drd ro k bt bd env) k ro env bt bd baddr (ix ar (env.gs * nr + env.gs * d * 5 + env.gs)) ar nr
           (ix ar (env.gs * nr)) d (ix ar (env.gs * nr + env.gs * d * 5)) /\
   taddrs dm env ar nr (ix ar (env.gs * nr)) d (ix ar (env.gs * nr + env.gs * d * 5))`;
val _ = e (strip_tac >> `asz < 2 ** 61` by fs[dgeom_def] >>
  `(!i. i < asz ==> ix ar i IN dm /\ ix ar i <> 0w /\ ~(ix ar i IN drd ro k bt bd env) /\
      !h i'. MEM h env.handles /\ i' < env.sizes h ==> ix ar i <> baddr h + n2w (8 * i'))` by metis_tac[ac_out] >>
  `!h i. MEM h env.handles /\ i < env.sizes h ==> ~(baddr h + n2w (8 * i) IN drd ro k bt bd env)` by metis_tac[wc_out] >>
  `!c. c < 25 ==> ix k c IN drd ro k bt bd env /\ ~(ix k c IN ro) /\
      (!b. b < LENGTH env.handles ==> ix k c <> bt + n2w (16 * b) /\ ix k c <> bt + n2w (16 * b + 8)) /\
      (!b. b < LENGTH env.bounds ==> ix k c <> bd + n2w (8 * b))` by metis_tac[kc_in] >>
  `nr <= env.gs * nr /\ 5 * d <= env.gs * d * 5` by (conj_tac >> irule LESS_EQ_TRANS >| [qexists_tac `1 * nr`, qexists_tac `1 * d * 5`] >>
      conj_tac >> TRY (simp[] >> NO_TAC) >> irule LESS_MONO_MULT2 >> simp[] >> TRY (irule LESS_MONO_MULT2) >> simp[]) >>
  `!i. i < asz ==> ix ar i IN dm` by metis_tac[] >>
  `!i. i < env.gs * nr + env.gs * d * 5 + env.gs ==> i < asz` by decide_tac >>
  `asz < 2305843009213693952` by (qpat_x_assum `asz < _` mp_tac >> simp[]) >>
  `nr < 2305843009213693952 /\ d < 2305843009213693952 /\ env.gs * nr < 2305843009213693952` by decide_tac >>
  rewrite_tac[dlayout_def, glayout_def, layout_def, taddrs_def, wcell_def, vcell_def, trg_ix, tfb_ix, tsp_ix, tcell_tix] >>
  rpt conj_tac >| [
  ALL_TAC,
  rewrite_tac[ix_lit2] >> rpt gen_tac >> strip_tac >> rveq >> rpt conj_tac >> rpt strip_tac >>
     TRY (qpat_x_assum `!c. c < 25 ==> _` (qspec_then `18` (mp_tac o SIMP_RULE arith_ss [])) >> metis_tac[] >> NO_TAC) >>
     TRY (qpat_x_assum `!c. c < 25 ==> _` (qspec_then `19` (mp_tac o SIMP_RULE arith_ss [])) >> metis_tac[] >> NO_TAC) >>
     TRY (qpat_x_assum `!c. c < 25 ==> _` (qspec_then `22` (mp_tac o SIMP_RULE arith_ss [])) >> metis_tac[] >> NO_TAC),
  simp[] >> decide_tac,
  simp[] >> decide_tac,
  simp[] >> decide_tac,
  rpt strip_tac >> rewrite_tac[GSYM ix_def] >> qpat_x_assum `!i. i < asz ==> ix ar i IN dm` irule >> decide_tac,
  rpt strip_tac >> qpat_x_assum `!i. i < asz ==> ix ar i IN dm` irule >> first_x_assum irule >> decide_tac,
  rpt strip_tac >> rewrite_tac[ix_add40] >> qpat_x_assum `!i. i < asz ==> ix ar i IN dm` irule >>
     qpat_x_assum `!i. i < _ + _ + env.gs ==> i < asz` irule >>
     qspecl_then [`j`, `env.gs`, `i`, `d`, `c`] mp_tac (Q.GENL [`j`, `gn`, `a`, `d`, `c`] fr_lt) >> asm_rewrite_tac[] >> decide_tac]);
val W0 = ``env.gs * nr + env.gs * d * 5 + env.gs``;
val tixb = fn j => fn i => qspecl_then [j, `env.gs`, `nr`, `d`, i] mp_tac (Q.GENL [`j`, `gn`, `nr`, `d`, `i`] tix_lt) >> asm_rewrite_tac[] >> strip_tac;
val vl = rpt strip_tac >> qpat_x_assum `vloc _ _ _` (strip_assume_tac o REWRITE_RULE [vloc_def]) >> rveq >>
         rewrite_tac[addr_def, ix_add];
val _ = e (rpt gen_tac >> strip_tac >> rpt conj_tac >| [ALL_TAC, ALL_TAC,
  rewrite_tac[ix_lit2] >> rpt gen_tac >> strip_tac >> rveq >> rpt conj_tac >> rpt strip_tac >>
    FIRST (map (fn n => qpat_x_assum `!c. c < 25 ==> _` (qspec_then n (mp_tac o SIMP_RULE arith_ss [])) >> metis_tac[] >> NO_TAC)
                [`14`, `15`, `16`, `17`, `20`, `21`])]);
val _ = e (
  gen_tac >> strip_tac >> rpt conj_tac >| map (fn t => TRY (t >> NO_TAC)) [
    simp[drd_def, SUBSET_DEF],
    rpt strip_tac >> rewrite_tac[GSYM ix_def] >> metis_tac[],
    rw[drd_def, tc_def] >> metis_tac[],
    rw[drd_def, bc_def] >> metis_tac[],
    rpt gen_tac >> strip_tac >> rveq >> tixb `j` `i` >> conj_tac
    >- (qpat_x_assum `!i. i < asz ==> _ /\ _` (qspec_then `i` mp_tac) >> simp[])
    >- (vl
        >- (qpat_x_assum `!i. i < asz ==> _ /\ _` (qspec_then `i` mp_tac) >> simp[])
        >- (irule ix_ne >> decide_tac)),
    vl >- metis_tac[] >- (qpat_x_assum `!i. i < asz ==> _ /\ _` (qspec_then `^W0 + i` mp_tac) >> simp[]),
    rpt gen_tac >> strip_tac >> rpt (qpat_x_assum `vloc _ _ _` (strip_assume_tac o REWRITE_RULE [vloc_def])) >> rveq >>
      qpat_x_assum `addr _ _ _ = _` (mp_tac o REWRITE_RULE [addr_def, ix_add]) >> simp[]
      >- (fs[dgeom_def] >> metis_tac[])
      >- (qpat_x_assum `!i. i < asz ==> _ /\ _` (qspec_then `^W0 + i'` mp_tac) >> simp[] >> metis_tac[])
      >- (qpat_x_assum `!i. i < asz ==> _ /\ _` (qspec_then `^W0 + i` mp_tac) >> simp[] >> metis_tac[])
      >- (strip_tac >> CCONTR_TAC >> qpat_x_assum `ix _ _ = _` mp_tac >> irule ix_ne >> decide_tac),
    rpt strip_tac >> pop_assum mp_tac >> rewrite_tac[ix_add, ix_add40] >> irule ix_ne >>
      qspecl_then [`j`, `env.gs`, `r`, `nr`] mp_tac (Q.GENL [`j`, `gn`, `r`, `nr`] rg_lt) >>
      qspecl_then [`j`, `env.gs`, `i`, `d`, `j'`] mp_tac (Q.GENL [`j`, `gn`, `a`, `d`, `c`] fr_lt) >> asm_rewrite_tac[] >> decide_tac,
    rpt strip_tac >> pop_assum mp_tac >> rewrite_tac[ix_add] >> irule ix_ne >>
      qspecl_then [`j`, `env.gs`, `r`, `nr`] mp_tac (Q.GENL [`j`, `gn`, `r`, `nr`] rg_lt) >> asm_rewrite_tac[] >> decide_tac,
    rpt strip_tac >> pop_assum mp_tac >> rewrite_tac[ix_add40] >> irule ix_ne >>
      qspecl_then [`j`, `env.gs`, `i`, `d`, `j'`] mp_tac (Q.GENL [`j`, `gn`, `a`, `d`, `c`] fr_lt) >> asm_rewrite_tac[] >> decide_tac]);
val _ = e (rpt gen_tac >> strip_tac >> rveq >> tixb `j` `i`);
val vl2 = rpt strip_tac >> rpt (qpat_x_assum `vloc _ _ _` (strip_assume_tac o REWRITE_RULE [vloc_def])) >> rveq >>
          RULE_ASSUM_TAC (REWRITE_RULE [addr_def, ix_add]) >> rewrite_tac[addr_def, ix_add];
fun ne_tac a b = qspecl_then [a, b, `ar`] mp_tac (Q.GENL [`a`, `b`, `ar`] ix_ne) >> (impl_tac >- decide_tac) >> metis_tac[];
val big = `!i. i < asz ==> _ /\ _`;
val _ = e (`i < asz` by (qpat_x_assum `!i. i < _ + _ + env.gs ==> _` irule >> first_assum ACCEPT_TAC) >> conj_tac
  >- (qpat_x_assum big (qspec_then `i` mp_tac) >> asm_rewrite_tac[] >> metis_tac[])
  >- (vl2 >| [qpat_x_assum big (qspec_then `i` mp_tac) >> asm_rewrite_tac[] >> metis_tac[],
              ne_tac `i` `^W0 + i'`]));
val _ = e (vl2 >| [metis_tac[],
                   `^W0 + i < asz` by decide_tac >> qpat_x_assum big (qspec_then `^W0 + i` mp_tac) >> asm_rewrite_tac[] >> metis_tac[]]);
val _ = e (vl2 >| [
   qpat_x_assum `dgeom _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [dgeom_def]) >> metis_tac[],
   `^W0 + i' < asz` by decide_tac >> qpat_x_assum big (qspec_then `^W0 + i'` mp_tac) >> asm_rewrite_tac[] >> metis_tac[],
   `^W0 + i < asz` by decide_tac >> qpat_x_assum big (qspec_then `^W0 + i` mp_tac) >> asm_rewrite_tac[] >> metis_tac[],
   `i = i'` suffices_by simp[] >> CCONTR_TAC >> qpat_x_assum `ix _ _ = ix _ _` mp_tac >> ne_tac `^W0 + i` `^W0 + i'`]);
val _ = e (rpt gen_tac >> strip_tac >> rveq >> rpt strip_tac);
val _ = e (tixb `i` `i'` >> tixb `j` `i''` >>
  `i' = i''` by (CCONTR_TAC >> qpat_x_assum `ix _ _ = ix _ _` mp_tac >> ne_tac `i'` `i''`) >> rveq >>
  qspecl_then [`i`, `env.gs`, `j`, `nr`, `d`, `i'`] mp_tac (Q.GENL [`j`, `gn`, `j'`, `nr`, `d`, `i`] tix_apart) >> asm_rewrite_tac[]);
val prep_layout = save_thm ("prep_layout", top_thm ());
val _ = drop ();
(* The control cells prep writes, as dispatch reads them. *)
val prep_at_def = Define `
  prep_at (M : word64 -> 64 word_lab) k ar nr d ba sh gs ng <=>
    M k = Word ar /\ M (k + 8w) = Word (n2w nr) /\ M (k + 16w) = Word (ix ar (gs * nr)) /\
    M (k + 24w) = Word (ix ar (gs * nr + gs * d * 5)) /\ M (k + 32w) = Word (n2w d) /\ M (k + 40w) = Word ba /\
    M (k + 64w) = Word (ix ar (gs * nr + gs * d * 5 + gs)) /\ M (k + 72w) = Word (n2w sh) /\
    M (k + 96w) = Word (n2w gs) /\ M (k + 104w) = Word (n2w ng)`;
val prep_mem_at = prove(``prep_at (prep_mem M k ar nr d ba sh gs ng) k ar nr d ba sh gs ng``,
  rewrite_tac[prep_at_def, prep_mem_def, ix_lit, ix_lit2] >> simp[APPLY_UPDATE_THM, ix_inj]);
val nodes_lc = prove(``s + 8 <= cap ==> !x. x IN nodes L 0 s ==> lc L cap x``,
  rw[nodes_def, lc_def] >> qexists_tac `i` >> simp[]);
val prep_mem_other = prove(``(!c. c < 25 ==> x <> ix k c) ==> prep_mem M k ar nr d ba sh gs ng x = M x``,
  strip_tac >> map_every (fn c => qpat_assum `!c. _` (assume_tac o SIMP_RULE arith_ss [ix_lit] o Q.SPEC c))
     [`0`, `1`, `2`, `3`, `4`, `5`, `8`, `9`, `12`, `13`] >>
  rewrite_tac[prep_mem_def, APPLY_UPDATE_THM] >> rpt (IF_CASES_TAC >- (rveq >> fs[])) >> rewrite_tac[]);
val prep_load_at = prove(``dgeom dm k L cap ar asz bt bd baddr env /\ scells kern.body + 8 <= cap /\ load_at M L kern ==>
    load_at (prep_mem M k ar nr d ba sh gs ng) L kern``,
  strip_tac >> `!i. i < cap ==> !c. c < 25 ==> ix L i <> ix k c` by
     (fs[dgeom_def, apart_def, kc_def, lc_def] >> metis_tac[]) >>
  `!i. 4 <= i /\ i < 8 ==> prep_mem M k ar nr d ba sh gs ng (ix L i) = M (ix L i)` by
     (rpt strip_tac >> irule prep_mem_other >> rpt strip_tac >> qpat_x_assum `!i. i < cap ==> _` (qspec_then `i` mp_tac) >>
      (impl_tac >- decide_tac) >> metis_tac[]) >>
  fs[load_at_def] >> irule stmt_at_frame >> qexists_tac `M` >> rw[nodes_def] >> irule prep_mem_other >>
  rpt strip_tac >> qpat_x_assum `!i. i < cap ==> _` (qspec_then `i` mp_tac) >> (impl_tac >- decide_tac) >> metis_tac[]);
(* A cell outside the working space, the control block and the buffers' words is none a dispatch writes. *)
val frame_out = prove(``env.gs = gs /\ env.wsize = sh /\ asz < 2 ** 61 /\ gs * nr + gs * d * 5 + gs + sh <= asz /\
    ~ac ar asz x /\ ~kc k x /\ ~wc baddr env x ==>
    (!j. j < gs ==> ~tcell (trg ar nr j) nr (tfb (ix ar (gs * nr)) d j) d (tsp (ix ar (gs * nr + gs * d * 5)) j) x) /\
    (!g a. vloc env g a ==> x <> addr baddr (ix ar (gs * nr + gs * d * 5 + gs)) a) /\ ~vcell k x /\ ~wcell k x``,
  strip_tac >> rpt conj_tac
  >- (rpt strip_tac >> pop_assum mp_tac >> rewrite_tac[trg_ix, tfb_ix, tsp_ix, tcell_tix] >> strip_tac >> rveq >>
      qspecl_then [`j`, `env.gs`, `nr`, `d`, `i`] mp_tac (Q.GENL [`j`, `gn`, `nr`, `d`, `i`] tix_lt) >> asm_rewrite_tac[] >>
      strip_tac >> qpat_x_assum `~ac _ _ _` mp_tac >> rewrite_tac[ac_def] >> simp[] >> qexists_tac `i` >> simp[])
  >- (rpt gen_tac >> strip_tac >> qpat_x_assum `vloc _ _ _` (strip_assume_tac o REWRITE_RULE [vloc_def]) >> rveq >>
      rewrite_tac[addr_def, ix_add] >> strip_tac >> rveq
      >- (qpat_x_assum `~wc _ _ _` mp_tac >> simp[wc_def] >> metis_tac[])
      >- (qpat_x_assum `~ac _ _ _` mp_tac >> simp[ac_def] >> qexists_tac `env.gs * nr + env.gs * d * 5 + env.gs + i` >> simp[])) >>
  strip_tac >> qpat_x_assum `~kc _ _` mp_tac >> rewrite_tac[kc_def] >> fs[vcell_def, wcell_def, ix_lit2] >>
  FIRST (map (fn n => qexists_tac n >> simp[] >> NO_TAC) [`14`, `15`, `16`, `17`, `18`, `19`, `20`, `21`, `22`]));
val _ = g `dkernel WS = SOME kern /\ scells kern.body + 8 <= cap /\ load_at t.memory L kern /\
   prep_at t.memory k ar (snr kern.body) (sdepth kern.body) (ix L 8) kern.shared gs ngroups /\
   0 < gs /\ gs < 2 ** 24 /\ 0 < ngroups /\ ngroups < 2 ** 64 /\ snr kern.body < 2 ** 24 /\ sdepth kern.body < 2 ** 24 /\
   gs * snr kern.body + gs * sdepth kern.body * 5 + gs + kern.shared <= asz /\
   env = denv kern bufs handles bounds ngroups gs /\
   dgeom t.memaddrs k L cap ar asz bt bd baddr env /\ (!c. c < 25 ==> ix k c IN t.memaddrs) /\ (!i. i < cap ==> ix L i IN t.memaddrs) /\
   t.locals = FEMPTY |+ («k», ValWord k) /\
   gmem_at t.memory t.memaddrs k env bt baddr (ix ar (gs * snr kern.body + gs * sdepth kern.body * 5 + gs)) 0 mi /\
   (!h i. mi (G h i) = buf_mem bufs (G h i)) /\ bounds_at t.memory t.memaddrs k env bd /\
   gpu_in t.code /\ ops_in t.code /\
   grclk env (dispatch_fuel env kern + 1) (dispatch_fuel env kern) (snr kern.body) 0 ngroups (init_thread kern) (buf_mem bufs)
     <= (t : (64, 'ffi) panSem$state).clock ==>
   ?ck M'. evaluate (dispatch_body, t) = (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
           (!b i. b < LENGTH handles /\ i < buf_size bufs (EL b handles) ==>
                  M' (baddr (EL b handles) + n2w (8 * i)) =
                  Word (w2w (EL i (EL (EL b handles) (dispatch kern bufs handles bounds ngroups gs))))) /\
           !x. ~ac ar asz x /\ ~kc k x /\ ~wc baddr env x ==> M' x = t.memory x`;
val _ = e (strip_tac >> drule dkernel_ok >> strip_tac >>
  `env.gs = gs /\ env.ngroups = ngroups /\ env.wsize = kern.shared` by simp[denv_def] >>
  mp_tac (Q.INST [`ro` |-> `nodes L 0 (scells kern.body)`, `dm` |-> `(t : (64, 'ffi) panSem$state).memaddrs`, `nr` |-> `snr kern.body`,
                  `d` |-> `sdepth kern.body`] prep_layout) >>
  (impl_tac >- (simp[] >> metis_tac[nodes_lc])) >> strip_tac >>
  mp_tac (Q.INST [`RB` |-> `ar`, `nr` |-> `snr kern.body`, `FB` |-> `ix ar (gs * snr kern.body)`,
                  `SB` |-> `ix ar (gs * snr kern.body + gs * sdepth kern.body * 5)`, `d` |-> `sdepth kern.body`, `ba` |-> `ix L 8`,
                  `ro` |-> `nodes L 0 (scells kern.body)`, `rd` |-> `drd (nodes L 0 (scells kern.body)) k bt bd env`,
                  `w` |-> `ix ar (gs * snr kern.body + gs * sdepth kern.body * 5 + gs)`] interp_dispatch) >>
  impl_tac);
val _ = e (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (qpat_x_assum `prep_at _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [prep_at_def]) >> first_assum ACCEPT_TAC) >>
  TRY (fs[load_at_def] >> NO_TAC) >>
  TRY (simp[] >> NO_TAC) >> TRY (fs[] >> NO_TAC) >>
  TRY (rewrite_tac[GSYM ix_def] >> first_assum ACCEPT_TAC) >>
  TRY (rw[nodes_def, SUBSET_DEF] >> qpat_x_assum `!i. i < cap ==> _` irule >> decide_tac) >>
  TRY (qpat_x_assum `dlayout _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >> qpat_x_assum `env.gs = gs` (fn th => rewrite_tac[th]) >> NO_TAC) >>
  TRY (qpat_x_assum `taddrs _ _ _ _ _ _ _` mp_tac >> qpat_x_assum `env.gs = gs` (fn th => rewrite_tac[th]) >> NO_TAC));
val _ = e (strip_tac >> qexistsl_tac [`ck`, `M'`] >> asm_rewrite_tac[] >> rpt strip_tac >>
  qpat_x_assum `!x. _ ==> M' x = _` irule >>
  mp_tac (Q.INST [`nr` |-> `snr kern.body`, `d` |-> `sdepth kern.body`, `sh` |-> `kern.shared`] frame_out) >>
  impl_tac >- fs[dgeom_def] >> simp[] >> rpt strip_tac >> res_tac);
val loaded_dispatch = save_thm ("loaded_dispatch", top_thm ());
val _ = drop ();
