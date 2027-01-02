(* The memory the vector loops leave, byte by byte, as the machine's vlanes over vget: the bridge from vec.pnk to vresult. *)
Theory vmVecLanes
Ancestors
  panSem panLang vmProg vmVecProg vmVecFuns vmVecLoops machine arith helpers calls
Libs
  preamble

(* ---- The machine side ---- *)

Theorem load_le_shift:
  !n a b. load_le (\k. m (a + k)) b n = load_le m (a + b) n
Proof
  Induct >> rw[load_le_def, ADD1]
QED

Theorem vget_shift:
  vget ln v k = load_le (\j. v (lane_bytes ln * k + j)) 0 (lane_bytes ln)
Proof
  simp[vget_def, load_le_shift]
QED

Theorem div_mod_step[local]:
  0 < w /\ w <= x ==> x DIV w = (x - w) DIV w + 1 /\ x MOD w = (x - w) MOD w
Proof
  strip_tac >> `x = 1 * w + (x - w)` by simp[] >> pop_assum (fn th => once_rewrite_tac[th]) >>
  simp[ADD_DIV_ADD_DIV, MOD_TIMES]
QED

Theorem foldl_vset:
  !n x. 0 < lane_bytes ln ==>
    FOLDL (\acc k. vset ln acc k (f k)) v (COUNT_LIST n) x =
      if x < n * lane_bytes ln then byte_of (f (x DIV lane_bytes ln)) (x MOD lane_bytes ln) else v x
Proof
  Induct >> rw[COUNT_LIST_SNOC, FOLDL_SNOC] >> simp[vset_def, mem_write_def] >>
  qabbrev_tac `w = lane_bytes ln` >> fs[MULT_CLAUSES] >> rw[] >> gvs[]
  >- (`x DIV w = n /\ x MOD w = x - w * n` suffices_by simp[] >>
      conj_tac >- (irule DIV_UNIQUE >> qexists_tac `x - w * n` >> simp[]) >>
      irule MOD_UNIQUE >> qexists_tac `n` >> simp[])
  >> `x DIV w = n /\ x MOD w = x - w * n` by
       (conj_tac >- (irule DIV_UNIQUE >> qexists_tac `x - w * n` >> simp[]) >>
        irule MOD_UNIQUE >> qexists_tac `n` >> simp[]) >> fs[]
QED

Theorem lanes_bytes_16:
  lanes ln * lane_bytes ln = 16 /\ 0 < lane_bytes ln /\ lane_bytes ln <= 8
Proof
  Cases_on `ln` >> EVAL_TAC
QED

Theorem vlanes_byte:
  vlanes ln f v j = if j < 16 then byte_of (f (j DIV lane_bytes ln)) (j MOD lane_bytes ln) else v j
Proof
  simp[vlanes_def, foldl_vset, lanes_bytes_16]
QED

(* ---- The Pancake side ---- *)

(* A run of stores puts byte j of v at a + j. *)
Theorem stores_own:
  !n m k. k + n <= 16 /\ (!kk. kk < n ==> mem_load_byte m dm be ((a : word64) + n2w (k + kk)) <> NONE) ==>
    !j. k <= j /\ j < k + n ==> mem_load_byte (stores m dm be a v k n) dm be (a + n2w j) = SOME (byte_of v j)
Proof
  Induct >> rw[stores_def] >>
  `mem_load_byte m dm be (a + n2w k) <> NONE` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  Cases_on `j = k`
  >- (gvs[] >> irule EQ_TRANS >> irule_at Any load_stores >> simp[load_st_v, readable_st_v]) >>
  first_x_assum (qspecl_then [`st_byte m dm be (a + n2w k) (byte_of v k)`, `k + 1`] mp_tac) >>
  impl_tac >- (simp[readable_st_v] >> rpt strip_tac >> first_x_assum (qspec_then `SUC kk` mp_tac) >> simp[ADD1]) >>
  disch_then (qspec_then `j` mp_tac) >> simp[]
QED

Theorem lanes_mem_byte:
  !c m i. 0 < wn /\ i + c * wn <= 16 /\
    (!j. i <= j /\ j < 16 ==> mem_load_byte m dm be ((va : word64) + n2w j) <> NONE) ==>
    !j. j < 16 ==>
      mem_load_byte (lanes_mem m dm be va kind f nsh wn B C D i c) dm be (va + n2w j) =
        if i <= j /\ j < i + c * wn then
          SOME (byte_of (lane_res kind f (n2w wn) nsh (load_le (\k. B (i + (j - i) DIV wn * wn + k)) 0 wn)
                           (load_le (\k. C (i + (j - i) DIV wn * wn + k)) 0 wn)
                           (load_le (\k. D (i + (j - i) DIV wn * wn + k)) 0 wn)) ((j - i) MOD wn))
        else mem_load_byte m dm be (va + n2w j)
Proof
  Induct >- rw[lanes_mem_def] >>
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >> simp[lanes_mem_def] >>
  qmatch_goalsub_abbrev_tac `stores m dm be (va + n2w i) R 0 wn` >>
  `i + wn + c * wn <= 16 /\ i + wn <= 16` by (qpat_x_assum `i + SUC c * wn <= 16` mp_tac >> simp[MULT_CLAUSES]) >>
  `!kk. kk < wn ==> mem_load_byte m dm be (va + n2w (i + kk)) <> NONE` by
    (rpt strip_tac >> qpat_x_assum `!j. i <= j /\ _ ==> _` (qspec_then `i + kk` mp_tac) >> simp[]) >>
  first_x_assum (qspecl_then [`stores m dm be (va + n2w i) R 0 wn`, `i + wn`] mp_tac) >>
  impl_tac >- simp[readable_stores] >>
  disch_then (qspec_then `j` mp_tac) >> simp[] >> disch_then (fn th => rewrite_tac[th]) >>
  Cases_on `i + wn <= j /\ j < i + wn + c * wn`
  >- (`i <= j /\ j < i + SUC c * wn` by fs[MULT_CLAUSES] >> simp[] >>
      `0 < wn /\ wn <= j - i` by simp[] >> drule_all div_mod_step >> strip_tac >>
      `j - (i + wn) = j - i - wn` by simp[] >> fs[RIGHT_ADD_DISTRIB] >> simp[Abbr`R`] >>
      simp[LEFT_ADD_DISTRIB]) >>
  simp[] >>
  Cases_on `i <= j /\ j < i + wn`
  >- (`i <= j /\ j < i + SUC c * wn` by fs[MULT_CLAUSES] >> simp[] >>
      `(j - i) DIV wn = 0 /\ (j - i) MOD wn = j - i` by simp[LESS_DIV_EQ_ZERO] >> simp[] >>
      `va + n2w j = (va + n2w i) + n2w (j - i)` by (rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp[]) >>
      pop_assum (fn th => rewrite_tac[th]) >> irule stores_own >> rpt strip_tac >>
      TRY (qpat_x_assum `mem_load_byte _ _ _ _ = NONE` mp_tac >>
           rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp[]) >> simp[]) >>
  `~(i <= j /\ j < i + SUC c * wn)` by fs[MULT_CLAUSES] >> simp[] >>
  irule load_stores >> gen_tac >> strip_tac >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp[]
QED

(* The whole register: byte j of va after the loop is byte j of the machine's vlanes over the lanes' inputs. *)
Theorem lanes_mem_vlanes:
  wn = lane_bytes ln /\ (!j. j < 16 ==> mem_load_byte m dm be ((va : word64) + n2w j) <> NONE) ==>
  !j. j < 16 ==>
    mem_load_byte (lanes_mem m dm be va kind f nsh wn B C D 0 (16 DIV wn)) dm be (va + n2w j) =
      SOME (vlanes ln (\k. lane_res kind f (n2w wn) nsh (vget ln B k) (vget ln C k) (vget ln D k)) D j)
Proof
  rpt strip_tac >> `lanes ln * lane_bytes ln = 16 /\ 0 < lane_bytes ln` by simp[lanes_bytes_16] >>
  `16 DIV lane_bytes ln * lane_bytes ln = 16` by fs[lanes_def] >>
  qspecl_then [`16 DIV wn`, `m`, `0`] mp_tac lanes_mem_byte >> impl_tac >- gvs[] >>
  disch_then (qspec_then `j` mp_tac) >> gvs[] >> simp[vlanes_byte, vget_shift]
QED
