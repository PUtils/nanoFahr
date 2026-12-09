(* Backend W, NTL to WebAssembly (docs/design/translator-wasm.md): the labels around the code, and the bytes of memory.

   Nothing here is trusted: it is proved from wasmCore.

   The code runs inside labels: those of the blocks the dispatch nests, of the loop around them, of the function, and of an `if`
   inside an operation. `plug fs es` is es inside the labels fs, innermost first, each with the instructions after it. A step of es
   is a step of plug fs es (rtc_plug); a br l found in es leaves l + 1 of them and goes on with the continuation of the last
   (rnext_break); a label whose body is done is left (rnext_exit).

   Memory is a list of bytes, read eight at a time by mem_d, little-endian. A store is write_mem of le_bytes; what each changes and
   keeps is said byte by byte (el_write), and a read depends only on the bytes it reads (mem_d_cong, take_drop_cong). *)
Theory wasmCtx
Ancestors
  wasmCore wasmStep relation list rich_list arithmetic words
Libs
  wordsLib

(* ---- Labels ---- *)

Definition plug_def:
  plug [] es = es /\
  plug (((n : num), (k : instr list), (r : instr list)) :: fs) es = plug fs (Label n k es :: r)
End

Definition fr_def:
  fr (c : instr list) = (0n, ([] : instr list), c)
End

Definition zeros_def:
  zeros (fs : (num # instr list # instr list) list) <=> EVERY (\f. FST f = 0) fs
End

Theorem red_plug:
  !fs es es'. red imports hf c [] es = RStep c' es' ==> red imports hf c [] (plug fs es) = RStep c' (plug fs es')
Proof
  Induct >- simp [plug_def] >> PairCases >> rw [plug_def] >> first_x_assum irule >>
  drule red_label >> simp []
QED

Theorem rnext_plug:
  rnext imports hf (c, es) (c', es') ==> rnext imports hf (c, plug fs es) (c', plug fs es')
Proof
  rw [rnext_def] >> irule red_plug >> simp []
QED

Theorem rtc_plug:
  !x y. RTC (rnext imports hf) x y ==> RTC (rnext imports hf) (FST x, plug fs (SND x)) (FST y, plug fs (SND y))
Proof
  ho_match_mp_tac RTC_lifts_monotonicities >> Cases >> Cases >> simp [rnext_plug]
QED

Theorem rtc_plug_pair:
  RTC (rnext imports hf) (c, es) (c', es') ==> RTC (rnext imports hf) (c, plug fs es) (c', plug fs es')
Proof
  strip_tac >> drule rtc_plug >> simp []
QED

Theorem red_plug_break:
  !fs es d. red imports hf c [] es = RBreak d [] /\ d < LENGTH fs /\ zeros fs ==>
            red imports hf c [] (plug fs es) = RStep c (plug (DROP (SUC d) fs) (FST (SND (EL d fs)) ++ SND (SND (EL d fs))))
Proof
  Induct >- simp [] >> PairCases >> rpt strip_tac >> gvs [plug_def, zeros_def] >> Cases_on `d` >> gvs []
  >- (irule red_plug >> rw [red_def] >> imp_res_tac red_final >> gvs [])
  >> first_x_assum irule >> rw [red_def, zeros_def] >> imp_res_tac red_final >> gvs []
QED

Theorem rnext_break:
  red imports hf c [] es = RBreak d [] /\ d < LENGTH fs /\ zeros fs /\ EL d fs = (n, k, r) ==>
  rnext imports hf (c, plug fs es) (c, plug (DROP (SUC d) fs) (k ++ r))
Proof
  rw [rnext_def] >> drule_all red_plug_break >> simp []
QED

Theorem red_br:
  red imports hf c [] (Br d :: rest) = RBreak d []
Proof
  simp [red_def, step_instr_def]
QED

Theorem rnext_exit:
  rnext imports hf (c, plug ((n, k, r) :: fs) []) (c, plug fs r)
Proof
  rw [rnext_def, plug_def] >> irule red_plug >> simp [red_def]
QED

Theorem rnext_block:
  rnext imports hf (c, plug fs (Block BNone is :: rest)) (c, plug (fr rest :: fs) is)
Proof
  rw [rnext_def, plug_def, fr_def] >> irule red_plug >> simp [red_def, step_instr_def, bt_arity_def]
QED

Theorem rnext_loop:
  rnext imports hf (c, plug fs (Loop BNone is :: rest)) (c, plug ((0, [Loop BNone is], rest) :: fs) is)
Proof
  rw [rnext_def, plug_def] >> irule red_plug >> simp [red_def, step_instr_def]
QED

Theorem rtc_rnext_trans:
  RTC (rnext imports hf) x y /\ RTC (rnext imports hf) y z ==> RTC (rnext imports hf) x z
Proof
  metis_tac [RTC_TRANSITIVE, transitive_def]
QED

Theorem rtc_rnext_step:
  rnext imports hf x y /\ RTC (rnext imports hf) y z ==> RTC (rnext imports hf) x z
Proof
  metis_tac [RTC_RULES]
QED

Theorem rtc_rnext_snoc:
  RTC (rnext imports hf) x y /\ rnext imports hf y z ==> RTC (rnext imports hf) x z
Proof
  metis_tac [RTC_RULES_RIGHT1]
QED

(* The dispatch's nest of blocks: block k's code is the rest of the label of block k. *)
Definition build_def:
  build inner [] = inner /\
  build inner (c :: cs) = build (Block BNone inner :: c) cs
End

Theorem rtc_build:
  !cs inner fs. RTC (rnext imports hf) (c, plug fs (build inner cs)) (c, plug (MAP fr cs ++ fs) inner)
Proof
  Induct >- simp [build_def, RTC_REFL] >> rpt gen_tac >> simp [build_def] >>
  irule rtc_rnext_snoc >> qexists_tac `(c, plug (MAP fr cs ++ fs) (Block BNone inner :: h))` >> simp [rnext_block]
QED

(* ---- Bytes ---- *)

Definition mem_d_def:
  mem_d (m : word8 list) (a : num) = (n2w (le_num (TAKE 8 (DROP a m))) : word64)
End

Definition in_rng_def:
  in_rng (a : num) (n : num) (x : num) <=> a <= x /\ x < a + n
End

Definition apart_def:
  apart (a : num) (n : num) (b : num) (m : num) <=> a + n <= b \/ b + m <= a
End

Theorem hd_lupdate[simp]:
  0 < n ==> HD (LUPDATE x n l) = HD l
Proof
  Cases_on `l` >> Cases_on `n` >> simp [LUPDATE_def]
QED

Theorem take_drop_cong:
  a + n <= LENGTH m /\ a + n <= LENGTH m' /\ (!j. j < n ==> EL (a + j) m' = EL (a + j) m) ==>
  TAKE n (DROP a m') = TAKE n (DROP a m)
Proof
  rw [LIST_EQ_REWRITE, LENGTH_TAKE, LENGTH_DROP, EL_TAKE, EL_DROP] >> metis_tac [ADD_COMM]
QED

Theorem mem_d_cong:
  a + 8 <= LENGTH m /\ LENGTH m' = LENGTH m /\ (!j. j < 8 ==> EL (a + j) m' = EL (a + j) m) ==> mem_d m' a = mem_d m a
Proof
  rewrite_tac [mem_d_def] >> rpt strip_tac >> AP_TERM_TAC >> AP_TERM_TAC >> irule take_drop_cong >> simp []
QED

Theorem write_len:
  a + LENGTH bs <= LENGTH m ==> LENGTH (write_mem a bs m) = LENGTH m
Proof
  rw [write_mem_def]
QED

Theorem el_write:
  a + LENGTH bs <= LENGTH m /\ x < LENGTH m ==>
  EL x (write_mem a bs m) = if a <= x /\ x < a + LENGTH bs then EL (x - a) bs else EL x m
Proof
  rw [write_mem_def] >> gvs [NOT_LESS_EQUAL, NOT_LESS]
  >- simp [EL_APPEND1, EL_APPEND2, EL_TAKE]
  >- simp [EL_APPEND1, EL_APPEND2, EL_TAKE]
  >- simp [EL_APPEND2, EL_DROP]
  >> simp [EL_APPEND1, EL_TAKE]
QED

Theorem le_num_take:
  !n a x f. a + n <= LENGTH m /\ (!j. j < n ==> f (x + j) = EL (a + j) m) ==>
            machine$load_le f x n = n2w (le_num (TAKE n (DROP a m)))
Proof
  Induct >> simp [machineTheory.load_le_def, le_num_def] >> rpt strip_tac >>
  `DROP a m = EL a m :: DROP (a + 1) m` by (irule DROP_EL_CONS >> simp []) >>
  simp [le_num_def] >>
  first_x_assum (qspecl_then [`a + 1`, `x + 1`, `f`] mp_tac) >> impl_tac
  >- (rw [] >> first_x_assum (qspec_then `SUC j` mp_tac) >> simp [ADD1]) >>
  rw [] >> first_x_assum (qspec_then `0` mp_tac) >> simp [] >> rw [] >>
  simp [w2w_def, word_add_n2w, word_mul_n2w]
QED

Theorem le_bytes_len:
  LENGTH (le_bytes k n) = k
Proof
  simp [le_bytes_def]
QED

Theorem el_le_bytes:
  t < k ==> EL t (le_bytes k n) = n2w (n DIV 256 ** t)
Proof
  simp [le_bytes_def, EL_GENLIST]
QED

Theorem mod_split[local]:
  0 < a /\ 0 < b ==> n MOD (a * b) = a * ((n DIV a) MOD b) + n MOD a
Proof
  strip_tac >> `0 < a * b` by simp [] >>
  `n MOD (a * b) = (n MOD (a * b)) DIV a * a + (n MOD (a * b)) MOD a` by metis_tac [DIVISION] >>
  `(n MOD (a * b)) MOD a = n MOD a` by metis_tac [MOD_MULT_MOD] >>
  `(n MOD (a * b)) DIV a = (n DIV a) MOD b` by metis_tac [DIV_MOD_MOD_DIV] >>
  fs []
QED

Theorem le_num_bytes:
  !k n. le_num (le_bytes k n) = n MOD 256 ** k
Proof
  Induct >- simp [le_bytes_def, le_num_def] >> rw [le_bytes_def, GENLIST_CONS, le_num_def] >>
  `GENLIST ((\j. (n2w (n DIV 256 ** j) : word8)) o SUC) k = le_bytes k (n DIV 256)`
    by simp [le_bytes_def, combinTheory.o_DEF, EXP, DIV_DIV_DIV_MULT] >>
  simp [EXP] >> simp [mod_split]
QED

(* The bytes a store writes are the machine's byte_of. *)
Theorem bytes_byte_of:
  t < k /\ k <= 8 ==> EL t (le_bytes k (w2n (v : word64) MOD 2 ** (8 * k))) = machine$byte_of v t
Proof
  rw [el_le_bytes, machineTheory.byte_of_def, w2w_def, w2n_lsr] >> simp [n2w_11, dimword_def] >>
  `(256:num) ** t = 2 ** (8 * t)` by simp [EXP_EXP_MULT] >> pop_assum SUBST1_TAC >>
  qabbrev_tac `x = w2n v` >> `8 * k = 8 * t + 8 * (k - t)` by decide_tac >> pop_assum SUBST1_TAC >>
  rewrite_tac [EXP_ADD] >>
  `0 < 2 ** (8 * t) /\ 0 < 2 ** (8 * (k - t))` by simp [] >>
  `x MOD (2 ** (8 * t) * 2 ** (8 * (k - t))) DIV 2 ** (8 * t) = (x DIV 2 ** (8 * t)) MOD 2 ** (8 * (k - t))`
    by (ONCE_REWRITE_TAC [EQ_SYM_EQ] >> irule DIV_MOD_MOD_DIV >> simp []) >> pop_assum SUBST1_TAC >>
  `8 * (k - t) = 8 + 8 * (k - t - 1)` by decide_tac >> pop_assum SUBST1_TAC >> rewrite_tac [EXP_ADD] >>
  `0 < 2 ** (8 * (k - t - 1))` by simp [] >> `(2:num) ** 8 = 256` by simp [] >> pop_assum SUBST1_TAC >>
  irule MOD_MULT_MOD >> simp []
QED

Theorem mem_d_write:
  a + 8 <= LENGTH m ==> mem_d (write_mem a (le_bytes 8 n) m) a = n2w n
Proof
  rw [mem_d_def] >>
  `TAKE 8 (DROP a (write_mem a (le_bytes 8 n) m)) = le_bytes 8 n` by simp [write_mem_def, le_bytes_len, TAKE_APPEND, DROP_APPEND,
                                                                           LENGTH_TAKE, DROP_LENGTH_TOO_LONG, TAKE_LENGTH_TOO_LONG] >>
  simp [le_num_bytes] >> ONCE_REWRITE_TAC [GSYM n2w_mod] >> simp [dimword_def]
QED
