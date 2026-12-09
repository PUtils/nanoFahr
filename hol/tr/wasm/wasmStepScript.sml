(* Backend W, NTL to WebAssembly (docs/design/translator-wasm.md): reduction under contexts, and counted runs.

   Nothing here is trusted: it is proved from wasmCore. rnext is one step of red with no values to the left, the steps backend W's
   code takes, none of which is a trap; it implies wnext. Its steps carry over to the same sequence with instructions after it
   (red_app) and inside a label (red_label), the two kinds of context the code puts them in. rrun counts steps, so that a run of
   straight-line code can be computed by rewriting. *)
Theory wasmStep
Ancestors
  wasmCore relation
Libs
  wordsLib

Definition rnext_def:
  rnext imports hf (x : 'h cfg # instr list) y <=> red imports hf (FST x) [] (SND x) = RStep (FST y) (SND y)
End

Theorem rnext_wnext:
  rnext imports hf x y ==> wnext imports hf x y
Proof
  PairCases_on `x` >> PairCases_on `y` >> rw [rnext_def, wnext_def, wstep_def]
QED

Theorem rtc_rnext_wnext:
  RTC (rnext imports hf) x y ==> RTC (wnext imports hf) x y
Proof
  metis_tac [RTC_MONOTONE, rnext_wnext]
QED

Theorem red_vals:
  !xs vs es. red imports hf c vs (MAP Const xs ++ es) = red imports hf c (REVERSE xs ++ vs) es
Proof
  Induct >> simp [red_def] >> rewrite_tac [GSYM listTheory.APPEND_ASSOC, listTheory.APPEND]
QED

Theorem red_final:
  !es vs. EVERY is_val es ==> red imports hf c vs es = RFinal
Proof
  Induct >> simp [red_def] >> Cases >> simp [is_val_def, red_def]
QED

Theorem red_app:
  !imports hf c vs es c' es' rest.
    red imports hf c vs es = RStep c' es' ==> red imports hf c vs (es ++ rest) = RStep c' (es' ++ rest)
Proof
  ho_match_mp_tac red_ind >> rpt strip_tac >> gvs [red_def, AllCaseEqs ()]
QED

Theorem red_label:
  red imports hf c [] body = RStep c' body' ==>
  red imports hf c vs (Label n k body :: es) = RStep c' (MAP Const (REVERSE vs) ++ Label n k body' :: es)
Proof
  strip_tac >> `~EVERY is_val body` by (strip_tac >> imp_res_tac red_final >> gvs []) >> simp [red_def]
QED

Theorem rnext_app:
  rnext imports hf (c, es) (c', es') ==> rnext imports hf (c, es ++ rest) (c', es' ++ rest)
Proof
  rw [rnext_def, red_app]
QED

Theorem rtc_app:
  !x y. RTC (rnext imports hf) x y ==> RTC (rnext imports hf) (FST x, SND x ++ rest) (FST y, SND y ++ rest)
Proof
  ho_match_mp_tac RTC_lifts_monotonicities >> Cases >> Cases >> simp [rnext_app]
QED

Theorem rtc_label:
  !x y. RTC (rnext imports hf) x y ==>
        RTC (rnext imports hf) (FST x, Label n k (SND x) :: es) (FST y, Label n k (SND y) :: es)
Proof
  ho_match_mp_tac RTC_lifts_monotonicities >> Cases >> Cases >> rw [rnext_def] >> drule red_label >> simp []
QED

(* ---- Counted runs ---- *)

Definition rrun_def:
  rrun imports hf 0 (x : 'h cfg # instr list) = SOME x /\
  rrun imports hf (SUC n) x =
    case red imports hf (FST x) [] (SND x) of
    | RStep c' es' => rrun imports hf n (c', es')
    | _ => NONE
End

Theorem rrun_num:
  rrun imports hf n x =
    if n = 0 then SOME x
    else case red imports hf (FST x) [] (SND x) of
         | RStep c' es' => rrun imports hf (n - 1) (c', es')
         | _ => NONE
Proof
  Cases_on `n` >> simp [rrun_def]
QED

Definition rstep_def:
  rstep imports hf (x : 'h cfg # instr list) =
    case red imports hf (FST x) [] (SND x) of RStep c' es' => SOME (c', es') | _ => NONE
End

(* rrun_num's form for rewriting: rrun imports hf (n - 1) is left unapplied until the step before it has a result, so that the
   simplifier does not unfold it inside a case of red not yet decided. *)
Theorem rrun_bind:
  rrun imports hf n x = if n = 0 then SOME x else OPTION_BIND (rstep imports hf x) (rrun imports hf (n - 1))
Proof
  Cases_on `n` >> simp [rrun_def, rstep_def] >> Cases_on `red imports hf (FST x) [] (SND x)` >> simp []
QED

Theorem rrun_rtc:
  !n x y. rrun imports hf n x = SOME y ==> RTC (rnext imports hf) x y
Proof
  Induct >> simp [rrun_def, RTC_REFL] >> rpt gen_tac >>
  Cases_on `red imports hf (FST x) [] (SND x)` >> simp [] >> rename1 `RStep c1 es1` >> strip_tac >>
  irule (cj 2 (SPEC_ALL RTC_RULES)) >> qexists_tac `(c1, es1)` >> simp [rnext_def]
QED

Theorem rrun_add:
  !m n x y. rrun imports hf m x = SOME y ==> rrun imports hf (m + n) x = rrun imports hf n y
Proof
  Induct >> simp [rrun_def, arithmeticTheory.ADD_CLAUSES] >> rpt gen_tac >>
  Cases_on `red imports hf (FST x) [] (SND x)` >> simp []
QED

Theorem rrun_app:
  !n c es c' es'.
    rrun imports hf n (c, es) = SOME (c', es') ==> rrun imports hf n (c, es ++ rest) = SOME (c', es' ++ rest)
Proof
  Induct >> simp [rrun_def] >> rpt gen_tac >>
  Cases_on `red imports hf c [] es` >> simp [] >> strip_tac >> drule red_app >> simp []
QED
