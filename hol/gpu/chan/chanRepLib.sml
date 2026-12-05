(* Tactics on the GPU block's regions: clash_tac refutes an assumption ix A i = ix B j between two cells of the regions, by the
   regions being apart or, in one region, by the cells' indices; the bounds come from the assumptions. *)
structure chanRepLib =
struct
open HolKernel Parse boolLib bossLib chanRepTheory gpuLoadTheory;

val regl = map pairSyntax.dest_pair (fst (listSyntax.dest_list (rhs (concl (SPEC_ALL regions_def)))));
val pairs = List.concat (List.tabulate (11, fn p => List.mapPartial (fn q => if p = q then NONE else SOME (p, q)) (List.tabulate (11, fn q => q))));
val apart_tab = ListPair.zip (pairs, CONJUNCTS geom_apart);
val reg_tab = CONJUNCTS geom_regs;

fun dest_ix t = let val (f, args) = strip_comb t in if is_const f andalso fst (dest_const f) = "ix" andalso length args = 2
                  then (hd args, hd (tl args)) else raise Fail "ix" end;
fun reg_index b = let fun go _ [] = NONE | go k ((b', _) :: r) = if aconv b b' then SOME k else go (k + 1) r in go 0 regl end;

fun clash_tac (g as (asl, w)) =
  let val geom = valOf (List.find (fn t => (fst (dest_const (fst (strip_comb t))) = "gpu_geom") handle _ => false) asl)
      fun eq_parts t = let val (l, r) = dest_eq t val (a, i) = dest_ix l val (b, j) = dest_ix r
                       in SOME (valOf (reg_index a), i, valOf (reg_index b), j) end handle _ => NONE
      val eqs = List.mapPartial eq_parts asl
      fun try_eq (p, i, q, j) =
        if p <> q then
          let val th = SPECL [i, j] (MATCH_MP (snd (valOf (List.find (fn (k, _) => k = (p, q)) apart_tab))) (ASSUME geom))
          in mp_tac th >> impl_tac >- (fs[] >> NO_TAC) >> disch_then (fn th => metis_tac[th]) end
        else
          let val th = CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (MATCH_MP (List.nth (reg_tab, p)) (ASSUME geom))))
          in mp_tac (SPECL [i, j] th) >> impl_tac >- (fs[] >> NO_TAC) >> strip_tac >> fs[] >> NO_TAC end
  in FIRST (map try_eq eqs) g end;

end
