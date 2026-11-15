(* What looking a function up gives, in a code table known only to hold a list of entries: for vm.pnk's functions from core_in, for
   float.pnk's from float_in. lookup_from in_def code_def name: !c. IN c ==> !a0 .. an. lookup_code c name [ValWord a0; ..] = .., the
   body run with its parameters bound. *)
structure vmLookupLib =
struct
open HolKernel Parse boolLib bossLib panSemTheory finite_mapTheory;

fun mk_mlstring s = ``strlit ^(stringSyntax.fromMLstring s)``;

fun lookup_from in_def code_def name =
  let
    val code = in_def |> SPEC_ALL |> concl |> rhs |> strip_forall |> snd |> dest_imp |> fst |> lhs |> rator |> rand
    val c = in_def |> SPEC_ALL |> concl |> lhs |> rand
    val in_c = in_def |> SPEC_ALL |> concl |> lhs
    val al = SIMP_CONV (srw_ss()) [code_def, alistTheory.ALOOKUP_def] ``ALOOKUP ^code ^(mk_mlstring name)``
    val e = optionSyntax.dest_some (rhs (concl al))
    val fl = prove (``^in_c ==> FLOOKUP ^c ^(mk_mlstring name) = SOME ^e``,
                    rw[in_def] >> first_x_assum irule >> ACCEPT_TAC al)
    val n = e |> pairSyntax.dest_pair |> fst |> listSyntax.dest_list |> fst |> length
    val vs = List.tabulate (n, fn i => mk_var ("a" ^ Int.toString i, ``:word64``))
    val args = listSyntax.mk_list (map (fn v => ``ValWord ^v``) vs, ``:64 v``)
    val th = SIMP_CONV (srw_ss()) [lookup_code_def, UNDISCH fl, shape_of_def] ``lookup_code ^c ^(mk_mlstring name) ^args``
             |> SIMP_RULE (srw_ss()) [FUPDATE_LIST_THM]
  in GEN c (DISCH in_c (GENL vs th)) end
  handle e => (print ("lookup_from " ^ name ^ "\n"); raise e);
end
