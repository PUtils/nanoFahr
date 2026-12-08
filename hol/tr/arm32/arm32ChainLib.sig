signature arm32ChainLib =
sig
  include Abbrev
  val link_tac : thm -> tactic
  val chain_tac : thm -> thm list -> tactic
  val inst_mp : thm -> (term HOLPP.quotation, term HOLPP.quotation) Lib.subst -> tactic
  val ex_tac : thm -> term HOLPP.quotation list -> tactic
end
