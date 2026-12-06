signature targetBackendLib =
sig
  include Abbrev
  val prove_eqs : {target : string, conf : term, conf_def : thm} -> thm list
end
