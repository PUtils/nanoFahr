signature panTargetLib =
sig
  include Abbrev
  val add_bodies : string list -> unit
  val compile : {target : string, name : string, decls : term, file : string} -> unit
end
