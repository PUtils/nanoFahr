signature panCompileLib =
sig
  include Abbrev
  val add_bodies : string list -> unit
  val compile : {name : string, decls : term, file : string, exports : term option,
                 faithful : bool} -> unit
end
