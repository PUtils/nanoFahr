signature nftraLib =
sig
  val check : string list -> unit
  val prove : {target : string, name : string, block : int} -> Thm.thm
end
