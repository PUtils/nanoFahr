signature trTargetFileLib =
sig
  val compile : {target : string, name : string, block : int, bytes : string list} -> unit
end
