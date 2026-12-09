signature trFileLib =
sig
  val compile : {name : string, block : int, bytes : string list} -> unit
end
