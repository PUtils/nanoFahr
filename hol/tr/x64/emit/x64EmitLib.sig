signature x64EmitLib =
sig
  include Abbrev
  (* parse's theorem for the file, and x64_bytes x64_vloc (K cov) (loaded_prog f im) = [bytes], both by evaluation in the logic *)
  val bytes_thm : int -> int list -> thm * thm
  (* emit cov (nfb, out): reads the .nfb file and writes the function's bytes to out *)
  val emit : int -> string * string -> unit
end
