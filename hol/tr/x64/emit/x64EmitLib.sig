signature x64EmitLib =
sig
  include Abbrev
  (* parse's theorem for the file, and x64_bytes x64_vloc (K cov) (loaded_prog f im) = [bytes], both by evaluation in the logic *)
  val bytes_thm : int -> int list -> thm * thm
  (* emit cov (nfb, out): reads the .nfb file and writes the function's bytes to out *)
  val emit : int -> string * string -> unit
  (* the same for other places of the VM's registers, a term vloc with vloc_ok vloc proved *)
  val bytes_thm_with : term -> int -> int list -> thm * thm
  val emit_with : term -> int -> string * string -> unit
end
