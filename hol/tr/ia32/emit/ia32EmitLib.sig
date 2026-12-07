signature ia32EmitLib =
sig
  include Abbrev
  (* parse's theorem for the file, and ia32_image (loaded_prog f im) = [bytes], both by evaluation in the logic *)
  val image_thm : int list -> thm * thm
  (* emit (nfb, out): reads the .nfb file and writes the image's bytes to out *)
  val emit : string * string -> unit
end
