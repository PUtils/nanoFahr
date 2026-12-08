(* For emit.sh: wasm_module for each .nfb file in @OUT@, with every block 32 instructions long at most, written to NAME.wasm. *)
val _ = loadPath := "@W@" :: "@W@/.hol/objs" :: "@W@/../.." :: "@W@/../../.hol/objs" :: !loadPath;
load "wasmEmitTheory"; load "fileTheory"; load "wordsSyntax"; load "listSyntax"; load "numSyntax"; load "wordsLib"; load "intLib";
open wasmEmitTheory fileTheory;

fun read_bytes path = let val s = BinIO.openIn path; val v = BinIO.inputAll s in BinIO.closeIn s; v end;

fun file_term path =
  let val v = read_bytes path
  in listSyntax.mk_list (Word8Vector.foldr (fn (b, l) => wordsSyntax.mk_wordii (Word8.toInt b, 8) :: l) [] v, ``:word8``) end;

val lim = ``<| max_code := 2 ** 64 ; max_mem := 2 ** 64 ; max_io := 2 ** 64 ; max_caps := 2 ** 64 ; allow_modules := 1w |>``;

fun emit name =
  let val f = file_term ("@OUT@/" ^ name ^ ".nfb")
      val i = rand (rhs (concl (EVAL (list_mk_comb (``file$parse``, [lim, f])))))
      val t0 = Time.now ()
      val th = EVAL (list_mk_comb (``wasmEmit$wasm_module``, [``\i:num. 32n``, list_mk_comb (``file$loaded_prog``, [f, i])]))
      val bs = map numSyntax.int_of_term (fst (listSyntax.dest_list (rhs (concl th))))
      val out = BinIO.openOut ("@OUT@/" ^ name ^ ".wasm")
  in BinIO.output (out, Word8Vector.fromList (map Word8.fromInt bs)); BinIO.closeOut out;
     print (name ^ ": " ^ Int.toString (length bs) ^ " bytes in " ^ Time.toString (Time.- (Time.now (), t0)) ^ " s\n")
  end;

val _ = List.app emit (String.tokens Char.isSpace "@PROGS@");
