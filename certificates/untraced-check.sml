(* Run by articles.sh under the logging kernel before any article is written. A theorem made under TraceMode.NoTrace keeps no
   proof, so an article that used it would name it as an assumption. This checks that such a theorem holds none, that neither
   tracing again nor deleting or exporting another theorem's proof gives it one, and that a traced theorem keeps its own. *)
fun deleted th = case Thm.proof th of Thm.deleted_prf => true | _ => false;
val saved = !TraceMode.mode;
val _ = TraceMode.mode := TraceMode.NoTrace;
val a = REFL “x:bool”;
val b = ASSUME “p:bool”;
val _ = TraceMode.mode := TraceMode.TraceOnly;
val c = REFL “y:bool”;
val d = TRANS a a;
val traced = case (Thm.proof c, Thm.proof d) of (Thm.REFL_prf _, Thm.TRANS_prf (a1, a2)) => deleted a1 andalso deleted a2 | _ => false;
val _ = Thm.set_exported c ("untraced-check", Thm.SavedName "c");
val _ = Thm.delete_proof b;
val _ = TraceMode.mode := saved;
val _ =
  if deleted a andalso deleted b andalso traced then
    print "untraced-check: untraced theorems claim no proof\n"
  else (print "untraced-check: FAILED, an untraced theorem claims a proof, or a traced one lost its own\n";
        OS.Process.exit OS.Process.failure);
val _ = OS.Process.exit OS.Process.success;
