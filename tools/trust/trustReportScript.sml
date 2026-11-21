(* What TRUST.md cites, read from the built theories: for each theorem it names, whether it is there and what it rests on, and its
   statement; for each theory it names, how many theorems it has; and, over every theory of this repository that is loaded, how many
   theorems there are and how many rest on an oracle or an axiom. tools/trust.py writes the list of what is cited to
   ../../build/trust/cited.txt, runs this, and writes TRUST.md from what it writes to ../../docs/trust/theorems.txt. *)
Theory trustReport
Ancestors
  theorems isolation encoding floatSpec endToEnd vmStepAll vmSys nfrunMain nfrunSafe nfrunCompiled

val _ = set_trace "Unicode" 0;

fun read_lines path =
  let val is = TextIO.openIn path
      fun go acc = case TextIO.inputLine is of
                     NONE => (TextIO.closeIn is; rev acc)
                   | SOME l => go (String.substring (l, 0, size l - (if String.isSuffix "\n" l then 1 else 0)) :: acc)
  in go [] end;

(* DISK_THM only marks a theorem read back from a stored theory. *)
fun rests_on th =
  let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
  in List.filter (fn t => t <> "DISK_THM") oracles @ axioms end;

val loaded = ancestry "-";
fun words l = String.tokens Char.isSpace l;
val cited = map words (read_lines "../../build/trust/cited.txt");
val ours = List.filter (fn t => mem t loaded) (List.concat (List.mapPartial (fn ("ours" :: ts) => SOME ts | _ => NONE) cited));

val out = TextIO.openOut "../../docs/trust/theorems.txt";
fun put s = TextIO.output (out, s ^ "\n");
val _ = put "# Written by tools/trust/trustReportScript.sml from the built theories, for tools/trust.py. Do not edit.";
val nthms = List.foldl (fn (t, a) => a + length (DB.thms t)) 0 ours;
val bad = List.concat (map (fn t => List.mapPartial (fn (n, th) => if null (rests_on th) then NONE else SOME (t ^ "." ^ n))
                                                    (DB.thms t)) ours);
val _ = put ("checked " ^ Int.toString nthms ^ " " ^ Int.toString (length ours) ^ " " ^ Int.toString (length bad) ^
             String.concat (map (fn b => " " ^ b) bad));
val _ = List.app (fn ["theory", t] =>
                       if mem t loaded then put ("theory " ^ t ^ " " ^ Int.toString (length (DB.thms t)) ^ " " ^
                                                 Int.toString (length (List.filter (fn (_, th) => not (null (rests_on th))) (DB.thms t))))
                       else put ("missing theory " ^ t)
                   | ["thm", t, n] =>
                       (case total (DB.fetch t) n of
                          NONE => put ("missing thm " ^ t ^ "." ^ n)
                        | SOME th =>
                            (put ("thm " ^ t ^ "." ^ n ^ " " ^ (case rests_on th of [] => "ok" | r => "rests-on " ^ String.concatWith "," r));
                             List.app (fn l => put ("  " ^ l))
                                      (String.fields (fn c => c = #"\n") (term_to_string (list_mk_imp (hyp th, concl th))));
                             put "end"))
                   | _ => ()) cited;
val _ = TextIO.closeOut out;
