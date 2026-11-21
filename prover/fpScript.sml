(* A HOL4 script as a page to read, goal by goal: the design's "any proof, scripted or not, can be rendered as its sequence of
   goals". Each Theorem's proof is split into its steps by HOL4's own TacticParse, as its IDE does, and replayed with goalFrag from the
   theorem's statement, in a context where the built theory and its ancestors are loaded. The goal before each step is recorded at
   the step's line, and shown there on the page in the surface syntax, so a script reads like a proof in the new language: the goal,
   then what each step does to it. A step that cannot be replayed here (it names a value local to the script, say) ends that
   proof's goals, and the page says so.

   fpScript.write "../hol/isolationScript.sml" "isolation" "../build/prover/isolationScript.html" *)
structure fpScript =
struct

open HolKernel boolLib
(* Named in full once, so that Holmake sees what this needs: it does not follow the abbreviations below. *)
val _ = (TacticParse.isTac, fpElab.show_term, fpRender.esc, HOLSourceParser.initialScope, HOLSource.fromString,
         HOLSourceAST.HOLTheoremDecl)
structure T = TacticParse
structure E = fpElab
structure R = fpRender

(* ---- What the replay records, for the page ---- *)

val steps : (int * string * goal list) list ref = ref []    (* each step: its line, its text, and the goals it was given *)
val stopped : (string * int * string) list ref = ref []                  (* theorem, line, why its replay stopped *)
val offset_line : (int -> int) ref = ref (fn _ => 1)

fun record pos text gs = steps := (!offset_line pos, text, gs) :: !steps

(* SML text compiled and run here, quotations and all, as smlExecute does; an error is raised. *)
val this_theory = ref "-"

fun use_string text =
  let
    (* "-" names the theory being built: in the replay that is the script's theory, which is loaded, not the page's. *)
    val text = let val parts = Substring.full text
                   fun go acc s = let val (a, b) = Substring.position "DB.fetch \"-\"" s
                                  in if Substring.isEmpty b then rev (a :: acc)
                                     else go (Substring.full ("DB.fetch \"" ^ !this_theory ^ "\"") :: a :: acc)
                                             (Substring.triml (size "DB.fetch \"-\"") b) end
               in Substring.concat (go [] parts) end
    val stream = TextIO.openString (HOLSource.fromString {quietOpen = false, print = K ()} text)
    fun infn () = TextIO.input1 stream
  in
    (while not (TextIO.endOfStream stream) do PolyML.compiler (infn, []) (); TextIO.closeIn stream)
    handle e => (TextIO.closeIn stream; raise e)
  end

(* ---- Reading the script ---- *)

fun line_of src =
  let val v = Vector.fromList (String.explode src)
      val starts = ref [0]
      val _ = Vector.appi (fn (i, c) => if c = #"\n" then starts := (i + 1) :: !starts else ()) v
      val sv = Vector.fromList (rev (!starts))
      fun find pos = let fun go i = if i + 1 < Vector.length sv andalso Vector.sub (sv, i + 1) <= pos then go (i + 1) else i
                     in go 0 + 1 end
  in find end

fun decs src =
  let
    val fed = ref false
    val res = HOLSourceParser.parseSML "script" (fn _ => if !fed then "" else (fed := true; src))
                (HOLSourceParser.filelineParseError (fn _ => ())) HOLSourceParser.initialScope
    fun go acc = case #parseDec res () of NONE => rev acc | SOME d => go (d :: acc)
  in go [] end

(* The names after a header word, such as Ancestors or Libs, up to the next blank line or header. *)
fun header_names word src =
  let
    val ls = String.fields (fn c => c = #"\n") src
    fun after [] = []
      | after (l :: rest) = if String.isPrefix word l then take rest else after rest
    and take [] = []
      | take (l :: rest) = if l = "" orelse not (Char.isSpace (String.sub (l, 0))) then []
                           else String.tokens Char.isSpace l @ take rest
  in after ls end

(* ---- The replay, as SML ---- *)

(* The text of a tactic expression, as TacticParse prints it for e(...). *)
fun tac_text src a =
  let val s = T.printTacsAsE src [a]
      val s = if String.isPrefix "e(" s then String.extract (s, 2, NONE) else s
      val s = Substring.string (Substring.dropr (fn c => Char.isSpace c orelse c = #";") (Substring.full s))
  in if String.isSuffix ")" s then String.substring (s, 0, size s - 1) else s end

fun open_code (T.FOpen) = "goalFrag.open_paren"
  | open_code T.FOpenThen1 = "goalFrag.open_then1"
  | open_code T.FOpenFirst = "goalFrag.open_first"
  | open_code T.FOpenRepeat = "goalFrag.open_repeat"
  | open_code T.FOpenTacsToLT = "goalFrag.open_tacs_to_lt"
  | open_code T.FOpenNullOk = "goalFrag.open_null_ok"
  | open_code (T.FOpenNthGoal (i, _)) = "(goalFrag.open_nth_goal " ^ Int.toString i ^ ")"
  | open_code T.FOpenLastGoal = "goalFrag.open_last_goal"
  | open_code T.FOpenHeadGoal = "goalFrag.open_head_goal"
  | open_code (T.FOpenSplit (i, _)) = "(goalFrag.open_split_lt " ^ Int.toString i ^ ")"
  | open_code T.FOpenSelect = "goalFrag.open_select_lt"
  | open_code T.FOpenFirstLT = "goalFrag.open_first_lt"
fun mid_code T.FNextFirst = "goalFrag.next_first"
  | mid_code T.FNextTacsToLT = "goalFrag.next_tacs_to_lt"
  | mid_code T.FNextSplit = "goalFrag.next_split_lt"
  | mid_code T.FNextSelect = "goalFrag.next_select_lt"
fun close_code T.FClose = "goalFrag.close_paren"
  | close_code T.FCloseFirst = "goalFrag.close_first"
  | close_code T.FCloseRepeat = "goalFrag.close_repeat"
  | close_code T.FCloseFirstLT = "goalFrag.close_first_lt"

(* Each fragment as one line of SML: an atom records the goals at its position, then expands. *)
fun frag_code src f : string list =
  case f of
    T.FAtom a =>
      let val pos = case T.topSpan a of SOME (l, _) => l | NONE => 0
          val ex = if T.isTac a then "goalFrag.expand" else "goalFrag.expand_list"
      in ["val _ = fpScript.at " ^ Int.toString pos ^ " " ^ Lib.mlquote (tac_text src a) ^ " gs;",
          "val _ = gs := " ^ ex ^ " (" ^ tac_text src a ^ ") (!gs);"] end
  | T.FFOpen o' => ["val _ = gs := " ^ open_code o' ^ " (!gs);"]
  | T.FFMid m => ["val _ = gs := " ^ mid_code m ^ " (!gs);"]
  | T.FFClose c => ["val _ = gs := " ^ close_code c ^ " (!gs);"]
  | T.FGroup (_, ls) => List.concat (map (frag_code src) ls)    (* a span only, as TacticParse's own slicer reads it *)
  | T.FBracket (o', ls, c, _) =>
      ["val _ = gs := " ^ open_code o' ^ " (!gs);"] @ List.concat (map (frag_code src) ls) @ ["val _ = gs := " ^ close_code c ^ " (!gs);"]
  | T.FMBracket (o', m, c, lss, _) =>
      ["val _ = gs := " ^ open_code o' ^ " (!gs);"] @
      List.concat (ListPair.map (fn (i, ls) => (if i > 0 then ["val _ = gs := " ^ mid_code m ^ " (!gs);"] else []) @
                                               List.concat (map (frag_code src) ls))
                                (List.tabulate (length lss, fn i => i), lss)) @
      ["val _ = gs := " ^ close_code c ^ " (!gs);"]

(* At the end of a replay no goal should be left: the replay then did what the script did. *)
fun finished name gs =
  case (goalFrag.top_goals (!gs) handle _ => []) of
    [] => ()
  | left => stopped := (name, (case !steps of (l, _, _) :: _ => l | [] => 0),
                        Int.toString (length left) ^ " goals were left at the end of the replay") :: !stopped

fun at pos text gs = record pos text (goalFrag.top_goals (!gs)) handle _ => ()

(* A TRY, an ORELSE or FIRST, or a repeat is replayed as one step: taken apart, a failure inside it would not be caught as it is when
   the whole runs, since goalFrag leaves the choice of alternative to whoever steps through. *)
fun whole e = case e of T.Try _ => true | T.First _ => true | T.Repeat _ => true
                      | T.LTry _ => true | T.LFirst _ => true | T.LRepeat _ => true | T.LFirstLT _ => true
                      | T.LTacsToLT _ => true    (* >| [...]: one tactic for each goal, given together *)
                      | _ => false

(* Each theorem's replay is one SML file of its own, so that a step that does not compile or fails stops that theorem only. *)
fun replay thy src (name, statement, tac) =
  let
    val frags = T.linearize whole (T.parseTacticBlock tac)
    (* The goal: the stored theorem's statement, or, for one the theory does not keep (a [local] one), its statement parsed. *)
    val goal =
      case total (DB.fetch thy) name of
        SOME _ => "concl (DB.fetch " ^ Lib.mlquote thy ^ " " ^ Lib.mlquote name ^ ")"
      | NONE => "Parse.Term [QUOTE " ^ Lib.mlquote statement ^ "]"
    val code = ["val gs = ref (goalFrag.new_goal ([], " ^ goal ^ "));"] @
               List.concat (map (frag_code src) frags) @
               ["val _ = fpScript.finished " ^ Lib.mlquote name ^ " gs;",
                (* The theorem, under its name, for the proofs after it, as in the script. *)
                "val " ^ name ^ " = goalFrag.finish (!gs);"]
    val text = String.concatWith "\n" code ^ "\n"
  in
    use_string text
    handle e => ((if List.exists (fn (n, _, _) => n = name) (!stopped) then ()
                  else stopped := (name, (case !steps of (l, _, _) :: _ => l | [] => 0),
                                   "the replay could not go on here (" ^ General.exnMessage e ^ ")") :: !stopped);
                 (* Later proofs may still use it: bind the stored theorem, when the theory keeps one. *)
                 (use_string ("val " ^ name ^ " = DB.fetch " ^ Lib.mlquote thy ^ " " ^ Lib.mlquote name ^ ";\n")
                  handle _ => ()))
  end

(* ---- The page ---- *)

fun theorems src =
  List.mapPartial (fn HOLSourceAST.HOLTheoremDecl r =>
                        (case #proof_ r of
                           SOME {proof_, ...} => SOME (#2 (#id r), #theorem_ r, #stop r, #tac r,
                                                       String.substring (src, #colon r + 1, proof_ - #colon r - 1))
                         | NONE => NONE)
                    | _ => NONE) (decs src)

fun write path thy out =
  let
    val src = TextIO.inputAll (TextIO.openIn path)
    val lineof = line_of src
    val _ = offset_line := lineof
    val _ = steps := []
    val _ = stopped := []
    val _ = this_theory := thy
    val ths = theorems src
    (* The script's context: its ancestors' theories and its own, opened, and its libraries loaded. *)
    val opens = map (fn t => t ^ "Theory") (header_names "Ancestors" src @ [thy])
    val libs = header_names "Libs" src
    val _ = use_string ("open HolKernel Parse boolLib bossLib " ^ String.concatWith " " (libs @ opens) ^ ";\n")
    (* The script in order: its own SML declarations run as they did, so its helpers are there, and each theorem replayed where
       it stands. HOL declarations (definitions, datatypes, overloads) are already in the loaded theory. *)
    fun sml_dec d = case d of
                      HOLSourceAST.DecVal _ => true | HOLSourceAST.DecFun _ => true | HOLSourceAST.DecLocal _ => true
                    | HOLSourceAST.DecOpen _ => true | HOLSourceAST.DecInfix _ => true | HOLSourceAST.DecInfixr _ => true
                    | HOLSourceAST.DecStructure _ => true | _ => false
    val _ = List.app (fn d =>
                        case d of
                          HOLSourceAST.HOLTheoremDecl r =>
                            (case List.find (fn (n, _, _, _, _) => n = #2 (#id r)) ths of
                               SOME (n, _, _, tac, st) => replay thy src (n, st, tac)
                             | NONE => (use_string ("val " ^ #2 (#id r) ^ " = DB.fetch " ^ Lib.mlquote thy ^ " " ^
                                                    Lib.mlquote (#2 (#id r)) ^ ";\n") handle _ => ()))
                        | _ => if sml_dec d then
                                 let val (a, b) = HOLSourceAST.decSpan d
                                 in use_string (String.substring (src, a, b - a) ^ ";\n") handle _ => () end
                               else ())
                     (decs src)
    val trace = !steps
    val page = R.script_page {path = path, src = src, theorems = map (fn (n, a, b, _, _) => (n, lineof a, lineof b)) ths,
                              trace = trace, stopped = map (fn (n, l, why) => (n, l, why)) (!stopped), thy = thy}
    fun mkdirs d = if d = "" orelse OS.FileSys.access (d, []) then () else (mkdirs (OS.Path.dir d); OS.FileSys.mkDir d)
    val _ = mkdirs (OS.Path.dir out)
    val o' = TextIO.openOut out
    val _ = (TextIO.output (o', page); TextIO.closeOut o')
    (* What the page shows, for an index: the proofs, how many replayed to the end, and how many goals were recorded; also
       written beside the page, out.summary, for an index built in another process. *)
    val r = {proofs = length ths, replayed = length ths - length (!stopped),
             goals = List.foldl (fn ((_, _, gs), a) => a + length gs) 0 trace}
    val so = TextIO.openOut (out ^ ".summary")
    val _ = TextIO.output (so, String.concatWith " " (map Int.toString [#proofs r, #replayed r, #goals r]) ^ "\n")
    val _ = TextIO.closeOut so
  in r end

end
