(* A proof file as a page to read: one HTML file with no scripts. It opens on what is claimed: the definitions and the theorems, with
   what each theorem rests on, which is the trust report. The proofs are folded under their theorems. Opened, each step of a proof
   shows the goal it was given, as the proof ran in HOL4, in the source syntax, so a reader can step through a proof without
   installing anything.

   fpRender.write "isolation.fp" results "isolation.html", after fpElab.load_file "isolation.fp" has given the results. *)
structure fpRender =
struct

open HolKernel boolLib
(* Named in full once, so that Holmake sees what this needs: it does not follow the abbreviations below. *)
val _ = (fpSyntax.parse, fpElab.show_term)
structure S = fpSyntax
structure E = fpElab

fun esc s = String.translate (fn #"<" => "&lt;" | #">" => "&gt;" | #"&" => "&amp;" | #"\"" => "&quot;" | c => str c) s

fun trim s = Substring.string (Substring.dropr Char.isSpace (Substring.dropl Char.isSpace (Substring.full s)))
fun is_comment l = String.isPrefix "//" (trim l)
fun is_blank l = trim l = ""

(* The source's lines, numbered from 1. *)
fun lines_of src = Vector.fromList (String.fields (fn c => c = #"\n") src)
fun line_at v n = if n >= 1 andalso n <= Vector.length v then Vector.sub (v, n - 1) else ""

(* What a theorem rests on: the oracles and axioms in its tag. DISK_THM only marks a theorem read back from a stored theory. *)
fun rests_on th =
  let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
  in List.filter (fn t => t <> "DISK_THM") oracles @ axioms end

(* The definitions a statement uses that a reader must know: the constants from this file and its imports, in order of first use. *)
fun definitions_in imports tm =
  let
    val cs = find_terms is_const tm
    (* A constructor, or a record's field or its update, is read as syntax, not as a definition. *)
    fun is_syntax c =
      let val {Name, ...} = dest_thy_const c
          val field = case total dom_rng (type_of c) of
                        SOME (d, _) => (TypeBase.is_record_type d handle HOL_ERR _ => false) andalso
                                       String.isPrefix (fst (dest_type d) ^ "_") Name
                      | NONE => false
      in (TypeBase.is_constructor c handle HOL_ERR _ => false) orelse field orelse String.isSuffix "_fupd" Name
         orelse String.isPrefix "recordtype." Name end
    fun keep c = let val {Thy, ...} = dest_thy_const c
                 in (Thy = current_theory () orelse mem Thy imports) andalso not (is_syntax c) end
    fun name c = let val {Name, Thy, ...} = dest_thy_const c in (Name, Thy) end
    fun add (c, acc) = if keep c andalso not (mem (name c) acc) then acc @ [name c] else acc
  in List.foldl add [] cs end

fun goal_html ((asl, w), ih) =
  "<div class=\"goal\">" ^
  (case ih of
     NONE => ""
   | SOME (k, c) => "<div class=\"have\"><span class=\"k\">have, for " ^ esc k ^ " (by induction)</span> " ^
                    esc (E.show_term c) ^ "</div>") ^
  String.concat (map (fn a => "<div class=\"have\"><span class=\"k\">have</span> " ^ esc (E.show_term a) ^ "</div>") (rev asl)) ^
  "<div class=\"show\"><span class=\"k\">to show</span> " ^ esc (E.show_term w) ^ "</div></div>"

fun line_no n = "<span class=\"n\">" ^ Int.toString n ^ "</span>"

(* One line of source. A proof line that ran shows its goals when opened: one for each time a step on it ran. A step in a match
   has one for each case it covers, and a line with an if and a by inside it has the if's goal, then the by's. *)
fun code_line trace v n =
  let
    val text = line_at v n
    val goals = rev (List.mapPartial (fn (l, g) => if l = n then SOME g else NONE) trace)
    val cls = if is_comment text then "c" else "l"
  in
    case goals of
      [] => "<div class=\"" ^ cls ^ "\">" ^ line_no n ^ esc text ^ "</div>\n"
    | _ =>
        "<details class=\"step\"><summary>" ^ line_no n ^ esc text ^ "</summary>" ^
        (if length goals = 1 then goal_html (hd goals)
         else String.concat (ListPair.map (fn (i, g) => "<div class=\"case\">goal " ^ Int.toString i ^ " of " ^
                                                         Int.toString (length goals) ^ "</div>" ^ goal_html g)
                                          (List.tabulate (length goals, fn i => i + 1), goals))) ^
        "</details>\n"
  end

fun lines_html trace v (a, b) =
  String.concat (List.tabulate (Int.max (0, b - a + 1), fn i => code_line trace v (a + i)))

(* Where each item's text is: from its first line to the line before the next item's comment, without the blank lines and the
   comments that end it, which are the next item's. *)
fun spans v (items : S.item list) =
  let
    val starts = map (fn S.Item (l, _, _) => l) items
    val ends = map (fn l => l - 1) (tl starts) @ [Vector.length v]
    fun shrink a b = if b > a andalso (is_blank (line_at v b) orelse is_comment (line_at v b)) then shrink a (b - 1) else b
  in ListPair.map (fn (a, b) => (a, shrink a b)) (starts, ends) end

(* The line a theorem's proof starts on: its first line that is only a {. *)
fun proof_start v (a, b) =
  let fun go n = if n > b then NONE else if trim (line_at v n) = "{" then SOME n else go (n + 1) in go a end

val style = String.concatWith "\n" [
  ":root { --bg: #fdfcf9; --fg: #1d1d1b; --mute: #6b6a64; --line: #e6e3da; --accent: #3F3FD1; --goal: #f3f1ea; --ok: #2e6b3a; }",
  "@media (prefers-color-scheme: dark) { :root { --bg: #1b1b19; --fg: #e8e6df; --mute: #9a988f; --line: #33322e;",
  "  --accent: #8B8BFF; --goal: #252522; --ok: #8fcf98; } }",
  "body { background: var(--bg); color: var(--fg); font: 15px/1.5 system-ui, sans-serif; margin: 0 auto; max-width: 980px;",
  "  padding: 24px 16px 64px; }",
  "header { display: flex; align-items: center; gap: 10px; margin: 0 0 4px; } header svg { width: 32px; height: 32px; color: var(--accent); flex: none; }",
  "h1 { font-size: 22px; margin: 0; } h2 { font-size: 17px; margin: 32px 0 8px; border-bottom: 1px solid var(--line); }",
  ".sub { color: var(--mute); margin: 0 0 16px; }",
  "code, .l, .c, summary, .goal { font: 13px/1.55 ui-monospace, SFMono-Regular, Menlo, monospace; }",
  ".l, .c, summary { white-space: pre; overflow-x: auto; }",
  ".c { color: var(--mute); }",
  ".p { white-space: pre; overflow-x: auto; font: 13px/1.55 ui-monospace, SFMono-Regular, Menlo, monospace; opacity: 0.8; }",
  ".n { display: inline-block; width: 3.2em; color: var(--mute); user-select: none; }",
  ".item { border: 1px solid var(--line); border-radius: 6px; padding: 8px 10px; margin: 10px 0; overflow-x: auto; }",
  ".rests { font-size: 13px; color: var(--mute); margin-top: 6px; }",
  ".rests b { color: var(--ok); font-weight: 600; }",
  "details.proof > summary { color: var(--accent); cursor: pointer; font-family: system-ui, sans-serif; font-size: 13px; }",
  "details.step > summary { cursor: pointer; list-style: none; }",
  "details.step > summary::-webkit-details-marker { display: none; }",
  "details.step > summary:hover, details.step[open] > summary { background: var(--goal); }",
  ".goal { background: var(--goal); border-left: 3px solid var(--accent); margin: 2px 0 6px 3.2em; padding: 4px 10px;",
  "  white-space: pre-wrap; }",
  ".k { color: var(--accent); }",
  ".case { margin: 4px 0 0 3.2em; font-size: 12px; color: var(--mute); }",
  "a { color: var(--accent); }",
  "table { border-collapse: collapse; } td { padding: 2px 12px 2px 0; vertical-align: top; }"]

(* The Fahr prover's mark, docs/logo/fahr-prover-mark.svg, in the page's accent colour. *)
val logo =
  "<svg viewBox=\"0 0 64 64\" role=\"img\" aria-label=\"Fahr prover\"><g transform=\"translate(9.5 0) skewX(-10)\" fill=\"currentColor\">" ^
  "<path d=\"M13 10 H45 L53 15 L45 20 H23 V27 H38 V36 H23 V54 H13 Z\"/>" ^
  "<path d=\"M35 47 L41 53 L54 38\" fill=\"none\" stroke=\"currentColor\" stroke-width=\"5.5\" stroke-linecap=\"round\" " ^
  "stroke-linejoin=\"round\"/></g></svg>"

fun page path (results : E.result list) (program : (string * string) option) =   (* the program's file and text *)
  let
    val src = S.read_file path
    val v = lines_of src
    val items = S.parse src
    val trace = !E.trace
    val imports = !E.imports
    val spans = spans v items
    val defined = List.mapPartial (fn E.Defined (n, _) => SOME n | _ => NONE) results
    val proved = List.mapPartial (fn E.Proved (n, th) => SOME (n, th) | _ => NONE) results
    val examples = length (List.filter (fn E.Checked _ => true | _ => false) results)
    val bad = List.filter (fn (_, th) => not (null (rests_on th))) proved
    fun anchor n = "<a href=\"#" ^ esc n ^ "\">" ^ esc n ^ "</a>"
    fun def_name (n, thy) = if thy = current_theory () andalso mem n defined then anchor n
                            else "<code>" ^ esc n ^ "</code> <span class=\"c\">(" ^ esc thy ^ ")</span>"
    fun item_html (S.Item (_, _, it), (a, b)) =
      case it of
        S.Spec {name, ...} =>
          "<div class=\"item\" id=\"" ^ esc name ^ "\">" ^ lines_html [] v (a, b) ^ "</div>\n"
      | S.Theorem {name, ...} =>
          let
            val th = case List.find (fn (n, _) => n = name) proved of SOME (_, th) => th | NONE => raise Fail name
            val (stop, proof) = case proof_start v (a, b) of SOME p => (p - 1, SOME (p, b)) | NONE => (b, NONE)
            val defs = definitions_in imports (concl th)
            val r = rests_on th
          in
            "<div class=\"item\" id=\"" ^ esc name ^ "\">" ^ lines_html [] v (a, stop) ^
            "<div class=\"rests\">" ^
            (if null r then "<b>Proved by HOL4's kernel,</b> with no oracle or axiom."
             else "Rests on " ^ esc (String.concatWith ", " r) ^ ".") ^
            (if null defs then "" else " Its statement uses " ^ String.concatWith ", " (map def_name defs) ^ ".") ^ "</div>" ^
            (case proof of
               NONE => ""
             | SOME span => "<details class=\"proof\"><summary>the proof: open a step to see its goal</summary>" ^
                            lines_html trace v span ^ "</details>") ^
            "</div>\n"
          end
      | S.Example _ => "<div class=\"item\">" ^ lines_html [] v (a, b) ^ "<div class=\"rests\"><b>Checked</b> by evaluation in HOL4.</div></div>\n"
      | _ => "<div class=\"item\">" ^ lines_html [] v (a, b) ^ "</div>\n"
    (* What sits between items: their comments, and section headings; and, for a file written from a program, as mfc --proofs
       writes one, line for line, the program's own lines where the proof file has none. *)
    val pv = Option.map (lines_of o #2) program
    fun program_line n = case pv of SOME p => line_at p n | NONE => ""
    fun gap_line n =
      if not (is_blank (line_at v n)) then code_line [] v n
      else "<div class=\"p\">" ^ line_no n ^ esc (program_line n) ^ "</div>\n"
    fun gap (first, last) =
      let val ls = List.filter (fn n => not (is_blank (line_at v n)) orelse not (is_blank (program_line n)))
                               (List.tabulate (Int.max (0, last - first + 1), fn i => first + i))
      in if null ls then "" else "<div class=\"gap\">" ^ String.concat (map gap_line ls) ^ "</div>\n" end
    val last_line = Int.max (Vector.length v, case pv of SOME p => Vector.length p | NONE => 0)
    (* A line mfc --proofs wrote, in place of a line of the program: the program's line, with what was written for it folded
       under it, the checks it proved and their goals included. *)
    fun generated a = case pv of SOME _ => not (is_blank (program_line a)) andalso trim (program_line a) <> trim (line_at v a)
                               | NONE => false
    fun written_html (a, its) =
      let
        val names = List.mapPartial (fn S.Item (_, _, S.Theorem {name, ...}) => SOME name | _ => NONE) its
        val specs = length (List.filter (fn S.Item (_, _, S.Spec _) => true | _ => false) its)
        val imports_here = List.exists (fn S.Item (_, _, S.Import _) => true | _ => false) its
        fun note name =
          case List.find (fn (n, _) => n = name) proved of
            SOME (_, th) => "<div class=\"rests\" id=\"" ^ esc name ^ "\"><code>" ^ esc name ^ "</code>: " ^
                            (if null (rests_on th) then "<b>proved by HOL4's kernel,</b> with no oracle or axiom."
                             else "rests on " ^ esc (String.concatWith ", " (rests_on th)) ^ ".") ^ "</div>"
          | NONE => ""
        fun plural n w = Int.toString n ^ " " ^ w ^ (if n = 1 then "" else "s")
      in
        "<div class=\"item\">" ^ "<div class=\"p\">" ^ line_no a ^ esc (program_line a) ^ "</div>" ^
        "<details class=\"proof\"><summary>what mfc --proofs writes for this line: " ^
        String.concatWith " and " ((if imports_here then ["the theories the proofs use"] else []) @
                                   (if specs > 0 then [plural specs "definition"] else []) @
                                   (if null names then [] else [plural (length names) "checked theorem"])) ^
        "</summary>" ^ code_line trace v a ^ String.concat (map note names) ^ "</details></div>\n"
      end
    (* The items, a line at a time: the items that start on a line are shown together. *)
    val groups = List.foldr (fn ((it, sp), acc) => case acc of
                                                    (a, its, b) :: rest => if a = #1 sp then (a, it :: its, Int.max (b, #2 sp)) :: rest
                                                                           else (#1 sp, [it], #2 sp) :: acc
                                                  | [] => [(#1 sp, [it], #2 sp)])
                            [] (ListPair.zip (items, spans))
    fun go prev [] = gap (prev + 1, last_line)
      | go prev ((a, its, b) :: rest) =
          gap (prev + 1, a - 1) ^
          (if generated a then written_html (a, its)
           else String.concat (map (fn it => item_html (it, (a, b))) its)) ^
          go b rest
    val body = go 0 groups
    val name = case program of SOME (file, _) => OS.Path.file file ^ ", with its proofs" | NONE => OS.Path.file path
    fun count n w = Int.toString n ^ " " ^ w ^ (if n = 1 then "" else "s")
    val claims =
      "<table>" ^
      String.concat (map (fn (n, th) =>
                            "<tr><td>" ^ anchor n ^ "</td><td>" ^
                            (if null (rests_on th) then "" else "<b>rests on " ^ esc (String.concatWith ", " (rests_on th)) ^ "</b> ") ^ String.concatWith ", " (map def_name (definitions_in imports (concl th))) ^ "</td></tr>")
                         proved) ^ "</table>"
  in
    String.concat [
      "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">",
      "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">",
      "<title>", esc name, "</title><style>\n", style, "\n</style></head><body>\n",
      "<header>", logo, "<h1>", esc name, "</h1></header>\n",
      "<p class=\"sub\">", count (length proved) "theorem", " proved by HOL4's kernel, ",
      (if null bad then "none resting on an oracle or an axiom" else count (length bad) "resting on an oracle or an axiom"),
      "; ", count (length defined) "definition", "; ", count examples "example", " checked by evaluation. ",
      "Imports ", esc (String.concatWith ", " imports), ". The proofs are folded: open one, then any step of it, to see ",
      "the goal that step was given.</p>\n",
      "<h2>What is claimed, and what each claim uses</h2>\n", claims,
      "<h2>The file</h2>\n", body,
      "</body></html>\n"]
  end

(* A HOL4 script as a page, from what fpScript replayed: each theorem's statement, then its proof folded, each step showing the goal
   it was given. *)
fun script_page {path, src, theorems, trace, stopped, thy} =
  let
    val v = lines_of src
    (* A proof line: opened, each step on it, with the goals it was given. *)
    fun step_line n =
      let
        val text = line_at v n
        val here = rev (List.filter (fn (l, _, _) => l = n) trace)
        fun step (t, gs) =
          "<div class=\"case\">before <code>" ^ esc t ^ "</code>" ^
          (case length gs of 0 => ": no goal left" | 1 => "" | k => ", " ^ Int.toString k ^ " goals") ^ "</div>" ^
          String.concat (map (fn g => goal_html (g, NONE)) gs)
      in
        case here of
          [] => "<div class=\"" ^ (if is_comment text then "c" else "l") ^ "\">" ^ line_no n ^ esc text ^ "</div>\n"
        | _ => "<details class=\"step\"><summary>" ^ line_no n ^ esc text ^ "</summary>" ^
               String.concat (map (fn (_, t, gs) => step (t, gs)) here) ^ "</details>\n"
      end
    fun step_lines (a, b) = String.concat (List.tabulate (Int.max (0, b - a + 1), fn i => step_line (a + i)))
    val n = Vector.length v
    val name = OS.Path.file path
    fun proof_line (a, b) = let fun go k = if k > b then NONE else if trim (line_at v k) = "Proof" then SOME k else go (k + 1)
                            in go a end
    fun theorem_at l = List.find (fn (_, a, _) => a = l) theorems
    val replayed = length (List.filter (fn (nm, _, _) => not (List.exists (fn (s, _, _) => s = nm) stopped)) theorems)
    fun go l acc =
      if l > n then rev acc
      else case theorem_at l of
             SOME (nm, a, b) =>
               let val p = proof_line (a, b)
                   val stop = case p of SOME k => k | NONE => b
                   val note = case List.find (fn (s, _, _) => s = nm) stopped of
                                SOME (_, sl, why) => "<div class=\"rests\">The goals stop at line " ^ Int.toString sl ^ ": " ^ esc why ^ "</div>"
                              | NONE => ""
                   val html = "<div class=\"item\" id=\"" ^ esc nm ^ "\">" ^ lines_html [] v (a, stop) ^
                              "<details class=\"proof\"><summary>the proof: open a step to see its goal</summary>" ^
                              step_lines (stop + 1, b) ^ "</details>" ^ note ^ "</div>\n"
               in go (b + 1) (html :: acc) end
           | NONE => go (l + 1) ((if is_blank (line_at v l) then "" else code_line [] v l) :: acc)
  in
    String.concat [
      "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">",
      "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">",
      "<title>", esc name, "</title><style>\n", style, "\n</style></head><body>\n",
      "<header>", logo, "<h1>", esc name, "</h1></header>\n",
      "<p class=\"sub\">A HOL4 script, read goal by goal: ", Int.toString (length theorems), " proofs, ",
      Int.toString replayed, " replayed to the end from the built theory ", esc thy,
      " by HOL4's TacticParse and goalFrag. The goals are shown in the prover's syntax. Open a proof, then any step of it, to see the ",
      "goal that step was given.</p>\n",
      String.concat (go 1 []),
      "</body></html>\n"]
  end

(* An index of script pages: each script, its proofs, how many replayed to the end, and its goals. *)
fun index_page title (pages : (string * {proofs : int, replayed : int, goals : int}) list) =
  let
    fun row (s, {proofs, replayed, goals}) =
      "<tr><td><a href=\"" ^ esc s ^ "Script.html\">" ^ esc s ^ "Script.sml</a></td><td>" ^ Int.toString proofs ^ " proofs</td><td>" ^
      (if replayed = proofs then "all replayed" else Int.toString replayed ^ " replayed, " ^ Int.toString (proofs - replayed) ^ " stop early") ^
      "</td><td>" ^ Int.toString goals ^ " goals</td></tr>"
    val total = List.foldl (fn ((_, r), a) => a + #proofs r) 0 pages
    val ok = List.foldl (fn ((_, r), a) => a + #replayed r) 0 pages
  in
    String.concat [
      "<!doctype html>\n<html lang=\"en\"><head><meta charset=\"utf-8\">",
      "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">",
      "<title>", esc title, "</title><style>\n", style, "\n</style></head><body>\n",
      "<header>", logo, "<h1>", esc title, "</h1></header>\n",
      "<p class=\"sub\">", Int.toString total, " proofs in ", Int.toString (length pages), " scripts, ", Int.toString ok,
      " of them replayed to the end, each step with the goal it was given, in the prover's syntax.</p>\n",
      "<table>", String.concat (map row pages), "</table>\n</body></html>\n"]
  end

fun write_page out text =
  let
    val dir = OS.Path.dir out
    fun mkdirs d = if d = "" orelse OS.FileSys.access (d, []) then ()
                   else (mkdirs (OS.Path.dir d); OS.FileSys.mkDir d)
    val _ = mkdirs dir
    val os = TextIO.openOut out
  in TextIO.output (os, text); TextIO.closeOut os end

(* A proof file written line for line from a program, as mfc --proofs writes one: the page shows the program's lines between the
   proofs, so it reads as the program with its proofs. *)
fun write_program path program results out = write_page out (page path results (SOME (program, S.read_file program)))

fun write path results out =
  let
    val dir = OS.Path.dir out
    fun mkdirs d = if d = "" orelse OS.FileSys.access (d, []) then ()
                   else (mkdirs (OS.Path.dir d); OS.FileSys.mkDir d)
    val _ = mkdirs dir
    val os = TextIO.openOut out
  in TextIO.output (os, page path results NONE); TextIO.closeOut os end

end
