#!/usr/bin/env python3
"""Writes, for each script of hol/, a page script that renders it goal by goal in a build process of its own, so that no other
script's context leaks into its replay; and holIndexScript.sml, the index over them. Run it when hol/ gains a script:
  python3 gen.py && Holmake holIndexTheory
"""
import glob
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
HOL = os.path.join(HERE, "..", "..", "hol")
SKIP = {"checks"}    # no proofs: it checks the others


def main():
    scripts = sorted(os.path.basename(p)[:-len("Script.sml")] for p in glob.glob(os.path.join(HOL, "*Script.sml")))
    scripts = [s for s in scripts if s not in SKIP]
    for old in glob.glob(os.path.join(HERE, "*ReadScript.sml")):
        os.remove(old)
    for s in scripts:
        src = open(os.path.join(HOL, s + "Script.sml")).read()
        m = re.search(r"^Libs\n((?:[ \t]+.*\n)+)", src, re.M)
        libs = m.group(1).split() if m else []
        with open(os.path.join(HERE, s + "ReadScript.sml"), "w") as f:
            f.write(f"""(* hol/{s}Script.sml read goal by goal, in a build process of its own. Written by gen.py. *)
Theory {s}Read
Ancestors
  {s}
Libs
  {" ".join(["fpScript"] + libs)}

val _ = fpScript.write "../../hol/{s}Script.sml" "{s}" "../../build/prover/hol/{s}Script.html";
""")
    quoted = ", ".join(f'"{s}"' for s in scripts)
    with open(os.path.join(HERE, "holIndexScript.sml"), "w") as f:
        f.write(f"""(* The index of hol/'s pages, from the summary each page's own build wrote beside it. Written by gen.py. *)
Theory holIndex
Ancestors
  {" ".join(s + "Read" for s in scripts)}
Libs
  fpRender

val scripts = [{quoted}];
fun summary s =
  let val is = TextIO.openIn ("../../build/prover/hol/" ^ s ^ "Script.html.summary")
      val ns = map (valOf o Int.fromString) (String.tokens Char.isSpace (TextIO.inputAll is))
      val _ = TextIO.closeIn is
  in (s, {{proofs = List.nth (ns, 0), replayed = List.nth (ns, 1), goals = List.nth (ns, 2)}}) end;
val _ = fpRender.write_page "../../build/prover/hol/index.html" (fpRender.index_page "hol/, read goal by goal" (map summary scripts));
""")
    print(f"wrote {len(scripts)} page scripts and holIndexScript.sml")


if __name__ == "__main__":
    main()
