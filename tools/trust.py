#!/usr/bin/env python3
"""Writes TRUST.md from TRUST.in.md and what the built theories say, so that each theorem it cites is there, proved, and resting on
no oracle or axiom, and is named where it is.

  tools/trust.py cited    writes build/trust/cited.txt, what TRUST.in.md cites, for tools/trust/trustReportScript.sml
  tools/trust.py render   writes TRUST.md from TRUST.in.md and docs/trust/theorems.txt, which that script wrote
  tools/trust.py check    fails unless TRUST.md is what render would write: run by make test, with no HOL needed

make trust runs all three: it needs hol/, hol/vm and hol/vm/compiled built (or BUILT=/a/checkout/hol whose are).
"""
import glob
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEMPLATE = os.path.join(ROOT, "TRUST.in.md")
RECORD = os.path.join(ROOT, "docs", "trust", "theorems.txt")
OUT = os.path.join(ROOT, "TRUST.md")
MARK = re.compile(r"\{\{(thm|theory) ([A-Za-z0-9_]+)(?:\.([A-Za-z0-9_']+))?\}\}")


def scripts():
    """Each theory of this repository, by name, and its script, from the root."""
    found = {}
    for path in glob.glob(os.path.join(ROOT, "hol", "**", "*Script.sml"), recursive=True):
        rel = os.path.relpath(path, ROOT)
        if "/test/" in rel or "/trial/" in rel:
            continue
        found[os.path.basename(path)[:-len("Script.sml")]] = rel
    return found


def cited():
    text = re.sub(r"\A<!--.*?-->\n", "", open(TEMPLATE).read(), flags=re.S)
    os.makedirs(os.path.join(ROOT, "build", "trust"), exist_ok=True)
    seen = []
    for kind, thy, name in MARK.findall(text):
        line = f"thm {thy} {name}" if kind == "thm" else f"theory {thy}"
        if line not in seen:
            seen.append(line)
    with open(os.path.join(ROOT, "build", "trust", "cited.txt"), "w") as f:
        f.write("ours " + " ".join(sorted(scripts())) + "\n" + "\n".join(seen) + "\n")
    return 0


def record():
    checked, theories, thms = None, {}, {}
    lines = open(RECORD).read().split("\n")
    i = 0
    while i < len(lines):
        w = lines[i].split()
        if not w or w[0] == "#":
            i += 1
        elif w[0] == "checked":
            checked = (int(w[1]), int(w[2]), w[4:])
            i += 1
        elif w[0] == "theory":
            theories[w[1]] = (int(w[2]), int(w[3]))
            i += 1
        elif w[0] == "missing":
            (theories if w[1] == "theory" else thms)[w[2]] = None
            i += 1
        elif w[0] == "thm":
            body, uses = [], []
            i += 1
            while lines[i] != "end":
                if lines[i].startswith("uses "):
                    uses.append(lines[i][5:])
                else:
                    body.append(lines[i][2:])
                i += 1
            thms[w[1]] = (w[2] == "ok", " ".join(w[3:]), "\n".join(body), uses)
            i += 1
        else:
            raise SystemExit(f"{RECORD}: cannot read {lines[i]!r}")
    return checked, theories, thms


def definition_line(path, name):
    """Where a constant is defined: its Definition, or else the first line that defines it some other way."""
    lines = open(os.path.join(ROOT, path)).read().split("\n")
    for pattern in [r"Definition\s+" + re.escape(name) + r"(_def)?\b", r"(Datatype|Type|Overload)\b.*\b" + re.escape(name) + r"\b",
                    r"^\s*" + re.escape(name) + r"\b.*="]:
        for n, l in enumerate(lines, 1):
            if re.match(pattern, l):
                return n
    return None


def theorem_line(path, name):
    for n, l in enumerate(open(os.path.join(ROOT, path)), 1):
        if re.match(r"Theorem\s+" + re.escape(name) + r"\b", l):
            return n
    return None


def render_text():
    checked, theories, thms = record()
    where = scripts()
    errors = []
    used = []

    def sub(m):
        kind, thy, name = m.groups()
        if thy not in where:
            errors.append(f"{m.group(0)}: no theory {thy} in hol/")
            return m.group(0)
        path = where[thy]
        if kind == "theory":
            got = theories.get(thy)
            if got is None:
                errors.append(f"{m.group(0)}: the theory is not built, or not loaded by the report")
                return m.group(0)
            if got[1]:
                errors.append(f"{m.group(0)}: {got[1]} of its theorems rest on an oracle or an axiom")
            return f"[`{path}`]({path}) ({got[0]} theorems)"
        key = f"{thy}.{name}"
        got = thms.get(key)
        if got is None:
            errors.append(f"{m.group(0)}: no such theorem in the built theories")
            return m.group(0)
        if not got[0]:
            errors.append(f"{m.group(0)}: rests on {got[1]}")
        line = theorem_line(path, name)
        if line is None:
            errors.append(f"{m.group(0)}: no Theorem {name} in {path}")
            return m.group(0)
        if key not in used:
            used.append(key)
        return f"[`{name}`]({path}#L{line})"

    text = open(TEMPLATE).read()
    text = re.sub(r"\A<!--.*?-->\n", "", text, flags=re.S)
    text = MARK.sub(sub, text)
    total, n, bad = checked
    if bad:
        errors.append("rests on an oracle or an axiom: " + ", ".join(bad))
    text = text.replace("{{checked}}",
                        f"This file is generated (`make trust`) from the built theories: {total} theorems in {n} theories of `hol/`, "
                        f"none resting on an oracle or an axiom, and each theorem named below is there, at the line linked.")
    statements = ["## The statements\n",
                  "Each theorem cited above, as HOL4 prints it from the built theory: what is claimed, word for word, and the definitions of "
                  "this repository its statement uses, which are what a reader must read to know what it means.\n"]
    for key in used:
        thy, name = key.split(".", 1)
        uses = []
        for u in thms[key][3]:
            t, n = u.split(".", 1)
            path = where.get(t)
            line = definition_line(path, n) if path else None
            uses.append(f"[`{n}`]({path}#L{line})" if line else f"[`{n}`]({path})" if path else f"`{n}`")
        said = f"\n\nIts statement uses {', '.join(uses)}." if uses else ""
        statements.append(f"<details><summary><code>{name}</code>, in <code>{where[thy]}</code></summary>\n\n```\n{thms[key][2]}\n```{said}\n\n</details>\n")
    text = text.replace("{{statements}}", "\n".join(statements))
    if errors:
        raise SystemExit("FAIL trust:\n  " + "\n  ".join(errors))
    return text.rstrip("\n") + "\n"


def main():
    what = sys.argv[1] if len(sys.argv) > 1 else ""
    if what == "cited":
        return cited()
    if what == "render":
        open(OUT, "w").write(render_text())
        print("wrote TRUST.md")
        return 0
    if what == "check":
        if open(OUT).read() != render_text():
            print("FAIL trust: TRUST.md is not what TRUST.in.md and docs/trust/theorems.txt give: run tools/trust.py render, "
                  "or make trust if the theories changed")
            return 1
        print("PASS trust: TRUST.md is generated, and every theorem it cites is proved and rests on no oracle or axiom")
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
