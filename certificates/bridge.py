#!/usr/bin/env python3
"""Prepares the bridge: the article that proves, from OpenTheory's base library, the assumptions HOL4's articles make that no
article before them proves. These are mostly HOL4's theorems about the connectives, and the definitions of HOL4's constants that
hol4.int reads as base's, which base defines another way.

For a SPEC with a `bridge DIR` line (see chain.py), this writes, in DIR:
  base-thms.art   every theorem kept before the bridge line, as an article HOL4's reader can read
  goals.art       the assumptions after it that nothing proves, likewise
  goals.from      the article each goal is assumed by
  decls.sml       the names HOL4 needs to read them: base's names hol4.int maps to HOL4's, and base's names HOL4 has no
                  counterpart for, which bridge.sml declares as constants and types of its own theory
  bridge.int      the interpretation that reads those declarations back as base's names

Then certificates/bridge.sml, run under HOL4's logging kernel, proves the goals, and certificates/bridge.sh saves its article as
the next round, DIR/round-N.art. Nothing written here is
trusted: HOL4 proves each goal from base's theorems, and the reader checks every step of that proof as it checks the rest.

usage: bridge.py SPEC HOL4INT DIR      for the bridge line naming DIR; its goals are the assumptions up to the next bridge line
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import article  # noqa: E402
import chain    # noqa: E402

THY = "nanofahr_bridge"


def statements_article(stmts):
    """Articles, one after another, each assuming and exporting one (hypotheses, conclusion), each sharing its repeated types and
    terms through the article's dictionary (a statement written out in full can be thousands of times its size)."""
    out = []
    for hyps, concl in stmts:
        memo, keep = {}, []

        def shared(x, body):
            k = memo.get(id(x))
            if k is not None:
                return "%d\nref\n" % k
            text = body(x)
            memo[id(x)] = k = len(memo)
            keep.append(x)
            return text + "%d\ndef\n" % k

        def ty(x):
            return shared(x, lambda x: "%s\nvarType\n" % chain.quote_name(x[1]) if x[0] == "v" else
                          "%s\ntypeOp\n%snil\n%sopType\n" % (chain.quote_name(x[1]), "".join(ty(a) for a in x[2]),
                                                             "cons\n" * len(x[2])))

        def tm(t):
            def body(t):
                k = t[0]
                if k == "V":
                    return "%s\n%svar\nvarTerm\n" % (chain.quote_name(t[1]), ty(t[2]))
                if k == "C":
                    return "%s\nconst\n%sconstTerm\n" % (chain.quote_name(t[1]), ty(t[2]))
                if k == "A":
                    return tm(t[1]) + tm(t[2]) + "appTerm\n"
                return "%s\n%svar\n%sabsTerm\n" % (chain.quote_name(t[1][0]), ty(t[1][1]), tm(t[2]))
            return shared(t, body)

        hs = "".join(tm(h) for h in hyps) + "nil\n" + "cons\n" * len(hyps)
        c = tm(concl)
        out.append("6\nversion\n" + hs + c + "axiom\n" + "".join(tm(h) for h in hyps) + "nil\n" + "cons\n" * len(hyps)
                   + tm(concl) + "thm\n")
    return "".join(out)


def walk_names(t, consts, types):
    def ty(x):
        if x[0] == "o":
            types[x[1]] = len(x[2])
            for a in x[2]:
                ty(a)
        return
    k = t[0]
    if k == "V":
        ty(t[2])
    elif k == "C":
        consts.setdefault(t[1], []).append(t[2])
        ty(t[2])
    elif k == "A":
        walk_names(t[1], consts, types)
        walk_names(t[2], consts, types)
    else:
        ty(t[1][1])
        walk_names(t[2], consts, types)


def term_consts(stmt):
    consts = {}
    for t in stmt[0] + [stmt[1]]:
        walk_names(t, consts, {})
    return set(consts)


def relevant(base, goals, depth=3):
    """The theorems of base the provers can use for these goals: those whose constants all occur in a goal, or in base's
    definitions of a goal's constants, `depth` levels down, and those stated in OpenTheory's names alone. bridge.sml's provers
    cite nothing else, and reading every theorem of a large base takes hours."""
    names = set(CONNECTIVES).union(*(term_consts(g) for g in goals))
    defs, eqdefs = {}, {}
    for s in base:
        c = s[1]
        if not s[0] and c[0] == "A" and c[1][0] == "A" and c[1][1][:2] == ("C", "=") and c[1][2][0] == "C":
            defs.setdefault(c[1][2][1], set()).update(term_consts(s))
        elif not s[0]:
            for h in equation_heads(c):
                eqdefs.setdefault(h, set()).update(term_consts(s))
    # and, for a goal's own constants of HOL4's, the equations stating what each is at each constructor (a size function's, auxiliaries
    # and all): one level only, as most of base is stated so
    names |= set().union(*(eqdefs.get(n, set()) for n in set().union(*(term_consts(g) for g in goals)) if n.startswith("HOL4.")))
    for _ in range(depth):
        names |= set().union(*(defs.get(n, set()) for n in names)) if names else set()
    # and, where a goal names a value of a HOL4 datatype, every base constant of that same datatype, so a theorem that also
    # names the type's other constructors (its distinctness or injectivity, stated over all of them at once) is not dropped for
    # naming a constructor the goal happens to omit. A value's datatype is the head of its result type.
    def result_head(t):
        while t[0] == "o" and t[1] == "->":
            t = t[2][1]
        return t[1] if t[0] == "o" else None
    def const_types(stmt):
        cs = {}
        for t in stmt[0] + [stmt[1]]:
            walk_names(t, cs, {})
        return cs
    goal_types = {h for g in goals for tys in const_types(g).values() for ty in tys
                  for h in [result_head(ty)] if h and h.startswith("HOL4.")}
    if goal_types:
        for s in base:
            for n, tys in const_types(s).items():
                if any(result_head(ty) in goal_types for ty in tys):
                    names.add(n)
    # and every theorem in OpenTheory's own names: bridge-proofs.sml's tactics cite those by statement
    return [s for s in base if term_consts(s) <= names or not any(n.startswith("HOL4.") for n in term_consts(s))]


def equation_heads(t):
    """The constants a conjunction of universally quantified equations, f x1 .. xn = ..., states: each f."""
    while t[0] == "A" and t[1][0] == "C" and t[1][1] == "Data.Bool.!" and t[2][0] == "L":
        t = t[2][2]
    if t[0] == "A" and t[1][0] == "A" and t[1][1][:2] == ("C", "Data.Bool./\\"):
        a, b = equation_heads(t[1][2]), equation_heads(t[2])
        return a | b if a and b else set()
    if t[0] == "A" and t[1][0] == "A" and t[1][1][:2] == ("C", "="):
        h = chain.head(t[1][2])
        return {h} if h != "?" and t[1][2][0] == "A" else set()
    return set()


CONNECTIVES = {"=", "select", "Data.Bool.T", "Data.Bool.F", "Data.Bool.~", "Data.Bool./\\", "Data.Bool.\\/",
               "Data.Bool.==>", "Data.Bool.!", "Data.Bool.?", "Data.Bool.?!", "Data.Bool.cond"}


def lgg(tys):
    """The least general type of which each of tys is an instance. A constant used at each of them has a type that is a
    generalization of this one, so declaring it at this one admits only instances of its real type."""
    table = {}

    def go(a, b):
        if a == b:
            return a
        if a[0] == "o" and b[0] == "o" and a[1] == b[1] and len(a[2]) == len(b[2]):
            return ("o", a[1], tuple(go(x, y) for x, y in zip(a[2], b[2])))
        return table.setdefault((a, b), ("v", "g%d" % len(table)))

    out = tys[0]
    for t in tys[1:]:
        table.clear()
        out = go(out, t)
    return out


def sml_type(ty):
    if ty[0] == "v":
        return "TyV %s" % sml(ty[1])
    return "TyO (%s, [%s])" % (sml(ty[1]), ", ".join(sml_type(a) for a in ty[2]))


def sml(s):
    """An SML string: a name as HOL4's reader keys it, its namespace joined by dots, a component's own dots among them."""
    s = s.replace(article.ESC_DOT, ".")
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


NAMES = {"Data.List.::": "Data_List_cons", "Data.List.[]": "Data_List_nil", "Data.List.@": "Data_List_append",
         "Data.Pair.,": "Data_Pair_comma", "Data.Pair.*": "Data_Pair_prod", "Data.Sum.+": "Data_Sum_sum",
         "Data.Unit.()": "Data_Unit_unit", "Number.Natural.<": "Number_Natural_less", "Number.Natural.>": "Number_Natural_greater",
         "Number.Natural.<=": "Number_Natural_lesseq", "Number.Natural.>=": "Number_Natural_greatereq",
         "Number.Natural.*": "Number_Natural_times", "Number.Natural.+": "Number_Natural_plus",
         "Number.Natural.-": "Number_Natural_minus", "Number.Natural.^": "Number_Natural_power", "Set.{}": "Set_empty",
         "Function.^": "Function_pow"}


def mangle(n):
    """The name a base constant or type has in the bridge's theory: HOL4's prove_base_assums's names where it has one."""
    n = n.replace(article.ESC_DOT, ".")
    if n in NAMES:
        return NAMES[n]
    return re.sub(r"[^A-Za-z0-9]", lambda m: "_%02x" % ord(m.group(0)) if m.group(0) != "." else "_", n)


def main():
    if len(sys.argv) != 4:
        print(__doc__)
        return 2
    spec_path, hol4int, bridge_dir = sys.argv[1:]
    items = chain.spec(spec_path)
    marks = [i for i, it in enumerate(items) if it[2:] == ("bridge",)]
    at = next(i for i in marks if os.path.realpath(items[i][0]) == os.path.realpath(bridge_dir))
    end = next((i for i in marks if i > at), len(items))
    out = items[at][0]
    os.makedirs(out, exist_ok=True)
    c = chain.Chain(lambda s: None)
    c.pending, _, c.missing_types = chain.first_reading(items)
    for item in items[:at]:
        if item[2:] != ("bridge",):
            c.article(item[0], item[1])
    base = list(c.theorems)
    ndefs = len(c.definitions)
    nunproved = len(c.unproved)
    for item in items[at + 1:end]:
        c.article(item[0], item[1])       # the bridge's rounds so far, then what they bridge to
    # The definitions the articles after the bridge make, such as HOL4's LET, are usable by the bridge too: where it cites one,
    # chain.py makes that the constant's definition, and the article's own definition of it later reuses it.
    base += c.definitions[ndefs:]
    a = ("v", "A")
    base.append(([], ("A", ("A", ("C", "=", ("o", "->", (("o", "->", (a, a)), ("o", "->", (("o", "->", (a, a)), ("o", "bool", ())))))),
                               ("C", chain.UNWANTED_ID, ("o", "->", (a, a)))), chain.UNWANTED_ID_BODY)))
    # The three axioms stay assumptions: the reader starts with them.
    goals, seen, sources = [], set(), []
    for s, p, hyps, concl in c.unproved[nunproved:]:
        if s not in seen and not os.path.basename(p).startswith("axiom-"):
            seen.add(s)
            goals.append((hyps, concl))
            sources.append(os.path.basename(p))
    if not goals:
        # Done: the files stay as the last round read them, its interpretation above all, which reads its names back.
        print("%d theorems of base, 0 goals" % len(base))
        return 0
    base = relevant(base, goals)
    open(os.path.join(out, "base-thms.art"), "w").write(statements_article(base))
    open(os.path.join(out, "goals.art"), "w").write(statements_article(goals))
    open(os.path.join(out, "goals.from"), "w").write("".join("%d %s\n" % (i, a) for i, a in enumerate(sources)))

    consts, types = {}, {}
    for hyps, concl in base + goals:
        for t in hyps + [concl]:
            walk_names(t, consts, types)
    # base's name -> HOL4's, from hol4.int read backwards
    back = {}
    for (kind, k), v in article.interpretation(hol4int).items():
        back.setdefault((kind, v), k)
    prim_c = {"=": ("min", "="), "select": ("min", "@")}
    prim_t = {"bool": ("min", "bool"), "->": ("min", "fun"), "ind": ("min", "ind")}

    # Only the connectives, =, @, the rest of HOL4's boolTheory and the primitive types are read as HOL4's own. Every other name of base's is a constant or
    # type of the bridge's theory, at base's type: hol4.int reads some of HOL4's constants as base's more general ones (HOL4's
    # empty relation relates one type, base's two), and base's theorems about those could not be read as HOL4's.
    def hol(n, prim):
        if n in prim:
            return prim[n]
        if n.startswith("Data.Bool."):
            return tuple(back[("const", n)][5:].split(".", 1))
        if n.startswith(("HOL4.bool.", "HOL4.min.")):
            return tuple(n[5:].split(".", 1))
        return None

    mapped_c, mapped_t, own_c, own_t, theories = [], [], [], [], set()
    for n in sorted(consts):
        h = hol(n, prim_c)
        if h:
            mapped_c.append((n, h))
            theories.add(h[0])
        else:
            own_c.append((n, mangle(n), lgg(consts[n])))
    for n in sorted(types):
        h = hol(n, prim_t)
        if h:
            mapped_t.append((n, h))
            theories.add(h[0])
        else:
            own_t.append((n, mangle(n), types[n]))
    with open(os.path.join(out, "decls.sml"), "w") as f:
        f.write("(* Written by certificates/bridge.py. *)\n")
        f.write("val theories = [%s];\n" % ", ".join(sml(t) for t in sorted(theories - {"min", "bool"})))
        f.write("val mapped_consts = [\n  %s];\n" % ",\n  ".join("(%s, (%s, %s))" % (sml(n), sml(a), sml(b)) for n, (a, b) in mapped_c))
        f.write("val mapped_types = [\n  %s];\n" % ",\n  ".join("(%s, (%s, %s))" % (sml(n), sml(a), sml(b)) for n, (a, b) in mapped_t))
        f.write("datatype tydesc = TyV of string | TyO of string * tydesc list;\n")
        f.write("val own_consts = [\n  %s];\n" % ",\n  ".join("(%s, %s, %s)" % (sml(n), sml(m), sml_type(t)) for n, m, t in own_c))
        f.write("val own_types = [\n  %s];\n" % ",\n  ".join("(%s, %s, %d)" % (sml(n), sml(m), a) for n, m, a in own_t))
    with open(os.path.join(out, "bridge.int"), "w") as f:
        f.write("# Written by certificates/bridge.py: bridge.sml's own names, read as base's.\n")
        for n, m, _ in own_c:
            f.write('const "HOL4.%s.%s" as %s\n' % (THY, m, chain.quote_name(n)))
        for n, m, _ in own_t:
            f.write('type "HOL4.%s.%s" as %s\n' % (THY, m, chain.quote_name(n)))
    print("%d theorems of base, %d goals, %d of base's names HOL4 lacks" % (len(base), len(goals), len(own_c) + len(own_t)))
    return 0


if __name__ == "__main__":
    sys.exit(article.deep(main))
