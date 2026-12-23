#!/usr/bin/env python3
"""Joins OpenTheory articles into one stream for CakeML's proved reader, certificates/reader/reader.

The reader accepts an `axiom` command only for one of HOL's three axioms, so articles cannot simply be concatenated: an article
assumes the theorems of the ones before it. This rewrites the stream so that each theorem an article exports, and each definition
it makes, is also kept in the reader's dictionary, and a later article's assumption of a statement kept that way becomes a
reference to it. An assumption that no earlier article proved is left as an `axiom` command, which the reader rejects unless it
is one of the three axioms. So nothing here is trusted: a wrong reference makes a later inference fail, never succeed wrongly.

Names are translated on the way, constant by constant and type by type, by an interpretation such as HOL4's hol4.int.

usage:
  chain.py SPEC                 writes the stream to standard output
  chain.py SPEC --goals         lists the assumptions no earlier article proves, the ones a bridge must prove

SPEC is a file of lines, each one of the following, where $VARIABLES in paths are read from the environment:
  include SPEC                  read SPEC's lines here, as if pasted: the renaming so far is in force for them and theirs
                                stays in force after; its paths resolve against its own directory. So one spec extends another
  package DIR NAME              the articles of OpenTheory package NAME, from DIR/NAME/NAME.thy, in its order
  interpretation FILE           translate names by FILE from here on
  interpretation? FILE          the same, if FILE exists: certificates/bridge.py writes it
  rename FROM TO                translate one constant's name from here on
  article FILE                  one article
  report FILE                   one article whose theorems the reader prints at the end; other articles' theorems it checks
                                but does not print
  articles FILE                 the articles FILE lists, each after the ones defining the names it uses
  reports FILE                  the same, each a report
  bridge DIR                    the articles certificates/bridge.sh has HOL4 write in DIR, round-N.art, proving the
                                assumptions of what follows from what comes before
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import article  # noqa: E402

KEY = 10 ** 12   # dictionary keys above any an article uses



def quote_name(name):
    """A name with its namespace: dots between components stay, dots inside a component are escaped. Names here come
    already split, so only quotes and backslashes need escaping."""
    return '"' + name.replace("\\", "\\\\").replace('"', '\\"').replace(article.ESC_DOT, "\\.") + '"'


def package_articles(root, name, seen=None):
    """The articles of an OpenTheory package, in an order where each comes after the blocks it imports."""
    seen = set() if seen is None else seen
    if name in seen:
        return []
    seen.add(name)
    path = os.path.join(root, name, name + ".thy")
    text = open(path, encoding="utf8").read()
    blocks = {}
    for m in re.finditer(r"^([A-Za-z0-9_-]+)\s*\{(.*?)^\}", text, re.S | re.M):
        blocks[m.group(1)] = m.group(2)
    out, done = [], set()

    def visit(b):
        if b in done:
            return
        done.add(b)
        body = blocks[b]
        for imp in re.findall(r"import:\s*([A-Za-z0-9_-]+)", body):
            visit(imp)
        for art in re.findall(r'article:\s*"([^"]+)"', body):
            out.append(os.path.join(root, name, art))
        for pkg in re.findall(r"package:\s*([A-Za-z0-9_-]+?)-[0-9.]+\s*$", body, re.M):
            out.extend(package_articles(root, pkg, seen))

    visit("main")
    return out


def names(path):
    """The constant and type names an article uses, and the ones it defines."""
    used, prev = set(), None
    for line in open(path, encoding="utf8"):
        c = line.strip()
        if c in ("const", "typeOp") and prev and prev[0] == '"':
            used.add(article.name_of(prev))
        prev = c
    defined = {w for k, w in article.read(path) if k in ("const", "type")}
    return used, defined


def in_order(paths):
    """Articles sorted so that each comes after the ones defining the names it uses, keeping the given order otherwise."""
    info = {p: names(p) for p in paths}
    definer = {n: p for p in paths for n in info[p][1]}
    out, done = [], set()

    def visit(p, path=()):
        if p in done:
            return
        if p in path:
            raise ValueError("articles depend on each other: " + " ".join(os.path.basename(x) for x in path))
        for n in sorted(info[p][0] - info[p][1]):
            if n in definer:
                visit(definer[n], path + (p,))
        done.add(p)
        out.append(p)

    for p in paths:
        visit(p)
    return out


def rounds(d):
    """The bridge's articles in DIR, round-N.art, the last round first: each round proves what the one before it cites."""
    if not os.path.isdir(d):
        return []
    found = [(int(m.group(1)), os.path.join(d, f)) for f in os.listdir(d) for m in [re.match(r"round-(\d+)\.art$", f)] if m]
    return [p for _, p in sorted(found, reverse=True)]


def spec(path):
    """The articles a SPEC names, each with the renaming in force for it."""
    return spec_from(path, {})[0]


def spec_from(path, rename):
    """spec, from the renaming in force where the SPEC begins; and the renaming in force where it ends. An include line reads
    another SPEC in its place."""
    items, rename = [], dict(rename)
    base = os.path.dirname(os.path.abspath(path))
    for line in open(path, encoding="utf8"):
        w = line.split()
        if not w or w[0].startswith("#"):
            continue
        p = lambda s: os.path.join(base, os.path.expanduser(os.path.expandvars(s)))
        if w[0] == "package":
            items += [(a, dict(rename)) for a in package_articles(p(w[1]), w[2])]
        elif w[0] == "interpretation":
            rename.update(article.interpretation(p(w[1])))
        elif w[0] == "interpretation?":
            if os.path.exists(p(w[1])):
                rename.update(article.interpretation(p(w[1])))
        elif w[0] == "rename":
            rename[("const", w[1])] = w[2]
        elif w[0] == "article":
            items.append((p(w[1]), dict(rename)))
        elif w[0] == "report":
            items.append((p(w[1]), dict(rename), "report"))
        elif w[0] in ("articles", "reports"):
            report = ("report",) if w[0] == "reports" else ()
            items += [(a, dict(rename)) + report for a in in_order([p(x) for x in open(p(w[1])).read().split()])]
        elif w[0] == "bridge":
            items.append((p(w[1]), dict(rename), "bridge"))
            items += [(r, dict(rename)) for r in rounds(p(w[1]))]
        elif w[0] == "include":
            more, rename = spec_from(p(w[1]), rename)
            items += more
        else:
            raise ValueError("%s: unknown line %r" % (path, line))
    return items, rename


def emit_type(ty):
    """Commands that push a type."""
    if ty[0] == "v":
        return "%s\nvarType\n" % quote_name(ty[1])
    return "%s\ntypeOp\n%snil\n%sopType\n" % (quote_name(ty[1]), "".join(emit_type(a) for a in ty[2]), "cons\n" * len(ty[2]))


def emit_term(t):
    """Commands that push a term."""
    k = t[0]
    if k == "V":
        return "%s\n%svar\nvarTerm\n" % (quote_name(t[1]), emit_type(t[2]))
    if k == "C":
        return "%s\nconst\n%sconstTerm\n" % (quote_name(t[1]), emit_type(t[2]))
    if k == "A":
        return emit_term(t[1]) + emit_term(t[2]) + "appTerm\n"
    return "%s\n%svar\n%sabsTerm\n" % (quote_name(t[1][0]), emit_type(t[1][1]), emit_term(t[2]))


def is_refl(t):
    """Whether t is a = a."""
    return t[0] == "A" and t[1][0] == "A" and t[1][1][0] == "C" and t[1][1][1] == "=" and t[1][2] == t[2]


def head(t):
    while t[0] == "A":
        t = t[1]
    return t[1] if t[0] == "C" else "?"


def inst_type(ty, tys):
    if ty[0] == "v":
        return tys.get(ty[1], ty)
    return ("o", ty[1], tuple(inst_type(a, tys) for a in ty[2]))


def match_type(p, t, tys):
    if p[0] == "v":
        if p[1] in tys:
            return tys[p[1]] == t
        tys[p[1]] = t
        return True
    return t[0] == "o" and p[1] == t[1] and len(p[2]) == len(t[2]) and all(match_type(a, b, tys) for a, b in zip(p[2], t[2]))


def frees_of(t, bound=()):
    k = t[0]
    if k == "V":
        return set() if (t[1], t[2]) in bound else {(t[1], t[2])}
    if k == "C":
        return set()
    if k == "A":
        return frees_of(t[1], bound) | frees_of(t[2], bound)
    return frees_of(t[2], bound + ((t[1][0], t[1][1]),))


def strip_id(t):
    """t without its numeral markers: each Unwanted.id x as x."""
    k = t[0]
    if k == "A":
        if t[1][0] == "C" and t[1][1] == UNWANTED_ID:
            return strip_id(t[2])
        return ("A", strip_id(t[1]), strip_id(t[2]))
    if k == "L":
        return ("L", t[1], strip_id(t[2]))
    return t


def consts_of(t):
    k = t[0]
    if k == "C":
        return {t[1]}
    if k == "A":
        return consts_of(t[1]) | consts_of(t[2])
    if k == "L":
        return consts_of(t[2])
    return set()


def first_reading(items):
    """A first reading of a stream: each constant's definition body, where it is defined; and the kept theorems a later
    article uses, the only ones the reader need store."""
    c = Chain(lambda s: None)
    for item in items:
        if item[2:] != ("bridge",):
            c.article(item[0], item[1], item[2:] == ("report",))
    out = {UNWANTED_ID: UNWANTED_ID_BODY}
    for _, concl in c.definitions:
        out.setdefault(concl[1][2][1], concl[2])
    return out, c.used, {n: a for n, a in c.missing_types.items() if n not in c.defined_types or n in c.synthesized}


def definitions_of(items):
    return first_reading(items)[0]


PRIMITIVE_TYPES = ("bool", "->", "ind")

# HOL4's logging kernel writes its numeral marker, arithmetic$NUMERAL, as Unwanted.id: the identity, which the opentheory tool
# removes. Read raw, an article names it, and no article defines it; the chain defines it as the identity before its first use.
UNWANTED_ID = "Unwanted.id"
UNWANTED_ID_BODY = ("L", ("x", ("v", "A")), ("V", "x", ("v", "A")))


def tyvars_type(ty):
    if ty[0] == "v":
        return {ty[1]}
    return set().union(*[tyvars_type(a) for a in ty[2]]) if ty[2] else set()


def tyvars_term(t):
    k = t[0]
    if k in ("V", "C"):
        return tyvars_type(t[2])
    if k == "A":
        return tyvars_term(t[1]) | tyvars_term(t[2])
    return tyvars_type(t[1][1]) | tyvars_term(t[2])


def match(p, t):
    """Instantiations of p's type variables and free variables that make it t, up to renaming bound variables; or None."""
    tys, tms = {}, {}

    def go(p, t, pb, tb):
        k = p[0]
        if k == "V":
            key = (p[1], p[2])
            if key in pb:
                i = len(pb) - 1 - pb[::-1].index(key)
                return t[0] == "V" and (t[1], t[2]) in tb and len(tb) - 1 - tb[::-1].index((t[1], t[2])) == i
            if frees_of(t) & set(tb):
                return False
            if key in tms:
                return tms[key] == t
            if not match_type(p[2], type_of(t), tys):
                return False
            tms[key] = t
            return True
        if k != t[0]:
            return False
        if k == "C":
            return p[1] == t[1] and match_type(p[2], t[2], tys)
        if k == "A":
            return go(p[1], t[1], pb, tb) and go(p[2], t[2], pb, tb)
        return match_type(p[1][1], t[1][1], tys) and go(p[2], t[2], pb + [(p[1][0], p[1][1])], tb + [(t[1][0], t[1][1])])

    if not go(p, t, [], []):
        return None
    tys = {a: b for a, b in tys.items() if b != ("v", a)}
    tms = {a: b for a, b in tms.items() if b != ("V", a[0], inst_type(a[1], tys))}
    return tys, tms


def type_of(tm):
    k = tm[0]
    if k in ("V", "C"):
        return tm[2]
    if k == "A":
        return type_of(tm[1])[2][1]
    return ("o", "->", (tm[1][1], type_of(tm[2])))


class Chain:
    def __init__(self, emit):
        self.emit = emit
        self.kept = {}          # statement -> dictionary key
        self.next = KEY
        self.unproved = []      # (statement, article) of assumptions no earlier article proves
        self.defined = set()    # constants defined so far
        self.defined_types = set()   # and types: a theory can name a type and a constant alike, as hreal does
        self.placeholders = set()    # constants only dead axioms use, defined as @x. T (placeholder)
        self.definitions = []   # (hypotheses, conclusion) of each constant's definition
        self.pending = {}       # constant -> the body of its definition somewhere in the stream, from a first reading
        self.missing_types = {} # type -> its arity, for types used that no article defines
        self.synthesized = set()  # the types define_type defined
        self.used = set()       # statements of kept theorems a later article uses
        self.needed = None      # from a first reading, the ones to store in the reader's dictionary; None: all
        self.theorems = []      # (hypotheses, conclusion) of each kept theorem, in order
        self.pats = {}          # head constant -> [(dictionary key, conclusion)] of the kept theorems without hypotheses
        self.local = ("HOLLight.",)   # names an article defines for itself: OpenTheory's packages define these more than once

    def definition(self, concl):
        """(name, body) if concl is c = t, the definition of a constant c nothing has defined yet, with t closed and its type
        variables in c's type, so that defining c as t is a definition the reader accepts; else None."""
        if not (concl[0] == "A" and concl[1][0] == "A" and concl[1][1][0] == "C" and concl[1][1][1] == "="):
            return None
        c, t = concl[1][2], concl[2]
        if (c[0] != "C" or c[1] in self.defined or c[1] in self.placeholders or c[1] in ("=", "select") or frees_of(t)
                or type_of(t) != c[2]):
            return None
        if not tyvars_term(t) <= tyvars_type(c[2]):
            return None
        return c[1], t

    def predefine(self, n):
        """Commands that define n, used before the article that defines it, as that article will: by the definition a first
        reading of the whole stream found (self.pending). The later definition then reuses this one."""
        t = self.pending[n]
        out = []
        for m in sorted(consts_of(t)):
            if m not in self.defined and m in self.pending and m != n:
                out.append(self.predefine(m))
        k = self.fresh()
        out.append("%s\n%sdefineConst\n%d\ndef\npop\npop\n" % (quote_name(n), emit_term(t), k))
        # stack after defineConst: const thm. The theorem is stored at k and both dropped; keep() below records it.
        self.defined.add(n)
        ty = type_of(t)
        eq = ("o", "->", (ty, ("o", "->", (ty, ("o", "bool", ())))))
        stmt = ("A", ("A", ("C", "=", eq), ("C", n, ty)), t)
        out.append("%d\nref\n" % k)
        saved, self.emit = self.emit, out.append
        self.keep([], stmt, definition=True)
        self.emit = saved
        self.definitions.append(([], stmt))
        out.append("pop\n")
        return "".join(out)

    def placeholder(self, n, ty):
        """Commands that define a constant no article defines, at the one type it is used at, as @x. T: a definition, which the
        reader checks, and nothing about the constant. Only for a constant only the article's dead axioms mention (article's
        dead_only_consts), such as HOL4's realax's of its construction of the reals, which the chain leaves out."""
        b = ("o", "bool", ())
        t = ("A", ("C", "select", ("o", "->", (("o", "->", (ty, b)), ty))), ("L", ("x", ty), ("C", "Data.Bool.T", b)))
        # Kept apart from self.defined: what a placeholder stands for is nothing, so no axiom becomes a definition through it.
        self.placeholders.add(n)
        return "%s\n%sdefineConst\npop\npop\n" % (quote_name(n), emit_term(t))

    def unwrapped(self, hyps, concl):
        """For a statement with numeral markers (Unwanted.id t), as a raw article writes it: commands that push it, derived
        from a kept theorem stating it without them, by rewriting each Unwanted.id t to t with Unwanted.id's definition; or
        None."""
        if hyps or UNWANTED_ID not in consts_of(concl):
            return None
        bare = strip_id(concl)
        bs = article.statement([], bare)
        if bs in self.kept:
            self.used.add(bs)
            push = "%d\nref\n" % self.kept[bs]
        else:
            push = self.instance([], bare)
            if push is None:
                return None
        a = ("v", "A")
        dstmt = article.statement([], ("A", ("A", ("C", "=", ("o", "->", (("o", "->", (a, a)), ("o", "->", (("o", "->", (a, a)), ("o", "bool", ())))))), ("C", UNWANTED_ID, ("o", "->", (a, a)))), UNWANTED_ID_BODY))
        if dstmt not in self.kept:
            return None
        self.used.add(dstmt)
        dk = self.kept[dstmt]

        def conv(t):
            """Commands that push |- t = strip_id t."""
            if UNWANTED_ID not in consts_of(t):
                return emit_term(t) + "refl\n"
            k = t[0]
            if k == "A" and t[1][0] == "C" and t[1][1] == UNWANTED_ID:
                x = t[2]
                ty = type_of(x)
                lemma = ('"A"\n%snil\ncons\ncons\nnil\ncons\nnil\nnil\ncons\ncons\n%d\nref\nsubst\n' % (emit_type(ty), dk)
                         + emit_term(x) + "refl\nappThm\n"
                         + emit_term(("A", ("L", ("x", ty), ("V", "x", ty)), x)) + "betaConv\ntrans\n")
                return lemma + conv(x) + "trans\n"
            if k == "A":
                return conv(t[1]) + conv(t[2]) + "appThm\n"
            return "%s\n%svar\n" % (quote_name(t[1][0]), emit_type(t[1][1])) + conv(t[2]) + "absThm\n"

        return conv(concl) + "sym\n" + push + "eqMp\n"

    def define_type(self, n, arity):
        """Commands that define a type n no article defines, as HOL4 defines its type itself: the one-element subset
        {x | x = @y. T} of a type variable. A type definition, which the reader checks; nothing is assumed about the type. The
        type's two bijection theorems are kept, and for HOL4's itself its one value, the_value, is defined, so that a bridge
        can prove what HOL4's articles assume of them."""
        if arity != 1:
            raise ValueError("type %s is used but no article defines it" % n)
        a, b = ("v", "A"), ("o", "bool", ())
        fun = lambda x, y: ("o", "->", (x, y))
        eq = lambda ty: ("C", "=", fun(ty, fun(ty, b)))
        t = ("A", ("C", "select", fun(fun(a, b), a)), ("L", ("y", a), ("C", "Data.Bool.T", b)))
        pred = ("L", ("x", a), ("A", ("A", eq(a), ("V", "x", a)), t))
        ab, rep = "nanoFahr." + n + ".abs", "nanoFahr." + n + ".rep"
        ty = ("o", n, (a,))
        out = [quote_name(x) + "\n" for x in (n, ab, rep)]
        out.append('"A"\nnil\ncons\n')
        out.append(emit_term(("A", pred, t)) + "betaConv\nsym\n" + emit_term(t) + "refl\neqMp\n")
        out.append("defineTypeOp\n")
        self.defined_types.add(n)
        self.defined.update((ab, rep))
        self.synthesized.add(n)
        # stack: type abs rep abs_rep rep_abs
        av, rv = ("V", "a", ty), ("V", "r", a)
        absc, repc = ("C", ab, fun(a, ty)), ("C", rep, fun(ty, a))
        abs_rep = ("A", ("A", eq(fun(ty, ty)), ("L", ("a", ty), ("A", absc, ("A", repc, av)))), ("L", ("a", ty), av))
        rep_abs = ("A", ("A", eq(fun(a, b)), ("L", ("r", a), ("A", ("A", eq(a), ("A", repc, ("A", absc, rv))), rv))),
                   ("L", ("r", a), ("A", pred, rv)))
        saved, self.emit = self.emit, out.append
        self.keep([], rep_abs, definition=True)
        out.append("pop\n")
        self.keep([], abs_rep, definition=True)
        out.append("pop\npop\npop\npop\n")
        self.definitions += [([], rep_abs), ([], abs_rep)]
        if n == "HOL4.bool.itself":
            body = ("A", absc, t)
            out.append('"HOL4.bool.the_value"\n' + emit_term(body) + "defineConst\n")
            dstmt = ("A", ("A", eq(ty), ("C", "HOL4.bool.the_value", ty)), body)
            self.keep([], dstmt, definition=True)
            out.append("pop\npop\n")
            self.defined.add("HOL4.bool.the_value")
            self.definitions.append(([], dstmt))
        self.emit = saved
        return "".join(out)

    def fresh(self):
        k = self.next
        self.next += 1
        return k

    def localize(self, n, path, rename, kind="const"):
        """The name a definition of n gets: the name it is renamed to, a name of this article's own for a local name, or n."""
        if (kind, n) in rename:
            return rename[(kind, n)]
        if not n.startswith(self.local):
            return n
        art = os.path.basename(path).rsplit(".art", 1)[0].replace(".", "-")
        new = n.split(".", 1)[0] + "." + art + "." + n.split(".", 1)[1]
        rename[(kind, n)] = new
        return new

    def keep(self, hyps, concl, definition=False):
        """Emits commands that store the theorem on top of the stack, leaving it there. A constant's definition is always
        stored: the two readings may differ on where a constant is defined, and so on which uses refer to it."""
        stmt = article.statement(hyps, concl)
        if stmt in self.kept:
            return
        k = self.fresh()
        self.kept[stmt] = k
        self.theorems.append((hyps, concl))
        if not hyps:
            self.pats.setdefault(head(concl), []).append((k, concl, stmt))
        if definition or self.needed is None or stmt in self.needed:
            self.emit("%d\ndef\n" % k)

    def instance(self, hyps, concl):
        """Commands that push an earlier theorem this statement is an instance of, instantiated to it; or None. Only
        statements without hypotheses are matched."""
        if hyps:
            return None
        for k, pc, pstmt in self.pats.get(head(concl), ()):
            m = match(pc, concl)
            if m is None:
                continue
            self.used.add(pstmt)
            tys, tms = m
            out = []
            for a, ty in tys.items():
                out.append("%s\n%snil\ncons\ncons\n" % (quote_name(a), emit_type(ty)))
            out.append("nil\n" + "cons\n" * len(tys))
            for (a, aty), t in tms.items():
                out.append("%s\n%svar\n%snil\ncons\ncons\n" % (quote_name(a), emit_type(inst_type(aty, tys)), emit_term(t)))
            out.append("nil\n" + "cons\n" * len(tms))
            out.append("nil\ncons\ncons\n%d\nref\nsubst\n" % k)
            return "".join(out)
        return None

    def rename_pairs(self, news):
        """Commands that, with a theorem on a list of (name, variable) pairs on the stack, give each pair its new name."""
        out, kt = [], self.fresh()
        out.append("%d\ndef\npop\n" % kt)                      # the theorem, kept aside
        kp = [self.fresh() for _ in news]
        for i, new in enumerate(news):
            ka, kv = self.fresh(), self.fresh()
            out.append("hdTl\n%d\ndef\npop\n" % ka)           # the rest of the list, kept aside; the pair on top
            out.append("hdTl\n%d\ndef\npop\npop\n" % kv)     # the pair's variable, as a list; its name dropped
            out.append("%s\n%d\nremove\ncons\n%d\ndef\npop\n" % (quote_name(new), kv, kp[i]))
            out.append("%d\nremove\n" % ka)
        out.append("pop\nnil\n")
        for i in reversed(range(len(news))):
            k = self.fresh()
            out.append("%d\ndef\npop\n%d\nremove\n%d\nremove\ncons\n" % (k, kp[i], k))
        out.append("%d\nremove\n" % kt)
        return "".join(out)

    def article(self, path, rename, report=False):
        """Emits one article of the stream. Only a reported article's theorems are exported, for the reader to print."""
        emit = self.emit
        rename = dict(rename)
        stack, d = [], {}
        pop = stack.pop
        naxioms = 0
        with open(path, encoding="utf8") as f:
            for line in f:
                c = line.strip()
                if not c or c[0] == "#":
                    continue
                if c[0] == '"':
                    stack.append(article.name_of(c))
                elif c[0].isdigit() or c[0] == "-":
                    stack.append(int(c))
                elif c == "def":
                    k = pop()
                    d[k] = stack[-1]
                elif c == "ref":
                    stack.append(d[pop()])
                elif c == "remove":
                    stack.append(d.pop(pop()))
                elif c == "nil":
                    stack.append([])
                elif c == "cons":
                    t = pop()
                    h = pop()
                    stack.append([h] + t)
                elif c == "hdTl":
                    l = pop()
                    stack.append(l[0])
                    stack.append(l[1:])
                elif c in ("pop", "pragma", "version"):
                    pop()
                elif c == "typeOp" or c == "const":
                    n = pop()
                    key = ("type" if c == "typeOp" else "const", n)
                    renamed = key in rename
                    if renamed:
                        n = rename[key]
                    if c == "const" and n not in self.defined and n in self.pending:
                        emit("pop\n" + self.predefine(n) + "%s\n" % quote_name(n))
                    elif c == "typeOp" and n not in self.defined_types and n in self.missing_types:
                        emit("pop\n" + self.define_type(n, self.missing_types[n]) + "%s\n" % quote_name(n))
                    elif renamed:
                        emit("pop\n%s\n" % quote_name(n))
                    stack.append(n)
                    emit(c + "\n")
                    continue
                elif c == "varType":
                    stack.append(("v", pop()))
                elif c == "opType":
                    args = pop()
                    n = pop()
                    if n not in self.defined_types and n not in PRIMITIVE_TYPES:
                        self.missing_types.setdefault(n, len(args))
                    stack.append(("o", n, tuple(args)))
                elif c == "var":
                    ty = pop()
                    stack.append((pop(), ty))
                elif c == "varTerm":
                    n, ty = pop()
                    stack.append(("V", n, ty))
                elif c == "constTerm":
                    ty = pop()
                    n = pop()
                    if (n not in self.defined and n not in self.placeholders and n not in self.pending and not tyvars_type(ty)
                            and n in article.dead_only_consts(path)):
                        emit(self.placeholder(n, ty))
                    stack.append(("C", n, ty))
                elif c == "appTerm":
                    x = pop()
                    stack.append(("A", pop(), x))
                elif c == "absTerm":
                    b = pop()
                    stack.append(("L", pop(), b))
                elif c in ("refl", "assume", "betaConv", "sym"):
                    pop()
                    stack.append(article.THM)
                elif c in ("appThm", "deductAntisym", "eqMp", "proveHyp", "trans", "absThm", "subst"):
                    pop()
                    pop()
                    stack.append(article.THM)
                elif c == "axiom":
                    concl = pop()
                    hyps = pop()
                    s = article.statement(hyps, concl)
                    stack.append(article.THM)
                    ordinal = naxioms
                    naxioms += 1
                    inst = None if s in self.kept else self.instance(hyps, concl)
                    unwrap = None if s in self.kept or inst else self.unwrapped(hyps, concl)
                    if s in self.kept:
                        self.used.add(s)
                        emit("pop\npop\n%d\nref\n" % self.kept[s])
                    elif inst:
                        emit("pop\npop\n" + inst)
                    elif unwrap:
                        emit("pop\npop\n" + unwrap)
                    else:
                        refl = not hyps and is_refl(concl)
                        dfn = None if hyps or refl else self.definition(concl)
                        dead = ordinal not in article.live_axioms(path)
                        if dfn and dead and not all(m in self.defined or m in ("=", "select") for m in consts_of(dfn[1])):
                            # A definition in terms of what nothing defines, such as HOL4's realax's of its reals by
                            # their construction, which its article leaves out: the constant is defined elsewhere.
                            dfn = None
                        if refl:
                            emit("pop\npop\n%srefl\n" % emit_term(concl[1][2]))
                        elif dfn:
                            # The definition of a constant nothing has defined yet: define it, here.
                            n, t = dfn
                            k = self.fresh()
                            emit("pop\npop\n%s\n%sdefineConst\n%d\ndef\npop\npop\n%d\nremove\n" % (quote_name(n), emit_term(t), k, k))
                            self.defined.add(n)
                            self.keep([], concl, definition=True)
                            self.definitions.append(([], concl))
                        elif dead:
                            # No theorem the article exports rests on this one, so any theorem of its conclusion will do:
                            # the one assume makes, with the conclusion as a hypothesis too. Nothing later sees it.
                            k = self.fresh()
                            emit("%d\ndef\npop\npop\n%d\nremove\nassume\n" % (k, k))
                        else:
                            self.unproved.append((s, path, hyps, concl))
                            emit("axiom\n")
                    continue
                elif c == "thm":
                    concl = pop()
                    hyps = pop()
                    pop()
                    s = article.statement(hyps, concl)
                    if not report:
                        # Not reported: the reader need not export it, and keep it to print at the end.
                        emit("pop\npop\n")
                        self.keep(hyps, concl)
                        emit("pop\n")
                        continue
                    if s not in self.kept:
                        # stack: thm hyps concl. Keep the theorem, then export it as the article does.
                        a, b = self.next, self.next + 1
                        self.next += 2
                        emit("%d\ndef\npop\n%d\ndef\npop\n" % (a, b))
                        self.keep(hyps, concl)
                        emit("%d\nremove\n%d\nremove\n" % (b, a))
                    emit("thm\n")
                    continue
                elif c == "defineConst":
                    tm = pop()
                    n = pop()
                    new = self.localize(n, path, rename)
                    if new != n:
                        k = self.fresh()
                        emit("%d\ndef\npop\npop\n%s\n%d\nremove\n" % (k, quote_name(new), k))
                        n = new
                    stack.append(n)
                    stack.append(article.THM)
                    ty = type_of(tm)
                    eq = ("o", "->", (ty, ("o", "->", (ty, ("o", "bool", ())))))
                    dstmt = ("A", ("A", ("C", "=", eq), ("C", n, ty)), tm)
                    if n in self.defined:
                        # Defined already, by an earlier definition from an assumption: the same definition, reused.
                        k = self.kept.get(article.statement([], dstmt))
                        self.used.add(article.statement([], dstmt))
                        if k is None:
                            raise ValueError("%s: defines %s again, differently" % (path, n))
                        emit("pop\npop\n%s\nconst\n%d\nref\n" % (quote_name(n), k))
                        continue
                    self.defined.add(n)
                    emit("defineConst\n")
                    self.keep([], dstmt, definition=True)
                    self.definitions.append(([], dstmt))
                    continue
                elif c == "defineConstList":
                    pop()
                    pairs = pop()
                    news = [self.localize(n, path, rename) for n, _ in pairs]
                    if news != [n for n, _ in pairs]:
                        emit(self.rename_pairs(news))
                    self.defined.update(news)
                    stack.append(news)
                    stack.append(article.THM)
                elif c == "defineTypeOp":
                    pop()
                    pop()
                    rep = pop()
                    ab = pop()
                    n = pop()
                    news = [self.localize(n, path, rename, "type"), self.localize(ab, path, rename),
                            self.localize(rep, path, rename)]
                    if news != [n, ab, rep]:
                        k1, k2 = self.fresh(), self.fresh()
                        emit("%d\ndef\npop\n%d\ndef\npop\npop\npop\npop\n" % (k1, k2))
                        emit("".join(quote_name(x) + "\n" for x in news))
                        emit("%d\nremove\n%d\nremove\n" % (k2, k1))
                        n, ab, rep = news
                    self.defined_types.add(n)
                    self.defined.update((ab, rep))
                    stack += [n, ab, rep, article.THM, article.THM]
                else:
                    raise ValueError("%s: unknown command %r" % (path, c))
                emit(line if line.endswith("\n") else line + "\n")
        # What the article leaves in the dictionary and on the stack would stay in the reader's memory for the rest of the
        # stream: clear it.
        emit("".join("%d\nremove\npop\n" % k for k in d) + "pop\n" * len(stack))


def main():
    if len(sys.argv) < 2:
        print(__doc__)
        return 2
    goals = "--goals" in sys.argv[2:]
    out = sys.stdout
    items = spec(sys.argv[1])
    chain = Chain((lambda s: None) if goals else out.write)
    chain.pending, chain.needed, chain.missing_types = first_reading(items)
    for item in items:
        if item[2:] != ("bridge",):
            chain.article(item[0], item[1], item[2:] == ("report",))
    if goals:
        seen = set()
        for s, p, _, _ in chain.unproved:
            if s not in seen:
                seen.add(s)
                print(os.path.basename(p), s)
    else:
        sys.stderr.write("%d assumptions no earlier article proves\n" % len(chain.unproved))
    return 0


if __name__ == "__main__":
    sys.exit(article.deep(main))
