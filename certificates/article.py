#!/usr/bin/env python3
"""Reads an OpenTheory article without checking it, for what it states: the constants and types it defines, the axioms it assumes
and the theorems it exports, each statement as a string that two alpha-equivalent statements share.

This is not a checker, and nothing here is trusted: certificates/reader/reader, CakeML's proved reader, checks every inference.
This only lists statements, so that certificates/chain.py can say which axioms an earlier article proved.

usage: article.py FILE...      prints each file's definitions, axioms and theorems
"""
import functools
import re
import sys
import threading


# A dot inside a namespace component, as the article's \\. writes it: kept apart from the dots between components, so that the
# name is written back as it was read (HOL4's record constructors, such as asm's recordtype.asm_config, have one).
ESC_DOT = "\u2024"


def name_of(tok):
    """A quoted article name, unescaped: \\" and \\\\ stand for themselves, and \\. for ESC_DOT."""
    s, out, i = tok[1:-1], [], 0
    while i < len(s):
        if s[i] == "\\" and i + 1 < len(s):
            out.append(ESC_DOT if s[i + 1] == "." else s[i + 1])
            i += 2
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


# Types are ("v", name) or ("o", name, args); terms are ("V", name, ty), ("C", name, ty), ("A", f, x) or ("L", (name, ty), body).

def show_type(ty):
    if ty[0] == "v":
        return "'" + ty[1]
    if not ty[2]:
        return ty[1]
    return ty[1] + "(" + ",".join(show_type(a) for a in ty[2]) + ")"


def show_term(tm):
    """A statement with bound variables numbered from their binder, so alpha-equivalent terms print the same; free variables
    keep their names and types."""
    out = []

    def go(t, bound):
        k = t[0]
        if k == "V":
            key = (t[1], t[2])
            for depth, b in enumerate(reversed(bound)):
                if b == key:
                    out.append("#%d" % depth)
                    return
            out.append("%s:%s" % (t[1], show_type(t[2])))
        elif k == "C":
            out.append("%s:%s" % (t[1], show_type(t[2])))
        elif k == "A":
            out.append("(")
            go(t[1], bound)
            out.append(" ")
            go(t[2], bound)
            out.append(")")
        else:
            out.append("(\\%s. " % show_type(t[1][1]))
            go(t[2], bound + [t[1]])
            out.append(")")

    go(tm, [])
    return "".join(out)


def statement(hyps, concl):
    return " ".join(sorted(show_term(h) for h in hyps)) + " |- " + show_term(concl)


THM = ("thm",)


def interpretation(path):
    """An OpenTheory interpretation file, such as HOL4's hol4.int, as a map from each ("const" or "type", name) to the name it
    is read as. Constants and types are kept apart: a type and a constant may share a name."""
    m = {}
    for line in open(path, encoding="utf8"):
        g = re.match(r'\s*(type|const)\s+("(?:[^"\\]|\\.)*")\s+as\s+("(?:[^"\\]|\\.)*")', line)
        if g:
            m[(g.group(1), name_of(g.group(2)))] = name_of(g.group(3))
    return m


def read(path, rename=None, terms=False):
    """The article's events, in order: ("const", name), ("type", name), ("axiom", statement) and ("thm", statement). rename maps
    ("const" or "type", name) to the name it is read as. With terms, an axiom's and a theorem's events also carry its
    (hypotheses, conclusion) as terms."""
    events, stack, d = [], [], {}
    rename = rename or {}
    pop = stack.pop
    with open(path, encoding="utf8") as f:
        for line in f:
            c = line.strip()
            if not c or c[0] == "#":
                continue
            if c[0] == '"':
                stack.append(name_of(c))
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
                n = pop()                    # a type operator or constant is its name
                stack.append(rename.get(("type" if c == "typeOp" else "const", n), n))
            elif c == "varType":
                stack.append(("v", pop()))
            elif c == "opType":
                args = pop()
                stack.append(("o", pop(), tuple(args)))
            elif c == "var":
                ty = pop()
                stack.append((pop(), ty))
            elif c == "varTerm":
                n, ty = pop()
                stack.append(("V", n, ty))
            elif c == "constTerm":
                ty = pop()
                stack.append(("C", pop(), ty))
            elif c == "appTerm":
                x = pop()
                stack.append(("A", pop(), x))
            elif c == "absTerm":
                b = pop()
                stack.append(("L", pop(), b))
            elif c in ("refl", "assume", "betaConv", "sym"):
                pop()
                stack.append(THM)
            elif c in ("appThm", "deductAntisym", "eqMp", "proveHyp", "trans", "absThm", "subst"):
                pop()
                pop()
                stack.append(THM)
            elif c == "axiom":
                concl = pop()
                hyps = pop()
                events.append(("axiom", statement(hyps, concl)) + (((hyps, concl),) if terms else ()))
                stack.append(THM)
            elif c == "thm":
                concl = pop()
                hyps = pop()
                pop()
                events.append(("thm", statement(hyps, concl)) + (((hyps, concl),) if terms else ()))
            elif c == "defineConst":
                pop()
                n = pop()
                events.append(("const", n))
                stack.append(n)
                stack.append(THM)
            elif c == "defineConstList":
                pop()
                pairs = pop()
                for n, _ in pairs:
                    events.append(("const", n))
                stack.append([n for n, _ in pairs])
                stack.append(THM)
            elif c == "defineTypeOp":
                pop()
                pop()
                rep = pop()
                ab = pop()
                n = pop()
                events += [("type", n), ("const", ab), ("const", rep)]
                stack += [n, ab, rep, THM, THM]
            else:
                raise ValueError("%s: unknown command %r" % (path, c))
    return events


def deep(f):
    """f(), on a thread with a stack large enough for the recursion terms need: CakeML's articles have terms nested thousands
    deep, past Python's default limit."""
    sys.setrecursionlimit(1000000)
    threading.stack_size(1 << 29)
    result = []
    t = threading.Thread(target=lambda: result.append(f()))
    t.start()
    t.join()
    if not result:
        sys.exit(1)
    return result[0]


def main():
    for p in sys.argv[1:]:
        for kind, what in read(p):
            print(kind, what)


if __name__ == "__main__":
    main()


def canonical(hyps, concl):
    """The statement with its type variables and free variables renamed in the order they first appear, so that two statements
    one gets from the other by renaming them share it; and the type variables and free variables, in that order."""
    tyvars, frees = [], []

    def ty(t):
        if t[0] == "v":
            if t[1] not in tyvars:
                tyvars.append(t[1])
            return ("v", "a%d" % tyvars.index(t[1]))
        return ("o", t[1], tuple(ty(a) for a in t[2]))

    def tm(t, bound):
        k = t[0]
        if k == "V":
            if (t[1], t[2]) in bound:
                return ("V", t[1], ty(t[2]))
            if (t[1], t[2]) not in frees:
                frees.append((t[1], t[2]))
            return ("V", "v%d" % frees.index((t[1], t[2])), ty(t[2]))
        if k == "C":
            return ("C", t[1], ty(t[2]))
        if k == "A":
            return ("A", tm(t[1], bound), tm(t[2], bound))
        v = (t[1][0], t[1][1])
        return ("L", (v[0], ty(v[1])), tm(t[2], bound | {v}))

    c = tm(concl, frozenset())
    hs = [tm(h, frozenset()) for h in hyps]
    return statement(hs, c), tyvars, frees


def consts_in(t, out):
    if t[0] == "C":
        out.add(t[1])
    elif t[0] == "A":
        consts_in(t[1], out)
        consts_in(t[2], out)
    elif t[0] == "L":
        consts_in(t[2], out)
    return out


@functools.lru_cache(maxsize=None)
def dead_only_consts(path):
    """The constants of an article that only its dead axioms (those live_axioms leaves out) mention, and that it does not
    define: as HOL4's realax's of its construction of the reals. Nothing exported can depend on what they are."""
    live = live_axioms(path)
    dead, other, n = set(), set(), 0
    for ev in read(path, terms=True):
        if ev[0] in ("axiom", "thm"):
            hyps, concl = ev[2]
            cs = set()
            for t in list(hyps) + [concl]:
                consts_in(t, cs)
            if ev[0] == "axiom" and n not in live:
                dead |= cs
            else:
                other |= cs
            n += ev[0] == "axiom"
        elif ev[0] == "const":
            other.add(ev[1])
    return frozenset(dead - other)


@functools.lru_cache(maxsize=None)
def live_axioms(path):
    """The axiom commands of an article, numbered from 0 in order, whose theorems some exported theorem's proof uses. An
    article can assume what it only uses for theorems it then leaves out, as HOL4's realax does its quotient construction
    of the reals: those assumptions need no proof, since nothing a later article sees rests on them."""
    stack, d, live, n = [], {}, set(), 0
    pop, push = None, None
    pop = stack.pop
    push = stack.append
    none = frozenset()
    with open(path, encoding="utf8") as f:
        for line in f:
            c = line.strip()
            if not c or c[0] == "#":
                continue
            if c[0] == '"' or c[0].isdigit() or c[0] == "-":
                push(int(c) if c[0] != '"' else None)
            elif c == "def":
                k = pop()
                d[k] = stack[-1]
            elif c == "ref":
                push(d[pop()])
            elif c == "remove":
                push(d.pop(pop()))
            elif c == "nil":
                push(None)
            elif c in ("pop", "pragma", "version"):
                pop()
            elif c in ("typeOp", "const", "varType", "varTerm"):
                pop()
                push(None)
            elif c in ("cons", "opType", "var", "constTerm", "appTerm", "absTerm"):
                pop()
                pop()
                push(None)
            elif c == "hdTl":
                pop()
                push(None)
                push(None)
            elif c in ("refl", "assume", "betaConv"):
                pop()
                push(none)
            elif c == "sym":
                push(pop())
            elif c in ("appThm", "deductAntisym", "eqMp", "proveHyp", "trans", "absThm", "subst"):
                a, b = pop(), pop()
                push((a if isinstance(a, frozenset) else none) | (b if isinstance(b, frozenset) else none))
            elif c == "axiom":
                pop()
                pop()
                push(frozenset((n,)))
                n += 1
            elif c == "thm":
                pop()
                pop()
                x = pop()
                if not isinstance(x, frozenset):
                    raise ValueError("%s: thm of %r" % (path, x))
                live |= x
            elif c == "defineConst":
                pop()
                pop()
                push(None)
                push(none)
            elif c == "defineConstList":
                th = pop()
                pop()
                push(None)
                push(th)
            elif c == "defineTypeOp":
                th = pop()
                pop()
                pop()
                pop()
                pop()
                push(None)
                push(None)
                push(None)
                push(th)
                push(th)
            else:
                raise ValueError("%s: unknown command %r" % (path, c))
    return live
