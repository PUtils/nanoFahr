"""The lowering from FahrGPU to the IR, gpuLowerScript.sml's lower_k written out in Python, for tests. Kernels are check.py's tuples;
binops and unops are check.py's numbers, the float ones blocks of soft.py's. Test code only: the proved lowering is the HOL definition."""

import soft

# check.py's binop numbering, by name
BIN = ['IAdd', 'ISub', 'IMul', 'UDiv', 'SDiv', 'URem', 'SRem', 'IAnd', 'IOr', 'IXor', 'IShl', 'UShr', 'SShr',
       'IEq', 'INe', 'ULt', 'SLt', 'ULe', 'SLe']
DIRECT = {'IAdd': 'LAdd', 'ISub': 'LSub', 'IMul': 'LMul', 'IAnd': 'LAnd', 'IOr': 'LOr', 'IXor': 'LXor',
          'IEq': 'LEq', 'INe': 'LNe', 'ULt': 'LLtU', 'SLt': 'LLtS', 'ULe': 'LLeU', 'SLe': 'LLeS'}
SHIFT = {'IShl': 'LShl', 'UShr': 'LShrU', 'SShr': 'LShrS'}
INT_MIN, M1 = 0x80000000, 0xFFFFFFFF


class Refused(Exception):
    pass


def C(w): return ('LConst', w & 0xFFFFFFFF)
def B(op, x, y): return ('LBin', op, x, y)
def eq0(y): return B('LEq', y, C(0))
def scase(x, y): return B('LOr', eq0(y), B('LAnd', B('LEq', x, C(INT_MIN)), B('LEq', y, C(M1))))


def lower_bin(op, x, y):
    name = BIN[op] if isinstance(op, int) else op
    if name in DIRECT: return B(DIRECT[name], x, y)
    if name in SHIFT: return B(SHIFT[name], x, B('LAnd', y, C(31)))
    if name == 'UDiv': return ('LSel', eq0(y), x, B('LDivU', x, ('LSel', eq0(y), C(1), y)))
    if name == 'URem': return ('LSel', eq0(y), C(0), B('LRemU', x, ('LSel', eq0(y), C(1), y)))
    if name == 'SDiv': return ('LSel', scase(x, y), x, B('LDivS', x, ('LSel', scase(x, y), C(1), y)))
    if name == 'SRem': return ('LSel', scase(x, y), C(0), B('LRemS', x, ('LSel', scase(x, y), C(1), y)))
    raise ValueError(name)


SKIP = ('LSkip',)


def nseq(a, b): return b if a == SKIP else a if b == SKIP else ('LSeq', a, b)


def lower_e(rb, t, e):
    """Code to run first, the expression over what it leaves, and the next free variable."""
    k = e[0]
    if k == 'Const': return SKIP, C(e[1]), t
    if k == 'Reg':
        if e[1] < rb: return SKIP, ('LVar', e[1]), t
        raise Refused('register')
    if k == 'GlobalId': return SKIP, B('LAdd', B('LMul', ('LGroupId',), ('LGroupSize',)), ('LLocalId',)), t
    if k in ('LocalId', 'GroupId', 'GroupSize', 'NumGroups'): return SKIP, ('L' + k,), t
    if k == 'Un':
        p, x, t1 = lower_e(rb, t, e[2])
        if e[1] < 2: return p, ('LUn', ('LNeg', 'LNot')[e[1]], x), t1
        return nseq(p, ('LSeq', ('LSet', t1 + 1, x), soft.UN[e[1]](t1))), ('LVar', t1), t1 + 1
    p1, x1, t1 = lower_e(rb, t, e[2])
    p2, x2, t2 = lower_e(rb, t1, e[3])
    if e[1] < len(BIN): return nseq(p1, p2), lower_bin(e[1], x1, x2), t2
    blk = (soft.HWBIN if HW and e[1] in soft.HWBIN else soft.BIN)[e[1]]
    return (nseq(nseq(p1, p2), ('LSeq', ('LSet', t2 + 1, x1), ('LSeq', ('LSet', t2 + 2, x2), blk(t2)))),
            ('LVar', t2), t2 + 1)


def lower_e2(rb, e1, e2):
    p1, x1, t1 = lower_e(rb, rb, e1)
    p2, x2, _ = lower_e(rb, t1, e2)
    return nseq(p1, p2), x1, x2


def lspace_of(nh, sp):
    if sp[0] == 'Buf': return ('LBuf', sp[1]) if sp[1] < nh else None
    return ('LShared',)


def inside(ws, lsp, x):
    return B('LLtU', x, ('LLen', lsp[1]) if lsp[0] == 'LBuf' else C(ws))


def lower_s(rb, cb, nh, ws, d, s):
    k = s[0]
    if k == 'Skip': return SKIP
    if k == 'Set':
        p, x, _ = lower_e(rb, rb, s[2])
        return nseq(p, ('LSet', s[1], x))
    if k == 'Load':
        (p, x, _), lsp = lower_e(rb, rb, s[3]), lspace_of(nh, s[2])
        if lsp is None: return ('LSet', s[1], C(0))
        return nseq(p, ('LIf', inside(ws, lsp, x), ('LLoad', s[1], lsp, x), ('LSet', s[1], C(0))))
    if k == 'Store':
        (p, x, v), lsp = lower_e2(rb, s[2], s[3]), lspace_of(nh, s[1])
        if lsp is None: return SKIP
        return nseq(p, ('LIf', inside(ws, lsp, x), ('LStore', lsp, x, v), SKIP))
    if k == 'Atomic':
        (p, x, v), lsp = lower_e2(rb, s[3], s[4]), lspace_of(nh, s[2])
        if lsp is None: return SKIP
        return nseq(p, ('LIf', inside(ws, lsp, x), ('LAtomic', s[1], lsp, x, v), SKIP))
    if k == 'Barrier': return ('LBarrier',)
    if k == 'Seq': return ('LSeq', lower_s(rb, cb, nh, ws, d, s[1]), lower_s(rb, cb, nh, ws, d, s[2]))
    if k == 'If':
        p, x, _ = lower_e(rb, rb, s[1])
        return nseq(p, ('LIf', x, lower_s(rb, cb, nh, ws, d, s[2]), lower_s(rb, cb, nh, ws, d, s[3])))
    if k == 'Loop':
        return ('LFor', cb + d, ('LBound', s[2]), ('LSeq', ('LSet', s[1], ('LVar', cb + d)), lower_s(rb, cb, nh, ws, d + 1, s[3])))
    raise ValueError(k)


def efl(e):
    if e[0] == 'Un': return efl(e[2]) + (e[1] >= 2)
    if e[0] == 'Bin': return efl(e[2]) + efl(e[3]) + (e[1] >= len(BIN))
    return 0


def stemps(s):
    """The variables the float operations need, at most: one for each result, and ten more for the last one's block."""
    tmps = lambda n: n + 10 if n else 0
    k = s[0]
    if k in ('Set', 'Load'): return tmps(efl(s[-1]))
    if k == 'Store': return tmps(efl(s[2]) + efl(s[3]))
    if k == 'Atomic': return tmps(efl(s[3]) + efl(s[4]))
    if k == 'Seq': return max(stemps(s[1]), stemps(s[2]))
    if k == 'If': return max(tmps(efl(s[1])), stemps(s[2]), stemps(s[3]))
    if k == 'Loop': return stemps(s[3])
    return 0


def eregs(e):
    if e[0] == 'Reg': return e[1]
    if e[0] == 'Un': return eregs(e[2])
    if e[0] == 'Bin': return max(eregs(e[2]), eregs(e[3]))
    return 0


def sregs(s):
    k = s[0]
    if k in ('Set', 'Load'): return max(s[1], eregs(s[-1]))
    if k == 'Store': return max(eregs(s[2]), eregs(s[3]))
    if k == 'Atomic': return max(eregs(s[3]), eregs(s[4]))
    if k == 'Seq': return max(sregs(s[1]), sregs(s[2]))
    if k == 'If': return max(eregs(s[1]), sregs(s[2]), sregs(s[3]))
    if k == 'Loop': return max(s[1], sregs(s[3]))
    return 0


HW = False


def lower_k(body, shared, nh, hw=False):
    """The IR kernel (body, shared) for a dispatch that binds nh buffers; hw: the target's own float add, sub and mul where exact
    (gpuLower's lower_kh), as for SPIR-V."""
    global HW
    HW = hw
    rb = sregs(body) + 1
    return lower_s(rb, rb + stemps(body), nh, shared, 0, body), shared
