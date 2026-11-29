"""The lowering from FahrGPU to the IR, gpuLowerScript.sml's lower_k written out in Python, for tests. Kernels are check.py's tuples;
binops and unops are check.py's numbers. Test code only: the proved lowering is the HOL definition."""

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
    raise Refused('float operation %s' % name)


def lower_e(cb, e):
    t = e[0]
    if t == 'Const': return C(e[1])
    if t == 'Reg':
        if e[1] < cb: return ('LVar', e[1])
        raise Refused('register')
    if t == 'GlobalId': return B('LAdd', B('LMul', ('LGroupId',), ('LGroupSize',)), ('LLocalId',))
    if t in ('LocalId', 'GroupId', 'GroupSize', 'NumGroups'): return ('L' + t,)
    if t == 'Un':
        if e[1] == 0: return ('LUn', 'LNeg', lower_e(cb, e[2]))
        if e[1] == 1: return ('LUn', 'LNot', lower_e(cb, e[2]))
        raise Refused('float operation')
    return lower_bin(e[1], lower_e(cb, e[2]), lower_e(cb, e[3]))


def lspace_of(nh, sp):
    if sp[0] == 'Buf': return ('LBuf', sp[1]) if sp[1] < nh else None
    return ('LShared',)


def inside(ws, lsp, x):
    return B('LLtU', x, ('LLen', lsp[1]) if lsp[0] == 'LBuf' else C(ws))


def lower_s(cb, nh, ws, d, s):
    k = s[0]
    if k == 'Skip': return ('LSkip',)
    if k == 'Set':
        if s[1] >= cb: raise Refused('register')
        return ('LSet', s[1], lower_e(cb, s[2]))
    if k == 'Load':
        if s[1] >= cb: raise Refused('register')
        x, lsp = lower_e(cb, s[3]), lspace_of(nh, s[2])
        if lsp is None: return ('LSet', s[1], C(0))
        return ('LIf', inside(ws, lsp, x), ('LLoad', s[1], lsp, x), ('LSet', s[1], C(0)))
    if k == 'Store':
        x, v, lsp = lower_e(cb, s[2]), lower_e(cb, s[3]), lspace_of(nh, s[1])
        if lsp is None: return ('LSkip',)
        return ('LIf', inside(ws, lsp, x), ('LStore', lsp, x, v), ('LSkip',))
    if k == 'Atomic':
        x, v, lsp = lower_e(cb, s[3]), lower_e(cb, s[4]), lspace_of(nh, s[2])
        if lsp is None: return ('LSkip',)
        return ('LIf', inside(ws, lsp, x), ('LAtomic', s[1], lsp, x, v), ('LSkip',))
    if k == 'Barrier': return ('LBarrier',)
    if k == 'Seq': return ('LSeq', lower_s(cb, nh, ws, d, s[1]), lower_s(cb, nh, ws, d, s[2]))
    if k == 'If': return ('LIf', lower_e(cb, s[1]), lower_s(cb, nh, ws, d, s[2]), lower_s(cb, nh, ws, d, s[3]))
    if k == 'Loop':
        if s[1] >= cb: raise Refused('register')
        return ('LFor', cb + d, ('LBound', s[2]), ('LSeq', ('LSet', s[1], ('LVar', cb + d)), lower_s(cb, nh, ws, d + 1, s[3])))
    raise ValueError(k)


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


def lower_k(body, shared, nh):
    """The IR kernel (body, shared) for a dispatch that binds nh buffers; raises Refused where HOL's lower_k is NONE."""
    return lower_s(sregs(body) + 1, nh, shared, 0, body), shared
