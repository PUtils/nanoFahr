#!/usr/bin/env python3
"""A prototype of the translator's native backend, NTL straight to Arm64, for measuring only: nothing here is proved, and nothing
ships from it.

Reads a .nfb file and writes Apple Arm64 assembly for one function, NAME(k), over vm.pnk's control block at k, as bench/ntl_proto.py
does for Pancake. A block starts at the same places, but runs on through every fall-through and every jmp, copying the code it
reaches, up to a bound, with one fuel charge for all of it. Then:

- the 16 registers live in fixed machine registers, r0 to r9 in x19 to x28 and r10 to r15 in x9 to x14, the fuel in x15;
- a direct jump or branch is a direct Arm64 branch to its block, with no dispatch; a branch right after a compare tests its flags;
- jr first tries the pcs after the code's jal, when there are at most four, by direct branches, then a table of every pc;
- the fuel charge is one subs and one branch; a bounds check is one compare against a limit for each access width, computed once on
  entry.

Everything else, and every block the fuel does not cover, and every access out of bounds, is handed to vm.pnk's vm_step (nf_pk_step)
at the instruction concerned, with the fuel that instruction would see, so the run stops where the machine stops.

Usage: ntl_a64.py file.nfb NAME > file.s"""
import os
import re
import struct
import sys

# VM register j lives in REG[j].
REG = ['x%d' % j for j in range(19, 29)] + ['x%d' % j for j in range(9, 15)]
FUEL = 'x15'
K = 'x0'        # the control block; also the argument to nf_pk_step
MEM = 'x1'      # the instance's memory
LIM = {1: 'x2', 2: 'x3', 4: 'x4', 8: 'x5'}   # an access of n bytes at ea is in bounds iff ea < LIM[n] = max(msz - n + 1, 0)

ALU = {16: 'add', 17: 'sub', 18: 'mul', 19: 'and', 20: 'orr', 21: 'eor', 22: 'lsl', 23: 'lsr', 29: 'asr', 80: 'umulh'}
CMP = {24: 'lo', 25: 'eq', 28: 'lt'}          # ltu, eq, slt: 1 or 0
EXT = {4: 'sxtb', 5: 'sxth', 6: 'sxtw', 7: None}
DIV = {26: 'udiv', 27: 'urem', 30: 'sdiv', 31: 'srem'}
LOAD = {32: (1, 'ldrb', 'w'), 33: (8, 'ldr', 'x'), 36: (2, 'ldrh', 'w'), 37: (4, 'ldr', 'w')}
STORE = {34: (1, 'strb', 'w'), 35: (8, 'str', 'x'), 38: (2, 'strh', 'w'), 39: (4, 'str', 'w')}
CONTROL = (48, 49, 50, 51)
# For measuring what each costs only: NTL_A64_DROP=nofuel,nocheck leaves out the fuel charges or the bounds checks, so the code is no
# longer the machine's (a run out of fuel or out of bounds goes wrong).
DROP = set(os.environ.get('NTL_A64_DROP', '').split(','))
# NTL_A64_DROP=plain: blocks as the dispatch loop has them, one fall-through run each, for comparing.
SUPER = 'plain' not in DROP
LIMIT = 32
M64 = (1 << 64) - 1
# The optimisations of docs/design/optimizer.md, each off unless named, as in NTL_A64_OPT=loop,fast,widex: every one keeps the machine's
# fuel, traps and final state. With none named the code is as it was.
#   loop       a counted loop is entered through a guard that settles its fuel and every access on entry, then runs with no charge or
#              check (pass 1)
#   fast       the guarded loop runs U trips a round: pointers, immediate offsets, steps once a round, madd, wide stores and copies
#              (pass 2); widex makes the wide stores without vector registers
#   unroll=U   U trips a round (default 4), a power of 2
#   bce        a second copy of each block reached by direct branches, without the bounds checks the facts on its edges settle
#              (pass 3)
#   range      a guarded loop may address through a register the trip computes, when its range is known (pass 4)
#   search     loops with exits, guarded, with a count of short runs that sends a loop back to its checked blocks (pass 5)
#   tracecall  a block runs on through jal into the callee (pass 6); trace also runs on through the fall-through of bnz
#   merge      the accesses through one base in a block share one check
#   ret        a jal is a bl and a jr returns through ret, so the return stack predicts it
OPT = {}
for _o in os.environ.get('NTL_A64_OPT', '').split(','):
    if _o:
        _k, _, _v = _o.partition('=')
        OPT[_k] = _v or True
UNROLL = int(OPT.get('unroll', 4))


def opcode_cost(op):
    return 1   # machineScript.sml's opcode_cost: every instruction costs 1 until the cost table arrives


def decode(code, i):
    op, a, b, c = code[8 * i], code[8 * i + 1], code[8 * i + 2], code[8 * i + 3]
    imm = struct.unpack_from('<I', code, 8 * i + 4)[0]
    return op, a, b, c, imm


def sext32(imm):
    return imm - (1 << 32) if imm & 0x80000000 else imm


def fast(op, a, b, c, imm, mods):
    """The instructions translated inline, when they decode; everything else goes to vm_step."""
    r3z = a < 16 and b < 16 and c < 16 and imm == 0
    r2z = a < 16 and b < 16 and c == 0 and imm == 0
    r2 = a < 16 and b < 16 and c == 0
    if op == 2:
        return a < 16 and b == 0 and c == 0
    if op == 3 or op in EXT:
        return r2z
    if op in ALU or op in CMP or op in DIV:
        return r3z
    if op in LOAD or op in STORE:
        return r2
    if op == 48:
        return a == 0 and b == 0 and c == 0
    if op in (49, 50):
        return a < 16 and b == 0 and c == 0
    if op == 51:
        return a < 16 and b == 0 and c == 0 and imm == 0
    return False


def mov_imm(rd, v):
    """rd := the 64-bit value v, by movz or movn and movk."""
    v &= (1 << 64) - 1
    hw = [(v >> (16 * s)) & 0xffff for s in range(4)]
    if hw.count(0xffff) > hw.count(0):
        out = []
        for s in range(4):
            if hw[s] != 0xffff:
                if not out:
                    out.append('movn %s, #%d, lsl #%d' % (rd, hw[s] ^ 0xffff, 16 * s))
                else:
                    out.append('movk %s, #%d, lsl #%d' % (rd, hw[s], 16 * s))
        return out or ['movn %s, #0' % rd]
    out = []
    for s in range(4):
        if hw[s] != 0:
            out.append(('movz' if not out else 'movk') + ' %s, #%d, lsl #%d' % (rd, hw[s], 16 * s))
    return out or ['mov %s, #0' % rd]


def add_imm(rd, rn, v):
    if v == 0:
        return [] if rd == rn else ['mov %s, %s' % (rd, rn)]
    if 0 < v < 4096:
        return ['add %s, %s, #%d' % (rd, rn, v)]
    if -4096 < v < 0:
        return ['sub %s, %s, #%d' % (rd, rn, -v)]
    return mov_imm('x17', v) + ['add %s, %s, x17' % (rd, rn)]


def cmp_imm(rn, v):
    if 0 <= v < 4096:
        return ['cmp %s, #%d' % (rn, v)]
    return mov_imm('x17', v) + ['cmp %s, x17' % rn]


def main():
    f = open(sys.argv[1], 'rb').read()
    name = sys.argv[2]
    n, m, io, caps, d, mods = struct.unpack_from('<QQQQQQ', f, 8)
    code = f[56 + 4 * caps: 56 + 4 * caps + 8 * n]
    ins = [decode(code, i) for i in range(n)]
    ok = [fast(*x, mods) for x in ins]
    # The last instruction, if it falls through, runs and then traps BadPc on itself: vm_step does both, rather than this code
    # running it and vm_step running it again.
    if n and ins[-1][0] not in CONTROL:
        ok[-1] = False
    # Block entries: 0, every jump target, every instruction after a control transfer or a hand-over.
    lead = {0}
    for i, (op, a, b, c, imm) in enumerate(ins):
        if not ok[i]:
            lead.add(i)
            if i + 1 < n:
                lead.add(i + 1)
        elif op in CONTROL:
            if op != 51 and imm < n:
                lead.add(imm)
            if i + 1 < n:
                lead.add(i + 1)
    lead = sorted(lead)
    MSIZE = m
    SLOTS = 32
    slots = []
    const_of, _seen = {}, set()
    for _t, (_op, _a, _b, _c, _imm) in enumerate(ins):
        _w = _a if (_op in (2, 3, 50) or _op in EXT or _op in ALU or _op in CMP or _op in DIV or _op in LOAD) else None
        if _w is None or _w >= 16:
            continue
        _v = sext32(_imm) & ((1 << 64) - 1) if _op == 2 else None
        if _w in _seen and const_of.get(_w) != _v:
            const_of[_w] = None
        elif _w not in _seen:
            const_of[_w] = _v
        _seen.add(_w)
    const_of = {r: v for r, v in const_of.items() if v is not None}
    rets = sorted(x + 1 for x in range(n) if ins[x][0] == 50 and ok[x] and x + 1 < n)   # each one is a block entry

    out = []
    cold = []      # the out-of-line paths: hand-overs on a short fuel or an access out of bounds
    w = out.append

    def hand(pc, refund):
        """A label for: give back refund fuel, then vm_step takes the instruction at pc."""
        lbl = 'Lh%d_%d' % (pc, len(cold))
        body = ['%s:' % lbl]
        if refund:
            body.append('add %s, %s, #%d' % (FUEL, FUEL, refund))
        body += mov_imm('x17', pc) + ['b Lstep']
        cold.append(body)
        return lbl

    def path_of(i):
        """The pcs block i runs through: on through every fall-through and every jmp, to the first other control transfer, or an
        instruction vm_step takes, or a pc already on the path; past a block entry only while the path is shorter than LIMIT.
        Code reached this way is copied, so every pc keeps its own block for jumps and jr to land on."""
        path, t = [], i
        while ok[t] and t not in path and (t == i or t not in lead or (SUPER and len(path) < LIMIT)):
            path.append(t)
            op, imm = ins[t][0], ins[t][4]
            if op == 48 and SUPER and imm < n:
                t = imm
            elif op == 49 and 'trace' in OPT and 'tracecall' not in OPT and imm < n and t + 1 < n and imm != i and imm not in path:
                t += 1          # a side exit when taken; the path runs on through the fall-through
            elif op == 50 and ('trace' in OPT or 'tracecall' in OPT) and 'ret' not in OPT and imm < n and t + 1 < n:
                t = imm         # into the callee, with the return pc in the link register
            elif op in CONTROL:
                return path, None
            else:
                t += 1
        return path, t

    def reads(t):
        op, a, b, c, imm = ins[t]
        if op in (3,) or op in EXT or op in LOAD:
            return {b}
        if op in ALU or op in CMP or op in DIV:
            return {b, c}
        if op in STORE:
            return {a, b}
        return set()

    def writes(t):
        op = ins[t][0]
        return {ins[t][1]} if (op == 2 or op == 3 or op in EXT or op in ALU or op in CMP or op in DIV or op in LOAD) else set()

    def plain(t):
        """Instruction t's operation alone: no charge, no check. The guard on entry has settled both."""
        op, a, b, c, imm = ins[t]
        ra, rb, rc = REG[a] if a < 16 else None, REG[b] if b < 16 else None, REG[c] if c < 16 else None
        if op == 2:
            return mov_imm(ra, sext32(imm))
        if op == 3:
            return ['mov %s, %s' % (ra, rb)]
        if op in EXT:
            return ['mov w%s, w%s' % (ra[1:], rb[1:])] if op == 7 else ['%s %s, w%s' % (EXT[op], ra, rb[1:])]
        if op in ALU:
            return ['%s %s, %s, %s' % (ALU[op], ra, rb, rc)]
        if op in CMP:
            return ['cmp %s, %s' % (rb, rc), 'cset %s, %s' % (ra, CMP[op])]
        if op in LOAD or op in STORE:
            nb, mn, wr = LOAD.get(op) or STORE.get(op)
            off = sext32(imm)
            if off == 0:
                return ['%s %s, [%s, %s]' % (mn, wr + ra[1:], MEM, rb)]
            return add_imm('x16', rb, off) + ['%s %s, [%s, x16]' % (mn, wr + ra[1:], MEM)]
        return []      # jmp: nothing

    # Facts on direct edges: registers with a known value, and pairs x <u y. A block reached only by direct branches whose facts
    # agree has a second copy, Lq, that may leave out a check those facts settle. The jr table, the hand-over's return, and every
    # edge whose facts do not imply the target's go to the checked copy, Lp. The facts assume the memory is at least the file's
    # MSIZE bytes; on entry and after every hand-over the code checks that, and otherwise vm_step runs every instruction.
    def fresh(f):
        return ({}, set(), {}) if f is None else (dict(f[0]), set(f[1]), {})

    def kill(st, r):
        cs, lt, cond = st
        cs.pop(r, None)
        for x in [x for x in lt if r in x]:
            lt.discard(x)
        for k in [k for k, v in cond.items() if k == r or r in v]:
            del cond[k]

    def step_facts(st, t):
        cs, lt, cond = st = (dict(st[0]), set(st[1]), dict(st[2]))
        op, a, b, c, imm = ins[t]
        ws = writes(t) | ({a} if op == 50 else set())
        val = None
        if op == 2:
            val = sext32(imm) & M64
        elif op == 3 and b in cs:
            val = cs[b]
        elif op in ALU and b in cs and c in cs:
            x, y = cs[b], cs[c]
            f = {16: lambda: x + y, 17: lambda: x - y, 18: lambda: x * y, 19: lambda: x & y, 20: lambda: x | y,
                 21: lambda: x ^ y, 22: lambda: x << (y & 63), 23: lambda: x >> (y & 63)}.get(op)
            val = f() & M64 if f else None
        elif op == 50:
            val = t + 1
        for r in ws:
            kill(st, r)
        if val is not None:
            cs[a] = val
        if op == 24 and a not in (b, c):
            cond[a] = (b, c)
        return st

    def in_bounds(st, b, off, nb):
        cs, lt, _ = st
        if off < 0:
            return False
        if b in cs:
            return cs[b] + off + nb <= MSIZE
        return any(x == b and y in cs and cs[y] >= 1 and cs[y] - 1 + off + nb <= MSIZE for x, y in lt)

    def edges(i, entry):
        """The direct edges out of block i's copy entered with the facts entry: (target, facts)."""
        path, nxt = path_of(i)
        if not path:
            return []
        st = fresh(entry)
        out = []
        for t in path[:-1]:
            if ins[t][0] == 49:
                tk = (dict(st[0]), set(st[1]), {})
                if ins[t][1] in st[2]:
                    tk[1].add(st[2][ins[t][1]])
                out.append((ins[t][4], tk))
            st = step_facts(st, t)
        t = path[-1]
        op, a, b, c, imm = ins[t]
        st2 = step_facts(st, t)
        if op == 49 and imm < n and t + 1 < n:
            tk = (dict(st2[0]), set(st2[1]), {})
            if a in st[2]:
                tk[1].add(st[2][a])
            out += [(imm, tk), (t + 1, st2)]
        elif op in (48, 50) and imm < n:
            out.append((imm, st2))
        if nxt is not None:
            out.append((nxt, st2))
        return out

    def meet(f, g):
        if f is None:
            return (g[0], set(g[1]))
        return ({r: v for r, v in f[0].items() if g[0].get(r) == v}, f[1] & g[1])

    def implies(g, f):
        return all(g[0].get(r) == v for r, v in f[0].items()) and f[1] <= g[1]

    def merge_groups(path):
        """Accesses through one base register, with offsets of 0 or more and the base unchanged between them, share one check at
        the first: {position of the first: (E, positions of the group)}, every access of the group lying below base + E."""
        members, open_ = {}, {}
        for q, t in enumerate(path):
            op, a, b, c, imm = ins[t]
            if (op in LOAD or op in STORE) and sext32(imm) >= 0:
                nb = (LOAD.get(op) or STORE.get(op))[0]
                q0 = open_.setdefault(b, q)
                members.setdefault(q0, []).append((q, sext32(imm) + nb))
            for r in writes(t) | ({a} if op == 50 else set()):
                open_.pop(r, None)
        groups = {}
        for q0, ms in members.items():
            e = max(x for _, x in ms)
            if len(ms) >= 2 and e <= 4096:
                groups[q0] = (e, {q for q, _ in ms})
        return groups

    def mem_imm(mn, wr, ra, ptr, off, nb):
        """A load or store at [ptr, #off], if one instruction can address it."""
        if 0 <= off < 4096 * nb and off % nb == 0:
            return ['%s %s, [%s, #%d]' % (mn, wr + ra[1:], ptr, off)]
        if -256 <= off < 256:
            return ['%s %s, [%s, #%d]' % (mn.replace('ldr', 'ldur').replace('str', 'stur'), wr + ra[1:], ptr, off)]
        return None

    def range_step(rng, t, needc, wr):
        """The range [lo, hi] of each register the body has written so far, where one is known. A constant comes from const_of
        only for a register the body does not write, and the guard checks it."""
        rng = dict(rng)
        op, a, b, c, imm = ins[t]
        def val(r):
            if r in rng:
                return rng[r]
            if r not in wr and r in const_of:
                needc.add(r)
                return (const_of[r], const_of[r])
            return None
        new = None
        if op in LOAD:
            new = (0, (1 << (8 * LOAD[op][0])) - 1)
        elif op == 2:
            new = (sext32(imm) & M64,) * 2
        elif op in (19, 22, 23, 16) and val(b) and val(c):
            (l1, h1), (l2, h2) = val(b), val(c)
            if op == 19:
                new = (0, min(h1, h2))
            elif op == 22 and l2 == h2 and l2 < 64 and (h1 << l2) < 1 << 63:
                new = (l1 << l2, h1 << l2)
            elif op == 23 and l2 == h2 and l2 < 64:
                new = (l1 >> l2, h1 >> l2)
            elif op == 16 and h1 + h2 < 1 << 63:
                new = (l1 + l2, h1 + h2)
        for r in writes(t):
            rng.pop(r, None)
        if new is not None and a < 16:
            rng[a] = new
        return rng

    def rounds(h, body, step, accs, cc, ci, cdead, ranged):
        """U trips of the guarded loop as one round, or None: each access through a pointer set once a round, at an immediate offset;
        the induction registers stepped once a round; mul then add as madd when the product is dead; a run of stores of one
        unchanging value over contiguous bytes as vector stores. Each holds only on what the guard has checked, and gives the same
        registers and memory as the U trips one by one."""
        qset = {q for q, *_ in accs}
        def other_reads(r):
            for q, t in enumerate(body):
                if r in reads(t):
                    op = ins[t][0]
                    if r in step and q == step[r][0]:
                        continue
                    if (op in LOAD or op in STORE) and ins[t][2] == r and not (op in STORE and ins[t][1] == r):
                        continue
                    return True
            return r == ci and not cdead
        batch = {r for r in step if not other_reads(r)}
        if ci not in batch:
            return None
        K = {}
        gx = []
        bases = {bb for _, bb, _, _ in accs}
        for r in step:
            if r == ci and r not in bases:
                continue
            k = const_of.get(step[r][1])
            if k is None or r not in batch:
                return None
            K[r] = k
            gx += cmp_imm(REG[step[r][1]], k) + ['b.ne Ls%d' % h]
        # Wide stores: the only access is a store of a value the loop never writes, one width a trip.
        wide = None
        if len(accs) == 1:
            q, bb, off, nb = accs[0]
            t = body[q]
            if ins[t][0] in STORE and ins[t][1] not in {a for x in body for a in writes(x)} and K.get(bb) == nb:
                wide = (q, bb, off, nb)
        # A copy: a load of v and a later store of v, v unchanged between, both one width a trip, through two pointers. The guard
        # checks that the two ranges do not overlap, so moving 16 bytes at a time copies what the trips one by one would.
        copy = None
        if len(accs) == 2 and not ranged:
            (q1, b1, o1, n1), (q2, b2, o2, n2) = accs
            t1, t2 = body[q1], body[q2]
            v = ins[t1][1]
            if ins[t1][0] in LOAD and ins[t2][0] in STORE and ins[t2][1] == v and n1 == n2 and K.get(b1) == n1 and \
                    K.get(b2) == n1 and not any(v in writes(x) for x in body[q1 + 1:q2]) and (b1, o1) != (b2, o2):
                copy = accs
                for x, (q, bb, off, nb) in zip(('x16', 'x17'), accs):
                    gx += add_imm(x, REG[bb], off)
                    if bb in step and step[bb][0] < q:
                        gx.append('add %s, %s, %s' % (x, x, REG[step[bb][1]]))
                lg = n1.bit_length() - 1
                gx += ['lsl x6, x7, #%d' % lg, 'add x30, x16, x6', 'cmp x30, x17', 'b.ls Ld%d' % h, 'add x30, x17, x6',
                       'cmp x30, x16', 'b.hi Ls%d' % h, 'Ld%d:' % h]
        U = (64 // wide[3]) if wide else (64 // copy[0][3]) if copy else UNROLL
        ptrs = {}
        free = ['x6', 'x30'] + ([] if copy else ['x16', 'x17'])
        # an access whose base the body computes goes through a pointer to memory + its offset, set once, as [pointer, base]
        roff = {}
        for q, bb, off, nb in accs:
            if q in ranged and off not in roff:
                if not free:
                    return None
                roff[off] = free.pop()
        pre = []
        for off, pr in sorted(roff.items(), key=lambda kv: kv[1] == 'x17'):   # x17 last: add_imm borrows it
            pre += add_imm(pr, MEM, off) if off else ['mov %s, %s' % (pr, MEM)]
        for q, bb, off, nb in accs:
            if q in ranged:
                continue
            if (bb, off) not in ptrs:
                if not free:
                    return None
                ptrs[(bb, off)] = free.pop(0)
        setup = []
        for (bb, off), pr in sorted(ptrs.items(), key=lambda kv: kv[1] == 'x17'):
            if off == 0:
                setup.append('add %s, %s, %s' % (pr, REG[bb], MEM))
            else:
                setup += add_imm(pr, REG[bb], off) + ['add %s, %s, %s' % (pr, pr, MEM)]
        # madd: mul d, x, y whose only reader is a later add e, e, d (or e, d, e), with x, y and d unchanged between, and d dead after.
        fuse, skip = {}, set()
        for q, t in enumerate(body):
            op, d, x, y, _ = ins[t]
            if op != 18:
                continue
            for q2 in range(q + 1, len(body)):
                t2 = body[q2]
                if d in reads(t2):
                    o2, e, b2, c2, _ = ins[t2]
                    if o2 == 16 and e != d and {b2, c2} == {e, d} and b2 != c2:
                        dead = d == cc
                        for t3 in body[q2 + 1:]:
                            if d in reads(t3):
                                dead = False
                                break
                            if d in writes(t3):
                                dead = True
                                break
                        if dead:
                            fuse[q2] = (e, x, y)
                            skip.add(q)
                    break
                if writes(t2) & {d, x, y}:
                    break
        chunk = []
        for u in range(U):
            for q, t in enumerate(body):
                op, a, b, c, imm = ins[t]
                if q in skip or (any(q == step[r][0] for r in batch)):
                    continue
                if q in fuse:
                    e, x, y = fuse[q]
                    chunk.append('madd %s, %s, %s, %s' % (REG[e], REG[x], REG[y], REG[e]))
                elif q in ranged:
                    nb, mn, wr = LOAD.get(op) or STORE.get(op)
                    chunk.append('%s %s, [%s, %s]' % (mn, wr + REG[a][1:], roff[sext32(imm)], REG[b]))
                elif q in qset:
                    if (wide and q == wide[0]) or copy:
                        continue
                    bb, off = ins[t][2], sext32(imm)
                    nb, mn, wr = LOAD.get(op) or STORE.get(op)
                    o = u * K.get(bb, 0) + (K[bb] if bb in step and step[bb][0] < q else 0)
                    m = mem_imm(mn, wr, REG[a], ptrs[(bb, off)], o, nb)
                    if m is None:
                        return None
                    chunk += m
                else:
                    chunk += plain(t)
        if wide:
            q, bb, off, nb = wide
            arr = {1: '16b', 2: '8h', 4: '4s', 8: '2d'}[nb]
            v = REG[ins[body[q]][1]]
            pr = ptrs[(bb, off)]
            if 'widex' in OPT:
                # no vector registers: the value repeated across a 64-bit register, by a multiply, and pairs of those stored
                mask = {1: 0xff, 2: 0xffff, 4: 0xffffffff, 8: None}[nb]
                rep = {1: 0x0101010101010101, 2: 0x0001000100010001, 4: 0x0000000100000001, 8: 1}[nb]
                pre = (['and x17, %s, #%d' % (v, mask)] if mask else ['mov x17, %s' % v]) + mov_imm('x16', rep) + \
                    ['mul x17, x17, x16']
                chunk = ['stp x17, x17, [%s, #%d]' % (pr, 16 * k) for k in range(4)] + chunk
            else:
                pre = ['dup v0.%s, %s' % (arr, ('w' + v[1:]) if nb < 8 else v)]
                chunk = ['stp q0, q0, [%s]' % pr, 'stp q0, q0, [%s, #32]' % pr] + chunk
        if copy:
            ps, pd = ptrs[(copy[0][1], copy[0][2])], ptrs[(copy[1][1], copy[1][2])]
            mv = []
            for k in range(4):
                mv += ['ldp x16, x17, [%s, #%d]' % (ps, 16 * k), 'stp x16, x17, [%s, #%d]' % (pd, 16 * k)]
            chunk = mv + chunk
        sh = U.bit_length() - 1
        for r in sorted(batch):
            chunk.append('add %s, %s, %s, lsl #%d' % (REG[r], REG[r], REG[step[r][1]], sh))
        return U, pre, setup, chunk, gx

    def counted(h, path):
        """The guarded form of a counted loop at h, or None. The loop is the path from h, ending ltu c, i, n; bnz c back to h, where
        i is written once, by add i, i, s, s and n are never written, and the base of each access is never written or is written once,
        by add b, b, t with t never written. On entry the guard checks that i < n, the trip count T = ceil((n - i) / s) has no wrap,
        the fuel covers T trips, and every access of every trip is in bounds. When it holds, the T trips run with no charge and no
        check, and leave every register, the memory and the fuel as the T trips of the checked block would. When it fails, the checked
        block runs as before."""
        L = len(path)
        if 'loop' not in OPT or L < 3:
            return None
        tl, tc = path[-1], path[-2]
        op, a, b, c, imm = ins[tl]
        if op != 49 or imm != h or tl + 1 >= n:
            return None
        cop, cc, ci, cn, _ = ins[tc]
        if cop != 24 or cc != a or ci == cn:
            return None
        body = path[:-2]
        allowed = lambda t: ins[t][0] in (2, 3, 48) or ins[t][0] in EXT or ins[t][0] in ALU or ins[t][0] in CMP or \
            ins[t][0] in LOAD or ins[t][0] in STORE
        if not all(allowed(t) for t in body):
            return None
        wr = {}
        for q, t in enumerate(body):
            for r in writes(t):
                wr.setdefault(r, []).append(q)
        if len(wr.get(ci, [])) != 1:
            return None
        qi = wr[ci][0]
        iop, ia, ib, isr, _ = ins[body[qi]]
        if iop != 16 or ib != ci or isr == ci or isr in wr or cn in wr:
            return None
        step = {ci: (qi, isr)}
        accs = []
        ranged = {}          # q: (lo, hi) of an access's base that the body computes, from the ranges of what it is made of
        needc = set()        # registers whose value from const_of a range uses: the guard checks each
        rng = {}
        for q, t in enumerate(body):
            o = ins[t][0]
            if o in LOAD or o in STORE:
                bb = ins[t][2]
                if bb in rng and bb in wr and bb not in step and 'range' in OPT:
                    nb = (LOAD.get(o) or STORE.get(o))[0]
                    ranged[q] = rng[bb]
                    accs.append((q, bb, sext32(ins[t][4]), nb))
                    rng = range_step(rng, t, needc, wr)
                    continue
                if bb in wr and bb not in step:
                    if len(wr[bb]) != 1:
                        return None
                    qb = wr[bb][0]
                    bop, _, b1, b2, _ = ins[body[qb]]
                    if bop != 16 or b1 != bb or b2 == bb or b2 in wr:
                        return None
                    step[bb] = (qb, b2)
                nb = (LOAD.get(o) or STORE.get(o))[0]
                accs.append((q, bb, sext32(ins[t][4]), nb))
            rng = range_step(rng, t, needc, wr)
        # c is dead at the head when the body does not read it before it writes it: then only the last trip's compare is kept.
        cdead = True
        for t in body:
            if cc in reads(t):
                cdead = False
                break
            if cc in writes(t):
                break
        I, S, N = REG[ci], REG[isr], REG[cn]
        fail = 'Ls%d' % h
        g = ['cmp %s, %s' % (I, N), 'b.hs ' + fail, 'cbz %s, %s' % (S, fail), 'adds x16, %s, %s' % (N, S), 'b.cs ' + fail,
             'sub x7, %s, %s' % (N, I), 'cmp %s, #1' % S, 'b.eq Lt%d' % h, 'add x7, x7, %s' % S, 'sub x7, x7, #1',
             'udiv x7, x7, %s' % S, 'Lt%d:' % h, 'lsr x16, x7, #32', 'cbnz x16, ' + fail]
        g += mov_imm('x8', sum(opcode_cost(ins[t][0]) for t in path)) + ['mul x8, x7, x8', 'cmp x15, x8', 'b.lo ' + fail]
        for r in sorted(needc):
            g += cmp_imm(REG[r], const_of[r]) + ['b.ne ' + fail]
        for q, bb, off, nb in accs:
            if q in ranged:
                lo, hi = ranged[q]
                if lo + off < 0 or hi + off >= 1 << 32:
                    return None
                g += mov_imm('x16', hi + off) + ['cmp x16, %s' % LIM[nb], 'b.hs ' + fail]
                continue
            g += add_imm('x16', REG[bb], off)
            if bb in step and step[bb][0] < q:
                g.append('add x16, x16, %s' % REG[step[bb][1]])
            g += ['cmp x16, %s' % LIM[nb], 'b.hs ' + fail]
            if bb in step:
                tr = REG[step[bb][1]]
                g += ['lsr x17, %s, #32' % tr, 'cbnz x17, ' + fail, 'sub x17, x7, #1', 'mul x17, x17, %s' % tr,
                      'adds x16, x16, x17', 'b.cs ' + fail, 'cmp x16, %s' % LIM[nb], 'b.hs ' + fail]
        g.append('sub x15, x15, x8')
        trip = []
        for t in body:
            trip += plain(t)
        last = ['cmp %s, %s' % (I, N), 'cset %s, lo' % REG[cc]]
        mid = [] if cdead else last
        rnd = rounds(h, body, step, accs, cc, ci, cdead, ranged)
        if rnd is not None and 'fast' in OPT:
            U, pre, setup, chunk, gx = rnd
            g = g[:-1] + gx + g[-1:] + pre
        else:
            U, setup, chunk = UNROLL, [], (trip + mid) * UNROLL
        sh = U.bit_length() - 1
        # rounds of U trips while more than U are left, then 1 to U trips one by one: the last trip is always a plain one, so a
        # register a round leaves differently (a value a wide copy moved) ends as the last trip leaves it
        g += ['sub x8, x7, #1', 'lsr x8, x8, #%d' % sh, 'sub x7, x7, x8, lsl #%d' % sh, 'cbz x8, Lr%d' % h, 'Lc%d:' % h] + setup + chunk
        g += ['subs x8, x8, #1', 'b.ne Lc%d' % h, 'Lr%d:' % h, 'cbz x7, Le%d' % h, 'Lu%d:' % h] + trip + mid
        g += ['subs x7, x7, #1', 'b.ne Lu%d' % h, 'Le%d:' % h] + ([] if mid else last) + ['b Lp%d' % (tl + 1), fail + ':']
        return g

    def cycle_of(h):
        """A loop through h with exits: [(pc, continues_on)] where continues_on is 'taken', 'fall' or None (not a branch), following
        jmp, of at most LIMIT instructions, every one of them inline. The other side of each branch leaves the loop."""
        def walk(t, cy):
            if len(cy) > LIMIT or t >= n or not ok[t]:
                return None
            if t == h and cy:
                return cy
            if any(x == t for x, _ in cy):
                return None
            op, imm = ins[t][0], ins[t][4]
            if op == 48:
                return walk(imm, cy + [(t, None)]) if imm < n else None
            if op == 49:
                if imm >= n or t + 1 >= n:
                    return None
                return walk(imm, cy + [(t, 'taken')]) or walk(t + 1, cy + [(t, 'fall')])
            if op in CONTROL:
                return None
            return walk(t + 1, cy + [(t, None)])
        return walk(h, [])

    def search(h):
        """The guarded form of a loop with exits at h, or None. One exit bounds the trips: bnz r leaving when r is 0, r going down
        by s once a trip, or ltu c, i, n then bnz c leaving when i >= n, i going up by s. The guard checks that the fuel covers that
        many trips and one more, and that every access of every trip that can run is in bounds; the trips then run with no charge and
        no check, counting themselves in x7, and an exit after p instructions of trip k charges k * L + p, exactly what the checked
        blocks would have."""
        if 'search' not in OPT:
            return None
        cy = cycle_of(h)
        if not cy:
            return None
        pcs = [t for t, _ in cy]
        cost = [opcode_cost(ins[t][0]) for t in pcs]
        L = sum(cost)          # a trip's fuel
        allowed = lambda t: ins[t][0] in (2, 3, 48, 49) or ins[t][0] in EXT or ins[t][0] in ALU or ins[t][0] in CMP or \
            ins[t][0] in LOAD or ins[t][0] in STORE
        if not all(allowed(t) for t in pcs):
            return None
        wr = {}
        for q, t in enumerate(pcs):
            for r in writes(t):
                wr.setdefault(r, []).append(q)
        step = {}            # r: (position, +1 or -1, step register)
        for r, qs in wr.items():
            if len(qs) == 1:
                op, a, b, c, _ = ins[pcs[qs[0]]]
                if op in (16, 17) and b == r and c != r and c not in wr:
                    step[r] = (qs[0], 1 if op == 16 else -1, c)
        # the bounding exit
        bound = None
        for q, (t, cont) in enumerate(cy):
            op, a, b, c, imm = ins[t]
            if op != 49 or cont is None:
                continue
            if cont == 'taken' and a in step and step[a][1] == -1:          # leaves when a is 0, a going down
                bound = ('down', q, a)
                break
            if q and ins[pcs[q - 1]][0] == 24 and ins[pcs[q - 1]][1] == a and cont == 'taken':
                _, _, i_, n_, _ = ins[pcs[q - 1]]
                if i_ in step and step[i_][1] == 1 and n_ not in wr:      # leaves when not i < n, i going up
                    bound = ('up', q, i_, n_)
                    break
        if not bound or len(slots) >= SLOTS:
            return None
        slot = 16 + 8 * len(slots)
        slots.append(h)
        fail = 'Ls%d' % h
        g = ['ldr x16, [sp, #%d]' % slot, 'cmp x16, #64', 'b.hs ' + fail]
        qb = bound[1]
        r = bound[2]
        sq, sd, sr = step[r]
        e = 1 if sq < qb else 0      # the step comes before the test in a trip
        R, S = REG[r], REG[sr]
        g += ['cbz %s, %s' % (S, fail), 'lsr x16, %s, #32' % S, 'cbnz x16, ' + fail]
        if bound[0] == 'down':
            # the test sees r0 - (k + e) s; it leaves at the first k where that is 0: Tmax = r0 / s - e, with r0 a multiple of s
            g += ['mov x7, %s' % R, 'cmp %s, #1' % S, 'b.eq Lv%d' % h, 'udiv x7, %s, %s' % (R, S),
                  'msub x16, x7, %s, %s' % (S, R), 'cbnz x16, ' + fail, 'Lv%d:' % h]
            if e:
                g += ['cbz x7, ' + fail, 'sub x7, x7, #1']
        else:
            N = REG[bound[3]]
            # the test sees i0 + (k + e) s and goes on while it is below n: Tmax = the number of k with that, n + s with no carry
            g += ['adds x16, %s, %s' % (N, S), 'b.cs ' + fail]
            g += (['adds x16, %s, %s' % (R, S), 'b.cs ' + fail] if e else ['mov x16, %s' % R])
            g += ['cmp x16, %s' % N, 'b.hs ' + fail, 'sub x7, %s, x16' % N, 'cmp %s, #1' % S, 'b.eq Lv%d' % h,
                  'add x7, x7, %s' % S, 'sub x7, x7, #1', 'udiv x7, x7, %s' % S, 'Lv%d:' % h]
        g += ['lsr x16, x7, #32', 'cbnz x16, ' + fail, 'cbz x7, ' + fail]
        g += mov_imm('x8', L) + ['add x16, x7, #1', 'mul x16, x16, x8', 'cmp x15, x16', 'b.lo ' + fail]
        # bounds: an access at q runs in trips 0 .. Tmax if it is at or before the test, else 0 .. Tmax - 1
        for q, t in enumerate(pcs):
            op = ins[t][0]
            if not (op in LOAD or op in STORE):
                continue
            nb = (LOAD.get(op) or STORE.get(op))[0]
            bb, off = ins[t][2], sext32(ins[t][4])
            B = REG[bb]
            if bb not in wr:
                g += add_imm('x16', B, off) + ['cmp x16, %s' % LIM[nb], 'b.hs ' + fail]
                continue
            if bb not in step:
                return None
            bq, bd, bs = step[bb]
            eq = 1 if bq < q else 0
            khi = 'x7' if q <= qb else 'x8'
            if q > qb:
                g.append('sub x8, x7, #1')
            T = REG[bs]
            g += ['lsr x16, %s, #32' % T, 'cbnz x16, ' + fail]
            # the base at trip k: b0 + d (k + eq) t. Its two ends, at k = 0 and k = khi, each in bounds, with no wrap between.
            g += ['mov x17, #%d' % eq, 'mul x17, x17, %s' % T, 'add x6, %s, #%d' % (khi, eq), 'mul x6, x6, %s' % T]
            if bd == 1:
                g += ['adds x17, %s, x17' % B, 'b.cs ' + fail, 'adds x6, %s, x6' % B, 'b.cs ' + fail]
            else:
                g += ['subs x17, %s, x17' % B, 'b.lo ' + fail, 'subs x6, %s, x6' % B, 'b.lo ' + fail]
            for x in ('x17', 'x6'):
                if off >= 0:
                    g += ['adds %s, %s, #%d' % (x, x, off) if off < 4096 else 'b ' + fail, 'b.cs ' + fail]
                else:
                    g += ['subs %s, %s, #%d' % (x, x, -off) if -off < 4096 else 'b ' + fail, 'b.lo ' + fail]
                g += ['cmp %s, %s' % (x, LIM[nb]), 'b.hs ' + fail]
            if q > qb:
                g += mov_imm('x8', L)
        # the trips
        g += ['mov x7, #0', 'Ly%d:' % h]
        exits = []
        flags = None
        for q, (t, cont) in enumerate(cy):
            op, a, b, c, imm = ins[t]
            if op == 49:
                xl = 'Lw%d' % len(cold)
                cold.append([])
                tgt = t + 1 if cont == 'taken' else imm
                exits.append(['%s:' % xl, 'mov x16, #%d' % L, 'msub %s, x7, x16, %s' % (FUEL, FUEL),
                              'sub %s, %s, #%d' % (FUEL, FUEL, sum(cost[:q + 1])),
                              'ldr x16, [sp, #%d]' % slot, 'add x17, x16, #1', 'subs x6, x16, #1', 'csel x6, x6, xzr, hs',
                              'cmp x7, #8', 'csel x16, x17, x6, lo', 'str x16, [sp, #%d]' % slot, 'b Lp%d' % tgt])
                if flags and flags[0] == a:
                    inv = {'lo': 'hs', 'eq': 'ne', 'lt': 'ge'}[flags[1]]
                    g.append('b.%s %s' % (inv if cont == 'taken' else flags[1], xl))
                else:
                    g.append('%s %s, %s' % ('cbz' if cont == 'taken' else 'cbnz', REG[a], xl))
                flags = None
                continue
            g += plain(t)
            flags = (a, CMP[op]) if op in CMP else None
        g += ['add x7, x7, #1', 'b Ly%d' % h]
        for x in exits:
            g += x
        g.append(fail + ':')
        return g

    def inside(i, lines):
        """A branch from a block inside a loop with exits to that loop's head goes past the head's guard, to its checked block."""
        return [re.sub(r'\bLp(\d+)\b', lambda mm: ('Ls' if i in cyc.get(int(mm.group(1)), ()) else 'Lp') + mm.group(1), x)
                for x in lines]

    def block(i, facts=None):
        path, nxt = path_of(i)
        fastl = counted(i, path) if path else None
        if fastl:
            body = block_body(i, path, nxt, facts)
            back = ' Lp%d' % i
            return fastl + [x[:-len(back)] + ' Ls%d' % i if x.endswith(back) else x for x in body]
        sl = search(i) if path else None
        if sl:
            return sl + inside(i, block_body(i, path, nxt, facts))
        return inside(i, block_body(i, path, nxt, facts))

    def block_body(i, path, nxt, facts=None):
        if not path:           # an instruction vm_step takes
            return mov_imm('x17', i) + ['b Lstep']
        costs = [opcode_cost(ins[t][0]) for t in path]
        total = sum(costs)
        if 'nofuel' in DROP:
            body = []
        elif SUPER and total < 4096:
            # One subtraction: a borrow means the fuel did not cover the block, and the cold path gives it back.
            body = ['subs %s, %s, #%d' % (FUEL, FUEL, total), 'b.lo %s' % hand(i, total)]
        else:
            body = cmp_imm(FUEL, total) + ['b.lo %s' % hand(i, 0), 'sub %s, %s, #%d' % (FUEL, FUEL, total)]
        flags = None           # (register, condition) when the last instruction emitted was a compare setting that register
        st = fresh(facts)
        side = []
        groups = merge_groups(path) if 'merge' in OPT else {}
        grouped = set()        # the accesses a group check emitted so far covers
        for q, t in enumerate(path):
            if q:
                st = step_facts(st, path[q - 1])
            op, a, b, c, imm = ins[t]
            left = sum(costs[q:])                # the fuel instruction t would see, less what the block charged
            ra, rb, rc = REG[a] if a < 16 else None, REG[b] if b < 16 else None, REG[c] if c < 16 else None
            was, flags = flags, None
            if op == 2:
                body += mov_imm(ra, sext32(imm))
            elif op == 3:
                body.append('mov %s, %s' % (ra, rb))
            elif op in EXT:
                src = 'w' + rb[1:]
                if op == 7:   # a 32-bit move clears the top half
                    body.append('mov w%s, %s' % (ra[1:], src))
                else:
                    body.append('%s %s, %s' % (EXT[op], ra, src))
            elif op in ALU:
                body.append('%s %s, %s, %s' % (ALU[op], ra, rb, rc))
            elif op in CMP:
                body += ['cmp %s, %s' % (rb, rc), 'cset %s, %s' % (ra, CMP[op])]
                flags = (a, CMP[op])
            elif op in DIV:
                body.append('cbz %s, %s' % (rc, hand(t, left)))
                if op in (26, 30):
                    body.append('%s %s, %s, %s' % (DIV[op], ra, rb, rc))
                else:
                    body += ['%s x16, %s, %s' % ('udiv' if op == 27 else 'sdiv', rb, rc), 'msub %s, x16, %s, %s' % (ra, rc, rb)]
            elif op in LOAD or op in STORE:
                nb, mn, wr = LOAD.get(op) or STORE.get(op)
                off = sext32(imm)
                ea = rb if off == 0 else 'x16'
                proved = 'bce' in OPT and in_bounds(st, b, off, nb)
                if q in groups and not proved:
                    # One check for the group's accesses through this base: base + E <= msz. When it fails, vm_step takes the
                    # first of them, and the code goes on from its next pc as before.
                    # Only then do the group's other accesses drop their checks: when bce settles the first access, it settles
                    # no other, and each keeps its own check.
                    e, members = groups[q]
                    grouped |= members
                    if e > 1:
                        body += ['adds x16, %s, #%d' % (rb, e - 1), 'b.cs %s' % hand(t, left), 'cmp x16, %s' % LIM[1]]
                    else:
                        body.append('cmp %s, %s' % (rb, LIM[1]))
                    body.append('b.hs %s' % hand(t, left))
                if off:
                    body += add_imm('x16', rb, off)
                if 'nocheck' not in DROP and not proved and q not in grouped:
                    body += ['cmp %s, %s' % (ea, LIM[nb]), 'b.hs %s' % hand(t, left)]
                body.append('%s %s, [%s, %s]' % (mn, wr + ra[1:], MEM, ea))
            elif op == 48:
                if q + 1 == len(path):
                    body.append('b Lp%d' % imm if imm < n else 'b %s' % hand(t, left))
            elif op == 49 and q + 1 < len(path):
                # A side exit: it gives back the fuel of the instructions after it, which it does not run.
                xl = 'Lx%d' % len(cold)
                cold.append([])
                back = sum(costs[q + 1:])
                side.append(['%s:' % xl, 'add %s, %s, #%d' % (FUEL, FUEL, back), 'b Lp%d' % imm])
                body.append('b.%s %s' % (was[1], xl) if (was and was[0] == a) else 'cbnz %s, %s' % (ra, xl))
            elif op == 50 and q + 1 < len(path):
                body += mov_imm(ra, t + 1)
            elif op == 49:
                if imm < n and t + 1 < n:
                    if SUPER and was and was[0] == a:
                        body += ['b.%s Lp%d' % (was[1], imm), 'b Lp%d' % (t + 1)]   # the flags of the compare just made
                    else:
                        body += ['cbnz %s, Lp%d' % (ra, imm), 'b Lp%d' % (t + 1)]
                else:
                    body.append('b %s' % hand(t, left))
            elif op == 50:
                if imm < n and 'ret' in OPT:
                    # bl pushes the address after it, which is block t + 1's when that block is laid out next.
                    body += mov_imm(ra, t + 1) + ['bl Lp%d' % imm, 'b Lp%d' % (t + 1)]
                elif imm < n:
                    body += mov_imm(ra, t + 1) + ['b Lp%d' % imm]
                else:
                    body.append('b %s' % hand(t, left))
            elif op == 51 and 'ret' in OPT:
                # The jr table's target, by ret: the same jump as br, but predicted by the return stack that each bl pushed.
                body += cmp_imm(ra, n) + ['b.hs %s' % hand(t, left), 'mov x17, %s' % ra, 'adr x16, Ltab',
                                         'ldrsw x6, [x16, x17, lsl #2]', 'add x30, x16, x6', 'ret x30']
            elif op == 51:
                if SUPER and len(rets) <= 4:   # the pcs after the code's jal, by direct branches: well predicted, unlike br
                    for r in rets:
                        body += cmp_imm(ra, r) + ['b.eq Lp%d' % r]
                body += cmp_imm(ra, n) + ['b.hs %s' % hand(t, left), 'mov x17, %s' % ra, 'b Ljump']
        if nxt is not None:
            body.append('b Lp%d' % nxt)   # a block entry: the path stops only before one, or before vm_step's instruction
        for x in side:
            body += x
        return body

    def flush():
        return (['ldr x16, [%s, #32]' % K]
                + ['stp %s, %s, [x16, #%d]' % (REG[q], REG[q + 1], 8 * q) for q in range(0, 16, 2)])

    def reload():
        return (['ldr x16, [%s, #32]' % K]
                + ['ldp %s, %s, [x16, #%d]' % (REG[q], REG[q + 1], 8 * q) for q in range(0, 16, 2)]
                + ['ldr %s, [%s, #8]' % (FUEL, K)])

    sym = '_' + name
    w('.text')
    w('.p2align 4')
    w('.globl %s' % sym)
    w('%s:' % sym)
    w('stp x29, x30, [sp, #-96]!')
    w('mov x29, sp')
    w('stp x19, x20, [sp, #16]')
    w('stp x21, x22, [sp, #32]')
    w('stp x23, x24, [sp, #48]')
    w('stp x25, x26, [sp, #64]')
    w('stp x27, x28, [sp, #80]')
    if 'search' in OPT:
        # SLOTS counters, one a loop with exits, at [sp + 16 + 8j]: how often the loop has left within 8 trips, less how often
        # not. Past 64 the loop runs its checked blocks from then on. They choose code only: both kinds run the machine's steps.
        w('sub sp, sp, #%d' % (8 * SLOTS))
        for j in range(0, SLOTS, 2):
            w('stp xzr, xzr, [sp, #%d]' % (8 * j))
    w('str %s, [sp, #-16]!' % K)
    w('ldr x16, [%s, #16]' % K)
    w('cbnz x16, Lexit')
    out.extend(reload())
    w('ldr x17, [%s]' % K)
    # Back from vm_step, and on entry: the memory and the limits, then the block for the pc in x17.
    w('Lsetup:')
    w('ldr %s, [%s, #40]' % (MEM, K))
    w('ldr x16, [%s, #48]' % K)
    for nb, r in sorted(LIM.items()):
        w('subs %s, x16, #%d' % (r, nb - 1))
        w('csel %s, %s, xzr, hs' % (r, r))
    if 'bce' in OPT:
        out.extend(mov_imm('x6', MSIZE) + ['cmp x16, x6', 'b.lo Lstep'])   # less memory than the file's: vm_step runs it all
    w('Ljump:')     # x17 is a pc inside the code
    w('adr x16, Ltab')
    w('ldrsw x6, [x16, x17, lsl #2]')
    w('add x16, x16, x6')
    w('br x16')
    # vm_step takes the instruction at x17 with the fuel in x15, and the run goes on from where it leaves.
    w('Lstep:')
    out.extend(flush())
    w('str x17, [%s]' % K)
    w('str %s, [%s, #8]' % (FUEL, K))
    w('bl _nf_pk_step')
    w('ldr %s, [sp]' % K)
    w('ldr x16, [%s, #16]' % K)
    w('cbnz x16, Lexit')
    out.extend(reload())
    w('ldr x17, [%s]' % K)
    w('b Lsetup')
    # Every stop is vm_step's, so the state is already in the control block.
    w('Lexit:')
    w('add sp, sp, #16')
    if 'search' in OPT:
        w('add sp, sp, #%d' % (8 * SLOTS))
    w('ldp x19, x20, [sp, #16]')
    w('ldp x21, x22, [sp, #32]')
    w('ldp x23, x24, [sp, #48]')
    w('ldp x25, x26, [sp, #64]')
    w('ldp x27, x28, [sp, #80]')
    w('ldp x29, x30, [sp], #96')
    w('ret')
    w('.p2align 4')
    cyc = {}
    if 'search' in OPT:
        for i in lead:
            c0, s0 = len(cold), list(slots)
            if path_of(i)[0] and not counted(i, path_of(i)[0]) and search(i):
                cyc[i] = {t for t, _ in cycle_of(i)}
            del cold[c0:]
            slots[:] = s0
    F = {}
    if 'bce' in OPT:
        F[0] = ({}, set())
        work = [0]
        while work:
            i = work.pop()
            for tgt, f in edges(i, F[i]):
                g = meet(F.get(tgt), f)
                if tgt not in F or g[0] != F[tgt][0] or g[1] != F[tgt][1]:
                    F[tgt] = g
                    work.append(tgt)
    trivial = {i for i, f in F.items() if not f[0] and not f[1]}

    def relabel(lines, q):
        if q:
            lines = [re.sub(r'\bL(s|t|c|u|r|e|x|d|y|w|v)(\d+)\b', r'LQ\1\2', x) for x in lines]
            # a jr's tests of the return pcs are not edges of the analysis: those go where the jr table does
            return [re.sub(r'\bLp(\d+)\b', lambda mm: ('Lq' if int(mm.group(1)) in F else 'Lp') + mm.group(1), x)
                    for x in lines]
        return [re.sub(r'\bLp(\d+)\b', lambda mm: ('Lq' if int(mm.group(1)) in trivial else 'Lp') + mm.group(1), x) for x in lines]

    for ver, pre in ((None, 'Lp'), ('q', 'Lq')):
        ls = lead if ver is None else [i for i in lead if i in F]
        for q, i in enumerate(ls):
            w('%s%d:' % (pre, i))
            body = relabel(block(i, F[i] if ver else None), ver)
            if q + 1 < len(ls) and body[-1] == 'b %s%d' % (pre, ls[q + 1]):
                body.pop()   # the next block is laid out next
            out.extend('  ' + s for s in body)
    for c in cold:
        out.extend(c)
    # A pc that is no block's entry, a jr to the middle of a block, goes to vm_step with x17 already its pc.
    w('.p2align 2')
    w('Ltab:')
    ls = set(lead)
    for i in range(n):
        w('.long %s - Ltab' % (('Lq%d' if i in trivial else 'Lp%d') % i if i in ls else 'Lstep'))
    print('\n'.join(out))


if __name__ == '__main__':
    main()
