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
            elif op in CONTROL:
                return path, None
            else:
                t += 1
        return path, t

    def block(i):
        path, nxt = path_of(i)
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
        for q, t in enumerate(path):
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
                if off:
                    body += add_imm('x16', rb, off)
                if 'nocheck' not in DROP:
                    body += ['cmp %s, %s' % (ea, LIM[nb]), 'b.hs %s' % hand(t, left)]
                body.append('%s %s, [%s, %s]' % (mn, wr + ra[1:], MEM, ea))
            elif op == 48:
                if q + 1 == len(path):
                    body.append('b Lp%d' % imm if imm < n else 'b %s' % hand(t, left))
            elif op == 49:
                if imm < n and t + 1 < n:
                    if SUPER and was and was[0] == a:
                        body += ['b.%s Lp%d' % (was[1], imm), 'b Lp%d' % (t + 1)]   # the flags of the compare just made
                    else:
                        body += ['cbnz %s, Lp%d' % (ra, imm), 'b Lp%d' % (t + 1)]
                else:
                    body.append('b %s' % hand(t, left))
            elif op == 50:
                if imm < n:
                    body += mov_imm(ra, t + 1) + ['b Lp%d' % imm]
                else:
                    body.append('b %s' % hand(t, left))
            elif op == 51:
                if SUPER and len(rets) <= 4:   # the pcs after the code's jal, by direct branches: well predicted, unlike br
                    for r in rets:
                        body += cmp_imm(ra, r) + ['b.eq Lp%d' % r]
                body += cmp_imm(ra, n) + ['b.hs %s' % hand(t, left), 'mov x17, %s' % ra, 'b Ljump']
        if nxt is not None:
            body.append('b Lp%d' % nxt)   # a block entry: the path stops only before one, or before vm_step's instruction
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
    w('ldp x19, x20, [sp, #16]')
    w('ldp x21, x22, [sp, #32]')
    w('ldp x23, x24, [sp, #48]')
    w('ldp x25, x26, [sp, #64]')
    w('ldp x27, x28, [sp, #80]')
    w('ldp x29, x30, [sp], #96')
    w('ret')
    w('.p2align 4')
    for q, i in enumerate(lead):
        w('Lp%d:' % i)
        body = block(i)
        if q + 1 < len(lead) and body[-1] == 'b Lp%d' % lead[q + 1]:
            body.pop()   # the next block is laid out next
        out.extend('  ' + s for s in body)
    for c in cold:
        out.extend(c)
    # A pc that is no block's entry, a jr to the middle of a block, goes to vm_step with x17 already its pc.
    w('.p2align 2')
    w('Ltab:')
    ls = set(lead)
    for i in range(n):
        w('.long %s - Ltab' % ('Lp%d' % i if i in ls else 'Lstep'))
    print('\n'.join(out))


if __name__ == '__main__':
    main()
