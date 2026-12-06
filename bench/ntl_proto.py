#!/usr/bin/env python3
"""A prototype of the translator's first backend shape, for measuring only: nothing here is proved, and nothing ships from it.

Reads a .nfb file and writes a Pancake function tr_run(k) over vm.pnk's control block at k, as vm_fast does: the registers in locals,
one fuel charge per block, a binary tree on the pc to find the block, and every instruction it does not translate handed to vm_step
with the state written back first. A block ends at a branch, a jump, an instruction it does not translate, or an instruction a jump can
reach. When the fuel does not cover a whole block, or an access is out of bounds, the block hands over to vm_step at the instruction
concerned, with the fuel that instruction would see, so the run stops where the machine stops.

Usage: ntl_proto.py file.nfb [name] > tr.pnk, which exports nf_pk_tr, or nf_pk_tr_name and tr_run_name when a name is given."""
import struct
import sys

ALU = {16: '+', 17: '-', 18: '*', 19: '&', 20: '|', 21: '^'}   # Pancake's own operators, same meaning on words
CMP = {24: '<+', 25: '==', 28: '<'}                            # ltu, eq, slt: 1 or 0
LOAD = {32: 1, 33: 8, 36: 2, 37: 4}
STORE = {34: 1, 35: 8, 38: 2, 39: 4}


def decode(code, i):
    op, a, b, c = code[8 * i], code[8 * i + 1], code[8 * i + 2], code[8 * i + 3]
    imm = struct.unpack_from('<I', code, 8 * i + 4)[0]
    return op, a, b, c, imm


def sext32(imm):
    return imm - (1 << 32) if imm & 0x80000000 else imm


def fast(op, a, b, c, imm):
    """The instructions translated inline, when their fields are well formed; everything else goes to vm_step."""
    r3 = a < 16 and b < 16 and c < 16 and imm == 0
    r2 = a < 16 and b < 16 and c == 0
    if op == 2:
        return a < 16 and b == 0 and c == 0
    if op == 3:
        return r2 and imm == 0
    if op in ALU or op in CMP:
        return r3
    if op in LOAD or op in STORE:
        return r2
    if op == 48:
        return a == 0 and b == 0 and c == 0
    if op in (49, 50):
        return a < 16 and b == 0 and c == 0
    if op == 51:
        return a < 16 and b == 0 and c == 0 and imm == 0
    return False


def word(v):
    v &= (1 << 64) - 1
    return str(v)


def load_bytes(dst, addr, n):
    parts = ['(ld8 (%s + %d))' % (addr, j) if j else '(ld8 %s)' % addr for j in range(n)]
    e = parts[0]
    for j in range(1, n):
        e = '%s | (%s << %d)' % (e, parts[j], 8 * j)
    return '%s = %s;' % (dst, e)


def store_bytes(addr, src, n):
    return ' '.join('st8 (%s + %d), (%s >> %d);' % (addr, j, src, 8 * j) if j else 'st8 %s, %s;' % (addr, src) for j in range(n))


def main():
    f = open(sys.argv[1], 'rb').read()
    n, m, io, caps, d, mods = struct.unpack_from('<QQQQQQ', f, 8)
    code = f[56 + 4 * caps: 56 + 4 * caps + 8 * n]
    ins = [decode(code, i) for i in range(n)]
    # Block entries: 0, every jump target, every instruction after a control transfer or a hand-over.
    lead = {0}
    for i, (op, a, b, c, imm) in enumerate(ins):
        if not fast(op, a, b, c, imm):
            lead.add(i)
            if i + 1 < n:
                lead.add(i + 1)
        elif op in (48, 49, 50, 51):
            if op != 51 and imm < n:
                lead.add(imm)
            if i + 1 < n:
                lead.add(i + 1)
    lead = sorted(lead)
    out = []
    w = out.append
    regs = ['r%d' % j for j in range(16)]

    def flush(pc, fuel_expr):
        return ' '.join('st (r + %d), %s;' % (8 * j, regs[j]) for j in range(16)) + ' st k, %d; st (k + 8), %s;' % (pc, fuel_expr)

    def hand_over(pc, fuel_expr):
        # Write the state back, let vm_step take the instruction at pc, and continue from what it leaves.
        return ('%s var 1 z = vm_step(k); %s pc = lds 1 k; fuel = lds 1 (k + 8); if (lds 1 (k + 16) != 0) { go = 0; } continue;'
                % (flush(pc, fuel_expr), ' '.join('%s = lds 1 (r + %d);' % (regs[j], 8 * j) for j in range(16))))

    def block(i):
        """The body of the block at i: as many instructions as run straight on."""
        j = i
        body = []
        while True:
            op, a, b, c, imm = ins[j]
            if not fast(op, a, b, c, imm):
                break
            j += 1
            if op in (48, 49, 50, 51) or j >= n or j in lead:
                break
        cnt = j - i
        if cnt == 0:   # an instruction vm_step takes
            return [hand_over(i, 'fuel')]
        body.append('if (fuel <+ %d) { %s }' % (cnt, hand_over(i, 'fuel')))
        body.append('fuel = fuel - %d;' % cnt)
        for t in range(i, j):
            op, a, b, c, imm = ins[t]
            left = 'fuel + %d' % (j - t)   # the fuel instruction t would see
            if op == 2:
                body.append('%s = %s;' % (regs[a], word(sext32(imm))))
            elif op == 3:
                body.append('%s = %s;' % (regs[a], regs[b]))
            elif op in ALU:
                body.append('%s = %s %s %s;' % (regs[a], regs[b], ALU[op], regs[c]))
            elif op in CMP:
                body.append('if (%s %s %s) { %s = 1; } else { %s = 0; }' % (regs[b], CMP[op], regs[c], regs[a], regs[a]))
            elif op in LOAD or op in STORE:
                nb = LOAD.get(op) or STORE.get(op)
                off = word(sext32(imm))
                body.append('ea = %s + %s;' % (regs[b], off))
                body.append('if ((ea >+ msz) || (%d >+ (msz - ea))) { %s }' % (nb, hand_over(t, left)))
                if op in LOAD:
                    body.append(load_bytes(regs[a], '(m + ea)', nb))
                else:
                    body.append(store_bytes('(m + ea)', regs[a], nb))
            elif op == 48:
                body.append('pc = %d; continue;' % imm if imm < n else hand_over(t, left))
            elif op == 49:
                tgt = imm if imm < n else None
                nxt = t + 1 if t + 1 < n else None
                if tgt is None or nxt is None:
                    body.append(hand_over(t, left))
                else:
                    body.append('if (%s != 0) { pc = %d; } else { pc = %d; } continue;' % (regs[a], tgt, nxt))
            elif op == 50:
                if imm < n:
                    body.append('%s = %d; pc = %d; continue;' % (regs[a], t + 1, imm))
                else:
                    body.append(hand_over(t, left))
            elif op == 51:
                body.append('if (%s <+ %d) { pc = %s; continue; } %s' % (regs[a], n, regs[a], hand_over(t, left)))
        if ins[j - 1][0] not in (48, 49, 50, 51):
            # Falling off the end of the code: the last instruction has run and been charged, and the machine stops with BadPc on it.
            # Handing it to vm_step instead would run it a second time. The loop's exit writes the state back.
            body.append('pc = %d; continue;' % j if j < n else 'pc = %d; st (k + 16), 2; go = 0; continue;' % (j - 1))
        return body

    def tree(ls, depth):
        ind = '  ' * depth
        if len(ls) == 1:
            i = ls[0]
            return ['%sif (pc == %d) {' % (ind, i)] + [ind + '  ' + s for s in block(i)] + ['%s}' % ind]
        mid = len(ls) // 2
        return (['%sif (pc <+ %d) {' % (ind, ls[mid])] + tree(ls[:mid], depth + 1) + ['%s} else {' % ind]
                + tree(ls[mid:], depth + 1) + ['%s}' % ind])

    sfx = '_' + sys.argv[2] if len(sys.argv) > 2 else ''
    w('fun tr_run%s(1 k) {' % sfx)
    w('  var r = lds 1 (k + 32); var m = lds 1 (k + 40); var msz = lds 1 (k + 48);')
    w('  var pc = lds 1 k; var fuel = lds 1 (k + 8); var ea = 0; var go = 1;')
    for j in range(16):
        w('  var %s = lds 1 (r + %d);' % (regs[j], 8 * j))
    w('  if (lds 1 (k + 16) != 0) { go = 0; }')
    w('  while (go == 1) {')
    out.extend('    ' + s for s in tree(lead, 0))
    # A pc that is no block's entry: a jr to the middle of a block, or outside the code.
    w('    ' + hand_over_any())
    w('  }')
    w('  ' + flush_any())
    w('  return 0;')
    w('}')
    w('export fun nf_pk_tr%s(1 k) { var 1 z = tr_run%s(k); return 0; }' % (sfx, sfx))
    print('\n'.join(out))


def hand_over_any():
    regs = ['r%d' % j for j in range(16)]
    return ('%s st k, pc; st (k + 8), fuel; var 1 z = vm_step(k); %s pc = lds 1 k; fuel = lds 1 (k + 8); '
            'if (lds 1 (k + 16) != 0) { go = 0; }'
            % (' '.join('st (r + %d), %s;' % (8 * j, regs[j]) for j in range(16)),
               ' '.join('%s = lds 1 (r + %d);' % (regs[j], 8 * j) for j in range(16))))


def flush_any():
    regs = ['r%d' % j for j in range(16)]
    return ' '.join('st (r + %d), %s;' % (8 * j, regs[j]) for j in range(16)) + ' st k, pc; st (k + 8), fuel;'


if __name__ == '__main__':
    main()
