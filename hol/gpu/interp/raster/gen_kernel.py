#!/usr/bin/env python3
"""gen_kernel.py FAHRDRAW OUT.c: fahrdraw's raster kernel as C, for fgraster.c. The words are kernel/raster.fgk's, which must be what
fahrdraw's generator (tools/fdtools/kernel.py) writes; with them, the loader's room and the arena's size for one dispatch of 64-thread
workgroups, worked out as the interpreter's harness works them out (test/checkload.py, fahrdraw's tools/fdtools/interp.py). Build
step only."""
import os
import struct
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FD = os.path.abspath(sys.argv[1])
sys.path[:0] = [os.path.join(FD, 'tools'), os.path.join(HERE, '..', 'test')]
from fdtools import kernel                  # noqa: E402
from check import regs_of, sdepth          # noqa: E402
from checkload import scells               # noqa: E402

GS = 64
body = kernel.raster()
words = kernel.words(body)
raw = open(os.path.join(FD, 'kernel', 'raster.fgk'), 'rb').read()
shipped = list(struct.unpack('<%dI' % (len(raw) // 4), raw))
if words != shipped:
    sys.exit('kernel/raster.fgk is not what fahrdraw\'s generator writes')
nr = max(regs_of(body, set()) | {-1}) + 1
cap = 8 + scells(body)
asz = GS * nr + GS * sdepth(body) * 5 + GS
with open(sys.argv[2], 'w') as f:
    f.write('/* Written by gen_kernel.py from fahrdraw\'s kernel/raster.fgk. */\n#include <stddef.h>\n#include <stdint.h>\n\n')
    f.write('const size_t fgr_kernel_n = %d;\nconst size_t fgr_cap = %d;\nconst size_t fgr_asz = %d;\n' % (len(words), cap, asz))
    f.write('const uint32_t fgr_kernel_words[] = {\n')
    for i in range(0, len(words), 8):
        f.write('    ' + ', '.join('0x%x' % w for w in words[i:i + 8]) + ',\n')
    f.write('};\n')
