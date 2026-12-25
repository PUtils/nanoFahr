#!/usr/bin/env python3
"""unpack.py SUITE.json DIR: write each case's WGSL to DIR/k<i>.wgsl, as check_gpu.py --code reads them, so the HOL-printed WGSL
in a suite file runs through any runner, not only the page. Test code only."""
import json
import os
import sys

os.makedirs(sys.argv[2], exist_ok=True)
for i, c in enumerate(json.load(open(sys.argv[1]))):
    open(os.path.join(sys.argv[2], 'k%d.wgsl' % i), 'w').write(c['code'])
