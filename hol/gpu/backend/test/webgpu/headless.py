#!/usr/bin/env python3
"""headless.py DIR [--expect TEXT] [chrome flags...]: serve DIR (the page and its suite files) on localhost, run the page in headless Chrome, which
brings Dawn and Tint, print its GPU line and each set's counts, and exit 1 unless every kernel gave the expected words (and, with
--expect, the GPU line names TEXT, case ignored). Needs
Playwright (pip install playwright) and Chrome. Test code only."""
import functools
import http.server
import json
import sys
import threading

from playwright.sync_api import sync_playwright

d, flags, expect = sys.argv[1], sys.argv[2:], None
if flags[:1] == ['--expect']: expect, flags = flags[1].lower(), flags[2:]
srv = http.server.ThreadingHTTPServer(('127.0.0.1', 0), functools.partial(http.server.SimpleHTTPRequestHandler, directory=d))
threading.Thread(target=srv.serve_forever, daemon=True).start()
with sync_playwright() as p:
    b = p.chromium.launch(channel='chrome', headless=True, args=['--enable-unsafe-webgpu'] + flags)
    pg = b.new_page()
    pg.on('console', lambda m: print('console:', m.text))
    pg.goto('http://127.0.0.1:%d/index.html' % srv.server_address[1])
    pg.click('#start')
    pg.wait_for_function('window.fahrgpuReport || document.querySelector("#gpu .bad") || /stopped/.test(document.querySelector("#detail").textContent)',
                         timeout=3_600_000, polling=1000)
    gpu = pg.inner_text('#gpu')
    print(gpu)
    if expect and expect not in gpu.lower():
        print('not the adapter asked for: %s' % expect)
        sys.exit(1)
    rep = pg.evaluate('window.fahrgpuReport || null')
    if not rep:
        print(pg.inner_text('#detail'))
        sys.exit(1)
    bad = 0
    for s in rep['sets']:
        print('%s: %d kernels, %d equal, %d differ, %d refused' % (s['name'], s['kernels'], s['equal'], len(s['differ']), len(s['refused'])))
        for x in s['differ'][:3] + s['refused'][:3]: print('  ', json.dumps(x))
        bad += s['kernels'] - s['equal']
    if rep.get('deviceLost'): print('device lost:', rep['deviceLost']); bad += 1
    b.close()
sys.exit(1 if bad else 0)
