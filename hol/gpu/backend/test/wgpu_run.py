#!/usr/bin/env python3
"""Runs dispatches through wgpu (wgpu-py, wgpu-native), the same protocol as metal_run: jobs on stdin, one per line,
  wgsl-path gs ngroups nbufs reps then each buffer as: len w0 w1 ..., then the info words as: len w0 w1 ...
and per job one line of every buffer's words (hex, buffers ended by |), then "time <seconds per dispatch>". Test code only."""
import sys
import time

import wgpu

dev = wgpu.gpu.request_adapter_sync(power_preference='high-performance').request_device_sync()
cache = {}
S = wgpu.BufferUsage


def pipeline(path, gs, nb):
    key = (path, gs)
    if key not in cache:
        code = open(path).read()
        mod = dev.create_shader_module(code=code)
        entries = [{'binding': i, 'visibility': wgpu.ShaderStage.COMPUTE,
                    'buffer': {'type': wgpu.BufferBindingType.storage if i < nb else wgpu.BufferBindingType.read_only_storage}}
                   for i in range(nb + 1)]
        bgl = dev.create_bind_group_layout(entries=entries)
        pl = dev.create_compute_pipeline(layout=dev.create_pipeline_layout(bind_group_layouts=[bgl]),
                                         compute={'module': mod, 'entry_point': 'main', 'constants': {'wgs': gs} if 'override wgs' in code else {}})
        cache[key] = (pl, bgl)
    return cache[key]


for line in sys.stdin:
    f = line.split()
    if not f: continue
    path, gs, ng, nb, reps = f[0], int(f[1]), int(f[2]), int(f[3]), int(f[4])
    f = f[5:]
    words = []
    for _ in range(nb + 1):
        n = int(f[0])
        words.append([int(x, 16) for x in f[1:1 + n]])
        f = f[1 + n:]
    pl, bgl = pipeline(path, gs, nb)
    data = [memoryview(bytearray(4 * max(len(w), 1))).cast('I') for w in words]
    for d, w in zip(data, words):
        for i, x in enumerate(w): d[i] = x
    bufs = [dev.create_buffer_with_data(data=d, usage=S.STORAGE | S.COPY_SRC | S.COPY_DST) for d in data]
    bg = dev.create_bind_group(layout=bgl, entries=[{'binding': i, 'resource': {'buffer': b}} for i, b in enumerate(bufs)])
    total = 0.0
    for r in range(reps):
        if r: [dev.queue.write_buffer(bufs[i], 0, data[i]) for i in range(nb)]
        enc = dev.create_command_encoder()
        p = enc.begin_compute_pass()
        p.set_pipeline(pl)
        p.set_bind_group(0, bg)
        p.dispatch_workgroups(ng, 1, 1)
        p.end()
        t0 = time.perf_counter()
        dev.queue.submit([enc.finish()])
        dev.queue.on_submitted_work_done_sync()
        total += time.perf_counter() - t0
    out = []
    for i in range(nb):
        got = dev.queue.read_buffer(bufs[i]).cast('I')
        out += ['%x' % got[j] for j in range(len(words[i]))] + ['|']
    print(' '.join(out))
    print('time %g' % (total / max(reps, 1)))
    sys.stdout.flush()
