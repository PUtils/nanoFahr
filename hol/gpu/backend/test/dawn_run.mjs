// Runs dispatches through Dawn and Tint, Chrome's WebGPU and WGSL compiler, in Node (the `webgpu` package), on the same protocol as
// wgpu_run.py and metal_run: jobs on stdin, one per line,
//   wgsl-path gs ngroups nbufs reps then each buffer as: len w0 w1 ..., then the info words as: len w0 w1 ...
// and per job one line of every buffer's words (hex, buffers ended by |), then "time <seconds per dispatch>".
// DAWN_FALLBACK=1 asks for the fallback adapter (a CPU device such as lavapipe or SwiftShader); DAWN_FLAGS, space-separated, are
// passed to Dawn's create(). The adapter is printed to stderr. Test code only.
import { createRequire } from 'node:module';
import { createInterface } from 'node:readline';
import { readFileSync } from 'node:fs';
const require = createRequire(import.meta.url);
const { create, globals } = require('webgpu');
Object.assign(globalThis, globals);

const gpu = create((process.env.DAWN_FLAGS || '').split(' ').filter(Boolean));
let adapter = await gpu.requestAdapter({ forceFallbackAdapter: process.env.DAWN_FALLBACK === '1' });
if (!adapter && process.env.DAWN_FALLBACK === '1') adapter = await gpu.requestAdapter();   // a CPU device Dawn lists as an ordinary one
if (!adapter) { console.error('no adapter'); process.exit(1); }
const ai = adapter.info;
console.error('adapter: ' + [ai.vendor, ai.architecture, ai.device, ai.description].filter(Boolean).join(' / '));
const dev = await adapter.requestDevice({ requiredLimits: {
  maxComputeInvocationsPerWorkgroup: adapter.limits.maxComputeInvocationsPerWorkgroup,
  maxComputeWorkgroupSizeX: adapter.limits.maxComputeWorkgroupSizeX,
  maxComputeWorkgroupStorageSize: adapter.limits.maxComputeWorkgroupStorageSize,
  maxStorageBufferBindingSize: adapter.limits.maxStorageBufferBindingSize,
  maxBufferSize: adapter.limits.maxBufferSize,
  maxStorageBuffersPerShaderStage: adapter.limits.maxStorageBuffersPerShaderStage,
} });
dev.addEventListener('uncapturederror', (e) => { console.error('uncaptured: ' + e.error.message); });
const L = dev.limits;
const cache = new Map();

async function pipeline(path, gs, nb) {
  const key = path + ' ' + gs;
  if (cache.has(key)) return cache.get(key);
  const code = readFileSync(path, 'utf8');
  dev.pushErrorScope('validation');
  const module = dev.createShaderModule({ code });
  const entries = [];
  for (let i = 0; i <= nb; i++)
    entries.push({ binding: i, visibility: GPUShaderStage.COMPUTE, buffer: { type: i < nb ? 'storage' : 'read-only-storage' } });
  const layout = dev.createBindGroupLayout({ entries });
  const compute = { module, entryPoint: 'main' };
  if (code.includes('override wgs')) compute.constants = { wgs: gs };
  let pl = null, error = null;
  try {
    pl = await dev.createComputePipelineAsync({ layout: dev.createPipelineLayout({ bindGroupLayouts: [layout] }), compute });
  } catch (e) { error = String(e.message || e); }
  const v = await dev.popErrorScope();
  if (v) error = v.message;
  const r = error ? { error } : { pl, layout };
  cache.set(key, r);
  return r;
}

const write = (s) => new Promise((res) => process.stdout.write(s, res));
const rl = createInterface({ input: process.stdin });
for await (const line of rl) {
  const f = line.trim().split(/\s+/);
  if (!f[0]) continue;
  const path = f[0], gs = +f[1], ng = +f[2], nb = +f[3], reps = Math.max(+f[4], 1);
  let k = 5;
  const words = [];
  for (let i = 0; i <= nb; i++) {
    const n = +f[k++];
    words.push(Uint32Array.from(f.slice(k, k + n), (x) => parseInt(x, 16)));
    k += n;
  }
  if (gs > L.maxComputeInvocationsPerWorkgroup || gs > L.maxComputeWorkgroupSizeX || ng > L.maxComputeWorkgroupsPerDimension ||
      words.some((w) => 4 * w.length > L.maxStorageBufferBindingSize)) {
    await write("refused: past the device's limits\ntime 0\n");
    continue;
  }
  const p = await pipeline(path, gs, nb);
  if (p.error) { await write('refused: ' + p.error.split('\n')[0] + '\ntime 0\n'); continue; }
  const bufs = words.map((w) => {
    const b = dev.createBuffer({ size: 4 * Math.max(w.length, 1), usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST });
    dev.queue.writeBuffer(b, 0, w.length ? w : new Uint32Array(1));
    return b;
  });
  const bg = dev.createBindGroup({ layout: p.layout, entries: bufs.map((b, i) => ({ binding: i, resource: { buffer: b } })) });
  let total = 0;
  for (let r = 0; r < reps; r++) {
    if (r) for (let i = 0; i < nb; i++) dev.queue.writeBuffer(bufs[i], 0, words[i].length ? words[i] : new Uint32Array(1));
    const enc = dev.createCommandEncoder();
    const pass = enc.beginComputePass();
    pass.setPipeline(p.pl);
    pass.setBindGroup(0, bg);
    pass.dispatchWorkgroups(ng, 1, 1);
    pass.end();
    const t0 = process.hrtime.bigint();
    dev.queue.submit([enc.finish()]);
    await dev.queue.onSubmittedWorkDone();
    total += Number(process.hrtime.bigint() - t0) / 1e9;
  }
  const out = [];
  for (let i = 0; i < nb; i++) {
    const rd = dev.createBuffer({ size: bufs[i].size, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST });
    const enc = dev.createCommandEncoder();
    enc.copyBufferToBuffer(bufs[i], 0, rd, 0, bufs[i].size);
    dev.queue.submit([enc.finish()]);
    await rd.mapAsync(GPUMapMode.READ);
    const got = new Uint32Array(rd.getMappedRange().slice(0));
    rd.unmap(); rd.destroy();
    for (let j = 0; j < words[i].length; j++) out.push(got[j].toString(16));
    out.push('|');
  }
  for (const b of bufs) b.destroy();
  await write(out.join(' ') + '\ntime ' + total / reps + '\n');
}
await write('');   // drained: process.exit would drop what a pipe has not yet taken
process.exit(0);
