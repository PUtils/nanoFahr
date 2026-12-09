// Runs the suite files (made by check_gpu.py --suite from the HOL-printed WGSL) on this browser's WebGPU device and compares each
// buffer word for word with the expected values. One case: { code, gs, ngroups, bufs: [[u32]], info: [u32], want: [[u32]] }.
// The bound buffers are storage at bindings 0..n-1, the info words read-only storage at binding n, as test/wgpu_run.py binds them.
'use strict';

const SETS = [
  { name: 'Integer kernels', file: 'int.json' },
  { name: 'Float operations', file: 'ops.json' },
  { name: 'Kernels with floats', file: 'fl.json' },
];
const VERSION = 1;
const $ = (id) => document.getElementById(id);

function row(set) {
  const tr = document.createElement('tr');
  tr.innerHTML = '<td></td><td></td><td>0</td><td class="ok">0</td><td class="bad">0</td><td class="bad">0</td>';
  tr.cells[0].textContent = set.name;
  $('sets').tBodies[0].appendChild(tr);
  return tr;
}

function hex(w) { return '0x' + (w >>> 0).toString(16); }

async function pipelineFor(dev, cache, c) {
  const key = c.code + '\u0000' + c.gs + '\u0000' + c.bufs.length;
  if (cache.has(key)) return cache.get(key);
  dev.pushErrorScope('validation');
  const module = dev.createShaderModule({ code: c.code });
  const nb = c.bufs.length;
  const entries = [];
  for (let i = 0; i <= nb; i++)
    entries.push({ binding: i, visibility: GPUShaderStage.COMPUTE, buffer: { type: i < nb ? 'storage' : 'read-only-storage' } });
  const layout = dev.createBindGroupLayout({ entries });
  const compute = { module, entryPoint: 'main' };
  if (c.code.includes('override wgs')) compute.constants = { wgs: c.gs };
  let pipeline = null, error = null;
  try {
    pipeline = await dev.createComputePipelineAsync({ layout: dev.createPipelineLayout({ bindGroupLayouts: [layout] }), compute });
  } catch (e) { error = String(e.message || e); }
  const v = await dev.popErrorScope();
  if (v) error = v.message;
  const info = await module.getCompilationInfo();
  for (const m of info.messages) if (m.type === 'error') error = error || m.message;
  const r = error ? { error } : { pipeline, layout };
  cache.set(key, r);
  return r;
}

async function runCase(dev, cache, c) {
  const p = await pipelineFor(dev, cache, c);
  if (p.error) return { refused: p.error };
  const words = c.bufs.concat([c.info]);
  const bufs = [], reads = [];
  for (const w of words) {
    const size = 4 * Math.max(w.length, 1);
    const b = dev.createBuffer({ size, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST });
    dev.queue.writeBuffer(b, 0, new Uint32Array(w.length ? w : [0]));
    bufs.push(b);
  }
  const bg = dev.createBindGroup({ layout: p.layout, entries: bufs.map((b, i) => ({ binding: i, resource: { buffer: b } })) });
  const enc = dev.createCommandEncoder();
  const pass = enc.beginComputePass();
  pass.setPipeline(p.pipeline);
  pass.setBindGroup(0, bg);
  pass.dispatchWorkgroups(c.ngroups, 1, 1);
  pass.end();
  for (let i = 0; i < c.bufs.length; i++) {
    const r = dev.createBuffer({ size: bufs[i].size, usage: GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST });
    enc.copyBufferToBuffer(bufs[i], 0, r, 0, bufs[i].size);
    reads.push(r);
  }
  dev.queue.submit([enc.finish()]);
  const got = [];
  for (const r of reads) {
    await r.mapAsync(GPUMapMode.READ);
    got.push(Array.from(new Uint32Array(r.getMappedRange().slice(0))));
    r.unmap(); r.destroy();
  }
  for (const b of bufs) b.destroy();
  for (let i = 0; i < c.want.length; i++)
    for (let j = 0; j < c.want[i].length; j++)
      if (got[i][j] !== c.want[i][j] >>> 0) return { differ: { buffer: i, word: j, got: hex(got[i][j]), want: hex(c.want[i][j]) } };
  return {};
}

function browserName() {
  const b = navigator.userAgentData && navigator.userAgentData.brands;
  if (b) return b.filter((x) => !/Not.?A.?Brand/i.test(x.brand)).map((x) => x.brand + ' ' + x.version).join(', ');
  return navigator.userAgent;
}

async function main() {
  $('start').disabled = true;
  if (!navigator.gpu) { $('gpu').innerHTML = '<p class="bad">This browser has no WebGPU, so there is nothing to test.</p>'; return; }
  const adapter = await navigator.gpu.requestAdapter({ powerPreference: 'high-performance' });
  if (!adapter) { $('gpu').innerHTML = '<p class="bad">WebGPU gave no GPU adapter.</p>'; return; }
  const ai = adapter.info || {};
  const gpu = { vendor: ai.vendor || '', architecture: ai.architecture || '', device: ai.device || '', description: ai.description || '',
                fallback: !!(ai.isFallbackAdapter || adapter.isFallbackAdapter) };
  $('gpu').textContent = 'GPU: ' + [gpu.vendor, gpu.architecture, gpu.device, gpu.description].filter(Boolean).join(' / ') +
                         (gpu.fallback ? ' (a software fallback adapter)' : '');
  const dev = await adapter.requestDevice();
  let lost = null;
  dev.lost.then((i) => { lost = i.message || 'device lost'; });
  const report = { page: VERSION, browser: browserName(), gpu, sets: [] };
  for (const set of SETS) {
    const tr = row(set);
    const res = await fetch(set.file);
    const cases = await res.json();
    tr.cells[1].textContent = cases.length;
    const cache = new Map();
    const s = { name: set.name, kernels: cases.length, equal: 0, differ: [], refused: [] };
    for (let k = 0; k < cases.length && !lost; k++) {
      let r;
      try { r = await runCase(dev, cache, cases[k]); } catch (e) { r = { refused: String(e.message || e) }; }
      if (r.differ) s.differ.push(Object.assign({ kernel: k }, r.differ));
      else if (r.refused) s.refused.push({ kernel: k, message: r.refused.slice(0, 300) });
      else s.equal++;
      tr.cells[2].textContent = k + 1;
      tr.cells[3].textContent = s.equal;
      tr.cells[4].textContent = s.differ.length;
      tr.cells[5].textContent = s.refused.length;
    }
    report.sets.push(s);
  }
  if (lost) report.deviceLost = lost;
  const lines = [];
  for (const s of report.sets) {
    for (const d of s.differ.slice(0, 5)) lines.push(s.name + ', kernel ' + d.kernel + ': buffer ' + d.buffer + ' word ' + d.word + ' is ' + d.got + ', not ' + d.want);
    for (const d of s.refused.slice(0, 5)) lines.push(s.name + ', kernel ' + d.kernel + ' refused: ' + d.message);
  }
  if (lost) lines.push('The device was lost: ' + lost);
  if (lines.length) { const pre = document.createElement('pre'); pre.textContent = lines.join('\n'); $('detail').appendChild(pre); }
  else $('detail').innerHTML = '<p class="ok">Every kernel gave exactly the expected words.</p>';
  $('text').value = JSON.stringify(report, null, 1);
  $('report').hidden = false;
  window.fahrgpuReport = report;
}

$('start').onclick = () => main().catch((e) => { $('detail').textContent = 'The run stopped: ' + (e.message || e); });
$('copy').onclick = async () => { await navigator.clipboard.writeText($('text').value); $('copied').textContent = 'Copied.'; };
