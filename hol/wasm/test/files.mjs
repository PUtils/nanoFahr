// The runner's proved module, hol/wasm/runner/nfrun.wasm, on whole files under node, whose WebAssembly engine is the one in Chrome. Reads
// every line of hol/vm/test/files.py --batch from stdin, "fuel max_code max_mem max_io max_caps allow_modules allow_hex file_hex", runs
// each in a fresh instance with the test hosts of hol/vm/test/nfrun_ffi.c, and prints what that prints. Each instance has a memory of as
// many pages as its file needs, written into the module where nfrun_wasm.h says. Test code only.
//
// usage: node hol/wasm/test/files.mjs hol/wasm/runner/nfrun.wasm hol/wasm/runner/nfrun_wasm.h < lines
import { readFileSync } from "node:fs";

const bytes = readFileSync(process.argv[2]);
const at = Object.fromEntries([...readFileSync(process.argv[3], "utf8").matchAll(/#define (\w+) (\d+)/g)].map((m) => [m[1], Number(m[2])]));
const M64 = (1n << 64n) - 1n;
const modules = new Map();

function leb(where, n, width) {
  for (let i = 0; i < width; i++) { bytes[where + i] = (n % 128) + (i < width - 1 ? 128 : 0); n = Math.floor(n / 128); }
}

function moduleOf(pages) {
  if (!modules.has(pages)) {
    leb(at.NFRUN_WASM_PAGES_AT, pages, 3);
    leb(at.NFRUN_WASM_MOST_PAGES_AT, pages, 3);
    leb(at.NFRUN_WASM_TOP_AT, 65536 * pages, 5);
    modules.set(pages, new WebAssembly.Module(bytes));
  }
  return modules.get(pages);
}

const fromHex = (h) => (h === "-" ? new Uint8Array(0) : Uint8Array.from(h.match(/../g), (b) => parseInt(b, 16)));
const up8 = (n) => Math.ceil(n / 8) * 8;

const out = [];
for (const line of readFileSync(0, "utf8").split("\n").filter((l) => l.length > 0)) {
  const f = line.split(" ");
  const limits = f.slice(0, 6).map(BigInt);
  const allow = fromHex(f[6]), file = fromHex(f[7]);
  // main's layout, from the header of a file that the limits could allow.
  const head = file.length >= 56 ? [8, 16, 24, 32].map((o) => Number(new DataView(file.buffer).getBigUint64(o, true))) : [0, 0, 0, 0];
  const [code, mem, io, caps] = head.every((v, i) => v <= Number(limits[i + 1])) ? head : [0, 0, 0, 0];
  const memAt = 320 + up8(allow.length) + up8(file.length) + 8 * caps + 8 * Math.floor((io + 31) / 8) + 8 * Math.floor((io + 23) / 8);
  // A header that asks for more than a module can have is refused, or does not fit, whatever the memory.
  const asked = Math.ceil((memAt + up8(mem) + 16 * code) / 65536);
  const pages = asked < 65536 ? asked : Math.ceil((320 + up8(allow.length) + up8(file.length)) / 65536);
  let world = 0n, result = "", data;
  // An array of length 0 may have any pointer.
  const view = (p, n) => (n === 0 ? new Uint8Array(0) : new Uint8Array(data.buffer, p >>> 0, n >>> 0));
  const get = (c, o) => new DataView(c.buffer, c.byteOffset).getBigUint64(o, true);
  const put = (a, o, v) => new DataView(a.buffer, a.byteOffset).setBigUint64(o, v & M64, true);
  const nf = {
    args(c, cl, a, al) {
      const b = view(a, al);
      limits.forEach((v, i) => put(b, 8 * i, v));
      put(b, 48, BigInt(file.length));
      put(b, 56, BigInt(allow.length));
    },
    allow(c, cl, a, al) { view(a, al).set(allow); },
    file(c, cl, a, al) { view(a, al).set(file); },
    done(c, cl) {
      const b = view(c, cl);
      result = [0, 8, 16, 24].map((o) => get(b, o)).join(" ") + ` ${world}`;
      if (get(b, 0) === 0n) {
        const base = new DataView(data.buffer);
        for (let r = 0; r < 16; r++) result += ` ${base.getBigUint64(128 + 8 * r, true)}`;
        let hash = 0xcbf29ce484222325n;
        for (const x of new Uint8Array(data.buffer, memAt, mem)) hash = ((hash ^ BigInt(x)) * 1099511628211n) & M64;
        result += ` ${hash}`;
      }
    },
    host(c, cl, a, al) {
      const b = view(c, cl);
      put(view(a, al), 0, get(b, 8) + 3n * get(b, 16) + world + get(b, 0));
      world += 1n;
    },
    hostio(c, cl, a, al) {
      const b = view(c, cl), o = view(a, al);
      const cap = get(b, 0), limit = get(b, 16), n = BigInt(b.length - 24);
      const input = b.slice(24);
      put(o, 0, get(b, 8) + 3n * n + world + cap);
      world += 1n;
      if (cap === 7n) { put(o, 8, limit + 1n); return; }
      const m = n < limit ? n : limit;
      for (let i = 0; i < Number(m); i++) o[16 + i] = (input[i] + 1) & 255;
      put(o, 8, m);
    },
  };
  try {
    const inst = new WebAssembly.Instance(moduleOf(pages), { nf });
    data = inst.exports.memory;
    const r = inst.exports.main();
    out.push(r === 0n ? result : `main returned ${r}`);
  } catch (e) {
    out.push(`${e}`);
  }
}
process.stdout.write(out.join("\n") + "\n");
