// build/web/nfweb.wasm, the module a web page runs, on whole files under node, whose WebAssembly engine is the one in Chrome. Reads
// every line of hol/vm/test/files.py --batch from stdin, "fuel max_code max_mem max_io max_caps allow_modules allow_hex file_hex", runs
// each in a fresh instance with the test hosts of hol/vm/test/nfrun_ffi.c, and prints what web/test/files.c prints. Test code only.
//
// usage: node web/test/files.mjs build/web/nfweb.wasm < lines
import { readFileSync } from "node:fs";

const module = new WebAssembly.Module(readFileSync(process.argv[2]));
const M64 = (1n << 64n) - 1n;
const lines = readFileSync(0, "utf8").split("\n").filter((l) => l.length > 0);
const out = [];

function fromHex(h) {
  if (h === "-") return new Uint8Array(0);
  return Uint8Array.from(h.match(/../g), (b) => parseInt(b, 16));
}

for (const line of lines) {
  const f = line.split(" ");
  const fuel = BigInt(f[0]);
  const limits = f.slice(1, 6).map(BigInt);
  const allow = fromHex(f[6]);
  const file = fromHex(f[7]);
  let world = 0n;
  let inst;
  let result = "";
  const mem = () => new DataView(inst.exports.memory.buffer);
  const env = {
    nfw_host(cap, a0, a1) {
      const r = (a0 + 3n * a1 + world + BigInt(cap)) & M64;
      world += 1n;
      return BigInt.asIntN(64, r);
    },
    nfw_hostio(cap, arg, buf, inLen, outLimit, outLenPtr) {
      buf >>>= 0;
      outLenPtr >>>= 0;
      const r = (arg + 3n * inLen + world + BigInt(cap)) & M64;
      world += 1n;
      if (cap === 7) {
        mem().setBigUint64(outLenPtr, (outLimit + 1n) & M64, true);
        return BigInt.asIntN(64, r);
      }
      const n = inLen < outLimit ? inLen : outLimit;
      const bytes = new Uint8Array(inst.exports.memory.buffer, buf, Number(n));
      for (let i = 0; i < bytes.length; i++) bytes[i] = (bytes[i] + 1) & 255;
      mem().setBigUint64(outLenPtr, n, true);
      return BigInt.asIntN(64, r);
    },
    nfw_done(kind, x, y, pc) {
      const u = (v) => BigInt.asUintN(64, v);
      result = `${kind} ${u(x)} ${u(y)} ${u(pc)} ${world}`;
      if (kind === 0) {
        const s = inst.exports.nfw_state() >>> 0;
        const d = mem();
        for (let r = 0; r < 16; r++) result += ` ${d.getBigUint64(s + 8 * r, true)}`;
        const m = inst.exports.nfw_memory() >>> 0;
        const size = file.length >= 24 ? new DataView(file.buffer).getBigUint64(16, true) : 0n;
        const bytes = new Uint8Array(inst.exports.memory.buffer, m, Number(size));
        let hash = 0xcbf29ce484222325n;
        for (const b of bytes) hash = ((hash ^ BigInt(b)) * 1099511628211n) & M64;
        result += ` ${hash}`;
      }
    },
  };
  inst = new WebAssembly.Instance(module, { env });
  const e = inst.exports;
  // The file, the allow table and the limits, each in memory the module hands out.
  const fp = e.nfw_buffer(BigInt(file.length)) >>> 0;
  new Uint8Array(e.memory.buffer, fp, file.length).set(file);
  const ap = e.nfw_buffer(BigInt(allow.length)) >>> 0;
  new Uint8Array(e.memory.buffer, ap, allow.length).set(allow);
  const lp = e.nfw_buffer(40n) >>> 0;
  limits.forEach((v, i) => mem().setBigUint64(lp + 8 * i, v, true));
  if (e.nfw_start(fp, BigInt(file.length), BigInt.asIntN(64, fuel), ap, BigInt(allow.length), lp)) {
    while (e.nfw_run(100000n)) {}
  }
  out.push(result);
}
process.stdout.write(out.join("\n") + "\n");
