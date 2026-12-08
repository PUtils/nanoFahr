// Runs each tK.wasm in DIR under node's engine (V8) and prints one line per test: k, trap or the result, and the two memory
// windows, in the format run_hol.sml prints.
import fs from "fs";
const dir = process.argv[2];
const calls = JSON.parse(fs.readFileSync(`${dir}/tests.json`, "utf8"));
const hex = (b) => Buffer.from(b).toString("hex");
const M64 = (1n << 64n) - 1n;
calls.forEach((args, k) => {
  const mod = new WebAssembly.Module(fs.readFileSync(`${dir}/t${k}.wasm`));
  const h = (a, b) => BigInt.asIntN(64, ((a * 3n + b) & M64) ^ 0x5555n);
  const inst = new WebAssembly.Instance(mod, { env: { h } });
  let out;
  try {
    const r = inst.exports.t(BigInt.asIntN(64, BigInt(args[0])), BigInt.asIntN(64, BigInt(args[1])), Number(BigInt.asIntN(32, BigInt(args[2]))));
    out = "val " + (BigInt(r) & M64).toString();
  } catch (e) {
    if (!(e instanceof WebAssembly.RuntimeError)) throw e;
    out = "trap";
  }
  const m = new Uint8Array(inst.exports.mem.buffer);
  console.log(`${k} ${out} ${hex(m.slice(0, 128))} ${hex(m.slice(65408, 65536))}`);
});
