// Runs a .nfb file as nfrun does, with backend W's module for it, under node; test code only. The module imports nf.mem, wstep.wasm's
// memory, and nf.step, wstep.wasm's wstep, and is called with the control block's address. It reports as nfrun's nfrt.c does: exit
// status the halt value's low byte, or 126 and "FILE: stopped at instruction PC: WHY" on stderr.
//
// usage: node emit_run.mjs wstep.wasm (MODULE.wasm | --ref) [--fuel N] [--max-mem BYTES] file.nfb
// With --ref, wstep alone runs the program, one nf_step at a time.
import { readFileSync } from "node:fs";

const args = process.argv.slice(2);
const stepMod = new WebAssembly.Module(readFileSync(args[0]));
const ref = args[1] === "--ref";
let fuel = 1000000000n, maxMem = 64n << 20n, path = null;
for (let i = 2; i < args.length; i++) {
  if (args[i] === "--fuel") fuel = BigInt(args[++i]);
  else if (args[i] === "--max-mem") maxMem = BigInt(args[++i]);
  else path = args[i];
}
const names = { 2: "jump outside the code", 3: "illegal instruction", 4: "memory access out of bounds", 5: "division by zero",
  6: "capability not held", 7: "out of fuel", 8: "transfer larger than the I/O buffer", 9: "host fault" };
const errors = { 1: "shorter than a header", 2: "not a .nfb file", 3: "a version this build cannot run",
  4: "asks for more than the limits allow", 5: "more data than memory", 6: "its sections do not fill the file exactly",
  7: "its capabilities are not strictly increasing", 8: "it requests a capability that was not allowed",
  9: "it needs a module this host does not offer" };

const vm = new WebAssembly.Instance(stepMod, {}).exports;
const file = readFileSync(path);
new Uint8Array(vm.memory.buffer, vm.wbuf(), file.length).set(file);
const k = vm.wload(file.length, fuel, maxMem);
const dv = () => new DataView(vm.memory.buffer);
if (k === 0) {
  process.stderr.write(`${path}: refused: ${errors[vm.werr()] ?? "unknown error"}\n`);
  process.exit(125);
}
if (ref) vm.wref(k);
else {
  const mod = new WebAssembly.Module(readFileSync(args[1]));
  const inst = new WebAssembly.Instance(mod, { nf: { mem: vm.memory, step: vm.wstep } });
  inst.exports.run(k);
}
const pc = dv().getBigUint64(k, true), st = Number(dv().getBigUint64(k + 16, true)), halt = dv().getBigUint64(k + 24, true);
if (st === 1) process.exit(Number(halt & 255n));
if (st === 0) { process.stderr.write(`${path}: the module returned with the program running\n`); process.exit(1); }
process.stderr.write(`${path}: stopped at instruction ${pc}: ${names[st] ?? "unknown status"}\n`);
process.exit(126);
