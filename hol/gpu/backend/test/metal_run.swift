// Runs dispatches on this Mac's GPU through Metal. Reads jobs on stdin, one per line:
//   msl-path gs ngroups nbufs reps then each buffer as: len w0 w1 ..., then the info words as: len w0 w1 ...
// and prints, per job, every buffer's words (hex, space separated, one line per job), then a line "time <seconds per dispatch>".
// Before any job it runs a rounding probe: float add, sub and mul, printed as the MSL printer prints them (gpuMsl's fadd, fsub
// and fmul), on pairs whose results round differently to nearest even and toward zero. MSL lets a device do either (MSL 4.1,
// 8.2), and the backend's hardware floats are proved for nearest even only, so on a device the probe does not find rounding to
// nearest even, a kernel that calls fadd, fsub or fmul is refused. The probe's verdict goes to stderr.
// Test code only.
import Metal
import Foundation

let dev = MTLCreateSystemDefaultDevice()!
// Pinned as the host pins them (host/metal.m): MSL 4.0 and safe math.
let compileOptions: MTLCompileOptions = {
    let o = MTLCompileOptions()
    o.languageVersion = MTLLanguageVersion(rawValue: 0x40000)!
    o.mathMode = .safe
    return o
}()
let queue = dev.makeCommandQueue()!
var cache: [String: MTLComputePipelineState] = [:]

let floatHead = """
#include <metal_stdlib>
using namespace metal;

#pragma METAL fp math_mode(safe)
#pragma METAL fp contract(off)
static uint fadd(uint a, uint b) { float r = as_type<float>(a) + as_type<float>(b); return as_type<uint>(r); }
static uint fsub(uint a, uint b) { float r = as_type<float>(a) - as_type<float>(b); return as_type<uint>(r); }
static uint fmul(uint a, uint b) { float r = as_type<float>(a) * as_type<float>(b); return as_type<uint>(r); }

"""
// (operation: 0 add, 1 sub, 2 mul; a; b; the result rounded to nearest even), each rounding otherwise toward zero
let probeCases: [(UInt32, UInt32, UInt32, UInt32)] = [
    (0, 0x3f800000, 0x33c00000, 0x3f800001), (0, 0x3f800001, 0x33800000, 0x3f800002), (0, 0xbf800000, 0xb3c00000, 0xbf800001),
    (1, 0x3f800000, 0xb3c00000, 0x3f800001), (2, 0xbf800003, 0x40400001, 0xc0400006), (2, 0x4164d839, 0xbde5c099, 0xbfcd6196),
    (1, 0xcb91ce37, 0xb0c11fde, 0xcb91ce37), (0, 0x359eeefb, 0xc60a3cab, 0xc60a3cab), (2, 0xa02fdaa1, 0x346c6e2b, 0x9522693a),
    (1, 0x4d25deb3, 0xd1412584, 0x5141cb63), (0, 0xa07657d6, 0x261c374b, 0x261c27e6), (2, 0xb06dbee0, 0x4f2e84fc, 0xc022133d),
    (1, 0x558d2adb, 0xd6a34d3e, 0x56c697f5)]

func roundsToNearestEven() -> Bool {
    let src = floatHead + """
    kernel void probe(device uint* io [[buffer(0)]], uint i [[thread_position_in_grid]]) {
        uint op = io[4 * i], a = io[4 * i + 1], b = io[4 * i + 2];
        io[4 * i + 3] = op == 0u ? fadd(a, b) : op == 1u ? fsub(a, b) : fmul(a, b);
    }
    """
    let lib = try! dev.makeLibrary(source: src, options: compileOptions)
    let p = try! dev.makeComputePipelineState(function: lib.makeFunction(name: "probe")!)
    var w: [UInt32] = []
    for c in probeCases { w += [c.0, c.1, c.2, 0] }
    let b = dev.makeBuffer(bytes: w, length: w.count * 4, options: .storageModeShared)!
    let cb = queue.makeCommandBuffer()!
    let e = cb.makeComputeCommandEncoder()!
    e.setComputePipelineState(p)
    e.setBuffer(b, offset: 0, index: 0)
    e.dispatchThreads(MTLSize(width: probeCases.count, height: 1, depth: 1), threadsPerThreadgroup: MTLSize(width: 1, height: 1, depth: 1))
    e.endEncoding()
    cb.commit()
    cb.waitUntilCompleted()
    let q = b.contents().bindMemory(to: UInt32.self, capacity: w.count)
    var ok = true
    for (i, c) in probeCases.enumerated() where q[4 * i + 3] != c.3 {
        ok = false
        FileHandle.standardError.write("probe: op \(c.0) of \(String(c.1, radix: 16)), \(String(c.2, radix: 16)) gave \(String(q[4 * i + 3], radix: 16)), not \(String(c.3, radix: 16))\n".data(using: .utf8)!)
    }
    return ok
}

let nearestEven = roundsToNearestEven()
FileHandle.standardError.write("device: \(dev.name)\nrounding probe: \(nearestEven ? "nearest even" : "not nearest even, kernels with hardware floats refused")\n".data(using: .utf8)!)
let usesFloats = try! NSRegularExpression(pattern: "f(add|sub|mul)\\((?!uint )")

func pipeline(_ path: String) -> MTLComputePipelineState {
    if let p = cache[path] { return p }
    let src = try! String(contentsOfFile: path, encoding: .utf8)
    if !nearestEven && usesFloats.firstMatch(in: src, range: NSRange(src.startIndex..., in: src)) != nil {
        FileHandle.standardError.write("refused \(path): it uses the hardware's floats, and the device does not round to nearest even\n".data(using: .utf8)!)
        exit(1)
    }
    let lib = try! dev.makeLibrary(source: src, options: compileOptions)
    let p = try! dev.makeComputePipelineState(function: lib.makeFunction(name: "fahr")!)
    cache[path] = p
    return p
}

while let line = readLine() {
    // An index, not removeFirst: a job line of a large buffer has millions of words.
    let f = line.split(separator: " ")
    if f.isEmpty { continue }
    var at = 0
    func next() -> Substring { at += 1; return f[at - 1] }
    let path = String(next())
    let gs = Int(next())!, ng = Int(next())!, nb = Int(next())!, reps = Int(next())!
    var bufs: [MTLBuffer] = []
    var lens: [Int] = []
    var initw: [[UInt32]] = []
    for _ in 0...nb {
        let n = Int(next())!
        var w: [UInt32] = []
        w.reserveCapacity(n)
        for _ in 0..<n { w.append(UInt32(next(), radix: 16)!) }
        initw.append(w)
        lens.append(n)
        let b = dev.makeBuffer(length: max(n, 1) * 4, options: .storageModeShared)!
        if n > 0 { memcpy(b.contents(), w, n * 4) }
        bufs.append(b)
    }
    let p = pipeline(path)
    if gs > p.maxTotalThreadsPerThreadgroup {
        print("refused: past the device's limits")
        print("time 0")
        continue
    }
    var total = 0.0
    for r in 0..<reps {
        if r > 0 { for i in 0..<nb where lens[i] > 0 { memcpy(bufs[i].contents(), initw[i], lens[i] * 4) } }
        let cb = queue.makeCommandBuffer()!
        let e = cb.makeComputeCommandEncoder()!
        e.setComputePipelineState(p)
        for i in 0...nb { e.setBuffer(bufs[i], offset: 0, index: i) }
        e.dispatchThreadgroups(MTLSize(width: ng, height: 1, depth: 1), threadsPerThreadgroup: MTLSize(width: gs, height: 1, depth: 1))
        e.endEncoding()
        cb.commit()
        cb.waitUntilCompleted()
        total += cb.gpuEndTime - cb.gpuStartTime
    }
    var out: [String] = []
    for i in 0..<nb {
        let q = bufs[i].contents().bindMemory(to: UInt32.self, capacity: max(lens[i], 1))
        for j in 0..<lens[i] { out.append(String(q[j], radix: 16)) }
        out.append("|")
    }
    print(out.joined(separator: " "))
    print("time \(total / Double(reps))")
    fflush(stdout)
}
