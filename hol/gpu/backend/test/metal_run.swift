// Runs dispatches on this Mac's GPU through Metal. Reads jobs on stdin, one per line:
//   msl-path gs ngroups nbufs reps then each buffer as: len w0 w1 ..., then the info words as: len w0 w1 ...
// and prints, per job, every buffer's words (hex, space separated, one line per job), then a line "time <seconds per dispatch>".
// Test code only.
import Metal
import Foundation

let dev = MTLCreateSystemDefaultDevice()!
let queue = dev.makeCommandQueue()!
var cache: [String: MTLComputePipelineState] = [:]

func pipeline(_ path: String) -> MTLComputePipelineState {
    if let p = cache[path] { return p }
    let src = try! String(contentsOfFile: path, encoding: .utf8)
    let lib = try! dev.makeLibrary(source: src, options: nil)
    let p = try! dev.makeComputePipelineState(function: lib.makeFunction(name: "fahr")!)
    cache[path] = p
    return p
}

while let line = readLine() {
    var f = line.split(separator: " ").map(String.init)
    if f.isEmpty { continue }
    let path = f.removeFirst()
    let gs = Int(f.removeFirst())!, ng = Int(f.removeFirst())!, nb = Int(f.removeFirst())!, reps = Int(f.removeFirst())!
    var bufs: [MTLBuffer] = []
    var lens: [Int] = []
    var initw: [[UInt32]] = []
    for _ in 0...nb {
        let n = Int(f.removeFirst())!
        var w: [UInt32] = []
        for _ in 0..<n { w.append(UInt32(f.removeFirst(), radix: 16)!) }
        initw.append(w)
        lens.append(n)
        let b = dev.makeBuffer(length: max(n, 1) * 4, options: .storageModeShared)!
        if n > 0 { memcpy(b.contents(), w, n * 4) }
        bufs.append(b)
    }
    let p = pipeline(path)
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
