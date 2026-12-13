/* FahrGPU's Metal backend: MSL from gpuMsl's printer, on the system's default device.

   MSL lets a device round float addition, subtraction and multiplication to nearest even or toward zero, and gives no way to ask which
   (MSL 4.1, 8.2). gpuMsl's model reads them as nearest even, so the code uses the GPU's own (lower_kh T) only on a device whose
   rounding probe finds nearest even, and the integer code (lower_kh F) on any other. The probe runs once per device and OS version,
   and its verdict is kept in ~/Library/Caches/FahrGPU/rounding. FAHRGPU_FLOATS=hw or int forces either, for testing: hw on a device
   that does not round to nearest even gives wrong results. */
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>

#include "backend.h"

#include <stdlib.h>
#include <string.h>

typedef struct {
    id<MTLDevice> dev;
    id<MTLCommandQueue> queue;
} mstate;

/* The helpers and pragmas exactly as gpuMsl's pkernel prints them. */
static NSString *const float_head =
    @"#include <metal_stdlib>\nusing namespace metal;\n\n"
     "#pragma METAL fp math_mode(safe)\n#pragma METAL fp contract(off)\n"
     "static uint fadd(uint a, uint b) { float r = as_type<float>(a) + as_type<float>(b); return as_type<uint>(r); }\n"
     "static uint fsub(uint a, uint b) { float r = as_type<float>(a) - as_type<float>(b); return as_type<uint>(r); }\n"
     "static uint fmul(uint a, uint b) { float r = as_type<float>(a) * as_type<float>(b); return as_type<uint>(r); }\n\n";

/* (operation: 0 add, 1 sub, 2 mul; a; b; the result rounded to nearest even), each rounding otherwise toward zero; ties among them. */
static const uint32_t probe_cases[][4] = {
    {0, 0x3f800000, 0x33c00000, 0x3f800001}, {0, 0x3f800001, 0x33800000, 0x3f800002}, {0, 0xbf800000, 0xb3c00000, 0xbf800001},
    {1, 0x3f800000, 0xb3c00000, 0x3f800001}, {2, 0xbf800003, 0x40400001, 0xc0400006}, {2, 0x4164d839, 0xbde5c099, 0xbfcd6196},
    {1, 0xcb91ce37, 0xb0c11fde, 0xcb91ce37}, {0, 0x359eeefb, 0xc60a3cab, 0xc60a3cab}, {2, 0xa02fdaa1, 0x346c6e2b, 0x9522693a},
    {1, 0x4d25deb3, 0xd1412584, 0x5141cb63}, {0, 0xa07657d6, 0x261c374b, 0x261c27e6}, {2, 0xb06dbee0, 0x4f2e84fc, 0xc022133d},
    {1, 0x558d2adb, 0xd6a34d3e, 0x56c697f5}};
enum { NPROBE = sizeof probe_cases / sizeof probe_cases[0] };

/* 1 if every case rounds to nearest even, 0 if one does not, -1 if the probe could not run. */
static int probe(mstate *s) {
    NSString *src = [float_head stringByAppendingString:
        @"kernel void probe(device uint* io [[buffer(0)]], uint i [[thread_position_in_grid]]) {\n"
         "  uint op = io[4 * i], a = io[4 * i + 1], b = io[4 * i + 2];\n"
         "  io[4 * i + 3] = op == 0u ? fadd(a, b) : op == 1u ? fsub(a, b) : fmul(a, b);\n}\n"];
    NSError *err = nil;
    id<MTLLibrary> lib = [s->dev newLibraryWithSource:src options:nil error:&err];
    id<MTLFunction> f = [lib newFunctionWithName:@"probe"];
    id<MTLComputePipelineState> p = f ? [s->dev newComputePipelineStateWithFunction:f error:&err] : nil;
    if (!p) return -1;
    uint32_t w[NPROBE * 4];
    for (int i = 0; i < NPROBE; i++) w[4 * i] = probe_cases[i][0], w[4 * i + 1] = probe_cases[i][1], w[4 * i + 2] = probe_cases[i][2], w[4 * i + 3] = 0;
    id<MTLBuffer> b = [s->dev newBufferWithBytes:w length:sizeof w options:MTLResourceStorageModeShared];
    id<MTLCommandBuffer> cb = [s->queue commandBuffer];
    id<MTLComputeCommandEncoder> e = [cb computeCommandEncoder];
    [e setComputePipelineState:p];
    [e setBuffer:b offset:0 atIndex:0];
    [e dispatchThreads:MTLSizeMake(NPROBE, 1, 1) threadsPerThreadgroup:MTLSizeMake(1, 1, 1)];
    [e endEncoding];
    [cb commit];
    [cb waitUntilCompleted];
    if (cb.status != MTLCommandBufferStatusCompleted) return -1;
    const uint32_t *q = b.contents;
    for (int i = 0; i < NPROBE; i++)
        if (q[4 * i + 3] != probe_cases[i][3]) return 0;
    return 1;
}

static NSString *cache_path(void) {
    NSString *dir = getenv("FAHRGPU_CACHE") ? @(getenv("FAHRGPU_CACHE"))
                                            : [NSHomeDirectory() stringByAppendingPathComponent:@"Library/Caches/FahrGPU"];
    return [dir stringByAppendingPathComponent:@"rounding"];
}

/* The kept verdict for this device and OS version: 1, 0, or -1 if none is kept. Lines are "name<TAB>os<TAB>nearest-even|other". */
static int kept_verdict(NSString *key) {
    NSString *all = [NSString stringWithContentsOfFile:cache_path() encoding:NSUTF8StringEncoding error:nil];
    for (NSString *line in [all componentsSeparatedByString:@"\n"]) {
        NSRange r = [line rangeOfString:@"\t" options:NSBackwardsSearch];
        if (r.location != NSNotFound && [[line substringToIndex:r.location] isEqualToString:key])
            return [[line substringFromIndex:r.location + 1] isEqualToString:@"nearest-even"] ? 1 : 0;
    }
    return -1;
}

static void keep_verdict(NSString *key, int v) {
    NSString *path = cache_path();
    [[NSFileManager defaultManager] createDirectoryAtPath:[path stringByDeletingLastPathComponent] withIntermediateDirectories:YES
                                               attributes:nil error:nil];
    NSString *all = [NSString stringWithContentsOfFile:path encoding:NSUTF8StringEncoding error:nil] ?: @"";
    NSString *line = [NSString stringWithFormat:@"%@\t%@\n", key, v ? @"nearest-even" : @"other"];
    [[all stringByAppendingString:line] writeToFile:path atomically:YES encoding:NSUTF8StringEncoding error:nil];
}

static int m_open(void **st, int *hw) {
    @autoreleasepool {
        id<MTLDevice> dev = MTLCreateSystemDefaultDevice();
        if (!dev) return FG_NO_BACKEND;
        mstate *s = calloc(1, sizeof *s);
        if (!s) return FG_NO_BACKEND;
        s->dev = dev;
        s->queue = [dev newCommandQueue];
        const char *force = getenv("FAHRGPU_FLOATS");
        if (force && !strcmp(force, "hw")) *hw = 1;
        else if (force && !strcmp(force, "int")) *hw = 0;
        else {
            NSString *key = [NSString stringWithFormat:@"%@\t%@", dev.name, [[NSProcessInfo processInfo] operatingSystemVersionString]];
            int v = kept_verdict(key);
            if (v < 0) {
                v = probe(s);
                if (v >= 0) keep_verdict(key, v);
            }
            *hw = v == 1;
        }
        *st = s;
        return FG_OK;
    }
}

static void m_close(void *st) {
    mstate *s = st;
    s->queue = nil, s->dev = nil;
    free(s);
}

static int m_compile(void *st, const void *code, size_t len, uint32_t gs, uint32_t nb, void **pipe) {
    (void)nb;
    @autoreleasepool {
        mstate *s = st;
        NSString *src = [[NSString alloc] initWithBytes:code length:len encoding:NSUTF8StringEncoding];
        if (!src) return FG_REFUSED;
        NSError *err = nil;
        id<MTLLibrary> lib = [s->dev newLibraryWithSource:src options:nil error:&err];
        id<MTLFunction> f = [lib newFunctionWithName:@"fahr"];
        id<MTLComputePipelineState> p = f ? [s->dev newComputePipelineStateWithFunction:f error:&err] : nil;
        if (!p) return FG_REFUSED;
        if (gs > p.maxTotalThreadsPerThreadgroup) return FG_TOO_LARGE;
        *pipe = (void *)CFBridgingRetain(p);
        return FG_OK;
    }
}

static void m_release(void *st, void *pipe) {
    (void)st;
    CFBridgingRelease(pipe);
}

static int m_run(void *st, void *pipe, uint32_t ngroups, uint32_t gs, uint32_t nb, uint32_t *const *bufs, const uint32_t *lens,
                 const uint32_t *info, uint32_t ninfo, double *gpu_seconds) {
    @autoreleasepool {
        mstate *s = st;
        id<MTLComputePipelineState> p = (__bridge id<MTLComputePipelineState>)pipe;
        if (ngroups == 0) return FG_OK; /* FahrGPU's dispatch of no threads changes nothing */
        NSMutableArray<id<MTLBuffer>> *mb = [NSMutableArray arrayWithCapacity:nb + 1];
        for (uint32_t b = 0; b <= nb; b++) {
            if (b < nb && fg_first(bufs, b) < b) { [mb addObject:mb[fg_first(bufs, b)]]; continue; }
            size_t n = b < nb ? lens[b] : ninfo;
            if (n * 4 > s->dev.maxBufferLength) return FG_TOO_LARGE;
            id<MTLBuffer> x = [s->dev newBufferWithLength:(n ? n : 1) * 4 options:MTLResourceStorageModeShared];
            if (!x) return FG_TOO_LARGE;
            if (n) memcpy(x.contents, b < nb ? bufs[b] : info, n * 4);
            [mb addObject:x];
        }
        id<MTLCommandBuffer> cb = [s->queue commandBuffer];
        id<MTLComputeCommandEncoder> e = [cb computeCommandEncoder];
        [e setComputePipelineState:p];
        for (uint32_t b = 0; b <= nb; b++) [e setBuffer:mb[b] offset:0 atIndex:b];
        [e dispatchThreadgroups:MTLSizeMake(ngroups, 1, 1) threadsPerThreadgroup:MTLSizeMake(gs, 1, 1)];
        [e endEncoding];
        [cb commit];
        [cb waitUntilCompleted];
        if (cb.status != MTLCommandBufferStatusCompleted) return FG_DEVICE_ERROR;
        for (uint32_t b = 0; b < nb; b++)
            if (lens[b] && fg_first(bufs, b) == b) memcpy(bufs[b], mb[b].contents, lens[b] * 4);
        if (gpu_seconds) *gpu_seconds = cb.GPUEndTime - cb.GPUStartTime;
        return FG_OK;
    }
}

const fg_ops fg_metal_ops = {"metal", FG_MSL, m_open, m_close, m_compile, m_release, m_run};
