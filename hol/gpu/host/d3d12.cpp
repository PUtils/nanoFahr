// FahrGPU's D3D12 backend: HLSL from gpuHlsl's printer, compiled with dxc (on the PATH, or named by DXC) to shader model 6.2, on the
// first hardware adapter, or on WARP, Windows' software adapter, if there is none or FAHRGPU_D3D12_WARP=1.
//
// Direct3D rounds float addition, subtraction and multiplication to nearest even (the D3D11.3 functional specification, 3.1, which
// D3D12 keeps), so the code uses the GPU's own (lower_kh T) on every adapter; FAHRGPU_FLOATS=int gives the integer code, for testing.
// Buffer b is u<b> and the info words t0.
#include "backend.h"

#include <windows.h>
#include <d3d12.h>
#include <dxgi1_6.h>
#include <wrl/client.h>

#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iterator>
#include <string>
#include <vector>

using Microsoft::WRL::ComPtr;

namespace {

struct DState {
    ComPtr<ID3D12Device> dev;
    ComPtr<ID3D12CommandQueue> queue;
    ComPtr<ID3D12CommandAllocator> alloc;
    ComPtr<ID3D12GraphicsCommandList> cl;
    ComPtr<ID3D12Fence> fence;
    HANDLE ev = nullptr;
    UINT64 fenceval = 0;
    LARGE_INTEGER hz{};
    unsigned serial = 0;
    char key[512] = {};  // the adapter's name and IDs, and its driver's version
};

struct DPipe {
    ComPtr<ID3D12RootSignature> root;
    ComPtr<ID3D12PipelineState> pso;
    UINT nb = 0;
};

ComPtr<ID3D12Resource> buffer(DState *s, UINT64 bytes, D3D12_HEAP_TYPE type, D3D12_RESOURCE_FLAGS flags, D3D12_RESOURCE_STATES st) {
    D3D12_HEAP_PROPERTIES hp = {};
    hp.Type = type;
    D3D12_RESOURCE_DESC d = {};
    d.Dimension = D3D12_RESOURCE_DIMENSION_BUFFER;
    d.Width = bytes;
    d.Height = 1;
    d.DepthOrArraySize = 1;
    d.MipLevels = 1;
    d.SampleDesc.Count = 1;
    d.Layout = D3D12_TEXTURE_LAYOUT_ROW_MAJOR;
    d.Flags = flags;
    ComPtr<ID3D12Resource> r;
    if (FAILED(s->dev->CreateCommittedResource(&hp, D3D12_HEAP_FLAG_NONE, &d, st, nullptr, IID_PPV_ARGS(&r)))) return nullptr;
    return r;
}

void barrier(DState *s, ID3D12Resource *r, D3D12_RESOURCE_STATES a, D3D12_RESOURCE_STATES b) {
    D3D12_RESOURCE_BARRIER x = {};
    x.Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION;
    x.Transition.pResource = r;
    x.Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
    x.Transition.StateBefore = a;
    x.Transition.StateAfter = b;
    s->cl->ResourceBarrier(1, &x);
}

bool begin(DState *s) { return SUCCEEDED(s->alloc->Reset()) && SUCCEEDED(s->cl->Reset(s->alloc.Get(), nullptr)); }

bool submit(DState *s) {
    if (FAILED(s->cl->Close())) return false;
    ID3D12CommandList *ls[] = {s->cl.Get()};
    s->queue->ExecuteCommandLists(1, ls);
    if (FAILED(s->queue->Signal(s->fence.Get(), ++s->fenceval))) return false;
    if (s->fence->GetCompletedValue() < s->fenceval) {
        if (FAILED(s->fence->SetEventOnCompletion(s->fenceval, s->ev))) return false;
        WaitForSingleObject(s->ev, INFINITE);
    }
    return SUCCEEDED(s->dev->GetDeviceRemovedReason());
}

int d_open(void **st, int *hw) {
    auto *s = new DState;
    ComPtr<IDXGIFactory6> fac;
    ComPtr<IDXGIAdapter1> ad;
    const char *warp = getenv("FAHRGPU_D3D12_WARP");
    if (FAILED(CreateDXGIFactory2(0, IID_PPV_ARGS(&fac)))) { delete s; return FG_NO_BACKEND; }
    bool found = false;
    if (!(warp && !strcmp(warp, "1"))) {
        for (UINT i = 0; !found && SUCCEEDED(fac->EnumAdapterByGpuPreference(i, DXGI_GPU_PREFERENCE_HIGH_PERFORMANCE, IID_PPV_ARGS(&ad)));
             i++) {
            DXGI_ADAPTER_DESC1 d;
            ad->GetDesc1(&d);
            found = !(d.Flags & DXGI_ADAPTER_FLAG_SOFTWARE) &&
                    SUCCEEDED(D3D12CreateDevice(ad.Get(), D3D_FEATURE_LEVEL_11_0, IID_PPV_ARGS(&s->dev)));
        }
    }
    if (!found && (FAILED(fac->EnumWarpAdapter(IID_PPV_ARGS(&ad))) ||
                   FAILED(D3D12CreateDevice(ad.Get(), D3D_FEATURE_LEVEL_11_0, IID_PPV_ARGS(&s->dev))))) {
        delete s;
        return FG_NO_BACKEND;
    }
    {
        DXGI_ADAPTER_DESC1 d;
        LARGE_INTEGER umd = {};
        ad->GetDesc1(&d);
        ad->CheckInterfaceSupport(__uuidof(IDXGIDevice), &umd);
        snprintf(s->key, sizeof s->key, "%ls %04x:%04x|driver %llx", d.Description, d.VendorId, d.DeviceId,
                 (unsigned long long)umd.QuadPart);
    }
    // Shader model 6.2 is the minimum.
    D3D12_FEATURE_DATA_SHADER_MODEL sm = {D3D_SHADER_MODEL_6_2};
    if (FAILED(s->dev->CheckFeatureSupport(D3D12_FEATURE_SHADER_MODEL, &sm, sizeof sm)) || sm.HighestShaderModel < D3D_SHADER_MODEL_6_2) {
        delete s;
        return FG_NO_BACKEND;
    }
    D3D12_COMMAND_QUEUE_DESC qd = {};
    qd.Type = D3D12_COMMAND_LIST_TYPE_COMPUTE;
    if (FAILED(s->dev->CreateCommandQueue(&qd, IID_PPV_ARGS(&s->queue))) ||
        FAILED(s->dev->CreateCommandAllocator(D3D12_COMMAND_LIST_TYPE_COMPUTE, IID_PPV_ARGS(&s->alloc))) ||
        FAILED(s->dev->CreateCommandList(0, D3D12_COMMAND_LIST_TYPE_COMPUTE, s->alloc.Get(), nullptr, IID_PPV_ARGS(&s->cl))) ||
        FAILED(s->cl->Close()) || FAILED(s->dev->CreateFence(0, D3D12_FENCE_FLAG_NONE, IID_PPV_ARGS(&s->fence)))) {
        delete s;
        return FG_NO_BACKEND;
    }
    s->ev = CreateEvent(nullptr, FALSE, FALSE, nullptr);
    QueryPerformanceFrequency(&s->hz);
    const char *force = getenv("FAHRGPU_FLOATS");
    *hw = !(force && !strcmp(force, "int"));
    *st = s;
    return FG_OK;
}

void d_close(void *st) {
    auto *s = static_cast<DState *>(st);
    if (s->ev) CloseHandle(s->ev);
    delete s;
}

int d_compile(void *st, const void *code, size_t len, uint32_t gs, uint32_t nb, void **pipe) {
    (void)gs;  // HLSL's numthreads is in the text
    auto *s = static_cast<DState *>(st);
    char dir[MAX_PATH];
    if (!GetTempPathA(MAX_PATH, dir)) return FG_DEVICE_ERROR;
    std::string base = std::string(dir) + "fahrgpu-" + std::to_string(GetCurrentProcessId()) + "-" + std::to_string(s->serial++);
    std::string src = base + ".hlsl", obj = base + ".dxil";
    {
        std::ofstream f(src, std::ios::binary);
        f.write(static_cast<const char *>(code), (std::streamsize)len);
        if (!f) return FG_DEVICE_ERROR;
    }
    const char *dxc = getenv("DXC");
    std::string cmd = std::string("\"\"") + (dxc ? dxc : "dxc") + "\" -nologo -T cs_6_2 -E main -Fo \"" + obj + "\" \"" + src + "\" 1>&2\"";
    int rc = system(cmd.c_str());
    std::vector<char> bin;
    if (rc == 0) {
        std::ifstream f(obj, std::ios::binary);
        bin.assign(std::istreambuf_iterator<char>(f), std::istreambuf_iterator<char>());
    }
    DeleteFileA(src.c_str());
    DeleteFileA(obj.c_str());
    if (rc != 0 || bin.empty()) return FG_REFUSED;
    std::vector<D3D12_ROOT_PARAMETER> ps(nb + 1);
    for (UINT i = 0; i <= nb; i++) {
        ps[i] = {};
        ps[i].ParameterType = i < nb ? D3D12_ROOT_PARAMETER_TYPE_UAV : D3D12_ROOT_PARAMETER_TYPE_SRV;
        ps[i].Descriptor.ShaderRegister = i < nb ? i : 0;
        ps[i].ShaderVisibility = D3D12_SHADER_VISIBILITY_ALL;
    }
    D3D12_ROOT_SIGNATURE_DESC rd = {};
    rd.NumParameters = nb + 1;
    rd.pParameters = ps.data();
    ComPtr<ID3DBlob> blob, err;
    auto *p = new DPipe;
    p->nb = nb;
    if (FAILED(D3D12SerializeRootSignature(&rd, D3D_ROOT_SIGNATURE_VERSION_1, &blob, &err)) ||
        FAILED(s->dev->CreateRootSignature(0, blob->GetBufferPointer(), blob->GetBufferSize(), IID_PPV_ARGS(&p->root)))) {
        delete p;
        return FG_REFUSED;
    }
    D3D12_COMPUTE_PIPELINE_STATE_DESC pd = {};
    pd.pRootSignature = p->root.Get();
    pd.CS.pShaderBytecode = bin.data();
    pd.CS.BytecodeLength = bin.size();
    if (FAILED(s->dev->CreateComputePipelineState(&pd, IID_PPV_ARGS(&p->pso)))) {
        delete p;
        return FG_REFUSED;
    }
    *pipe = p;
    return FG_OK;
}

void d_release(void *, void *pipe) { delete static_cast<DPipe *>(pipe); }

int d_run(void *st, void *pipe, uint32_t ngroups, uint32_t gs, uint32_t nb, uint32_t *const *bufs, const uint32_t *lens,
          const uint32_t *info, uint32_t ninfo, double *gpu_seconds) {
    (void)gs;
    auto *s = static_cast<DState *>(st);
    auto *pp = static_cast<DPipe *>(pipe);
    if (ngroups == 0) return FG_OK;
    if (ngroups > D3D12_CS_DISPATCH_MAX_THREAD_GROUPS_PER_DIMENSION) return FG_TOO_LARGE;
    std::vector<ComPtr<ID3D12Resource>> up(nb + 1), def(nb + 1), rb(nb);
    std::vector<bool> own(nb + 1, true);  // a slot naming the same memory as an earlier one shares its buffers
    for (UINT i = 0; i <= nb; i++) {
        if (i < nb && fg_first(bufs, i) < i) {
            own[i] = false;
            up[i] = up[fg_first(bufs, i)], def[i] = def[fg_first(bufs, i)], rb[i] = rb[fg_first(bufs, i)];
            continue;
        }
        size_t n = i < nb ? lens[i] : ninfo;
        UINT64 bytes = 4 * (UINT64)(n ? n : 1);
        up[i] = buffer(s, bytes, D3D12_HEAP_TYPE_UPLOAD, D3D12_RESOURCE_FLAG_NONE, D3D12_RESOURCE_STATE_GENERIC_READ);
        def[i] = buffer(s, bytes, D3D12_HEAP_TYPE_DEFAULT, i < nb ? D3D12_RESOURCE_FLAG_ALLOW_UNORDERED_ACCESS : D3D12_RESOURCE_FLAG_NONE,
                        D3D12_RESOURCE_STATE_COMMON);
        if (i < nb) rb[i] = buffer(s, bytes, D3D12_HEAP_TYPE_READBACK, D3D12_RESOURCE_FLAG_NONE, D3D12_RESOURCE_STATE_COPY_DEST);
        if (!up[i] || !def[i] || (i < nb && !rb[i])) return FG_TOO_LARGE;
        void *p;
        if (FAILED(up[i]->Map(0, nullptr, &p))) return FG_DEVICE_ERROR;
        if (n) memcpy(p, i < nb ? bufs[i] : info, 4 * n);
        up[i]->Unmap(0, nullptr);
    }
    // Buffers go back to the common state after each submission, so every list starts from it.
    if (!begin(s)) return FG_DEVICE_ERROR;
    for (UINT i = 0; i <= nb; i++) {
        if (!own[i]) continue;
        barrier(s, def[i].Get(), D3D12_RESOURCE_STATE_COMMON, D3D12_RESOURCE_STATE_COPY_DEST);
        s->cl->CopyResource(def[i].Get(), up[i].Get());
        barrier(s, def[i].Get(), D3D12_RESOURCE_STATE_COPY_DEST, D3D12_RESOURCE_STATE_COMMON);
    }
    if (!submit(s) || !begin(s)) return FG_DEVICE_ERROR;
    for (UINT i = 0; i <= nb; i++)
        if (own[i]) barrier(s, def[i].Get(), D3D12_RESOURCE_STATE_COMMON,
                i < nb ? D3D12_RESOURCE_STATE_UNORDERED_ACCESS : D3D12_RESOURCE_STATE_NON_PIXEL_SHADER_RESOURCE);
    s->cl->SetComputeRootSignature(pp->root.Get());
    s->cl->SetPipelineState(pp->pso.Get());
    for (UINT i = 0; i < nb; i++) s->cl->SetComputeRootUnorderedAccessView(i, def[i]->GetGPUVirtualAddress());
    s->cl->SetComputeRootShaderResourceView(nb, def[nb]->GetGPUVirtualAddress());
    s->cl->Dispatch(ngroups, 1, 1);
    for (UINT i = 0; i <= nb; i++)
        if (own[i]) barrier(s, def[i].Get(), i < nb ? D3D12_RESOURCE_STATE_UNORDERED_ACCESS : D3D12_RESOURCE_STATE_NON_PIXEL_SHADER_RESOURCE,
                D3D12_RESOURCE_STATE_COMMON);
    LARGE_INTEGER a, b;
    QueryPerformanceCounter(&a);
    if (!submit(s)) return FG_DEVICE_ERROR;
    QueryPerformanceCounter(&b);
    if (!begin(s)) return FG_DEVICE_ERROR;
    for (UINT i = 0; i < nb; i++) {
        if (!own[i]) continue;
        barrier(s, def[i].Get(), D3D12_RESOURCE_STATE_COMMON, D3D12_RESOURCE_STATE_COPY_SOURCE);
        s->cl->CopyResource(rb[i].Get(), def[i].Get());
        barrier(s, def[i].Get(), D3D12_RESOURCE_STATE_COPY_SOURCE, D3D12_RESOURCE_STATE_COMMON);
    }
    if (!submit(s)) return FG_DEVICE_ERROR;
    // Every buffer is mapped before any is written, so that a failure leaves them all as they were.
    std::vector<uint32_t *> got(nb);
    for (UINT i = 0; i < nb; i++)
        if (own[i] && FAILED(rb[i]->Map(0, nullptr, (void **)&got[i]))) {
            for (UINT j = 0; j < i; j++)
                if (own[j]) rb[j]->Unmap(0, nullptr);
            return FG_DEVICE_ERROR;
        }
    for (UINT i = 0; i < nb; i++) {
        if (!own[i]) continue;
        if (lens[i]) memcpy(bufs[i], got[i], 4 * (size_t)lens[i]);
        rb[i]->Unmap(0, nullptr);
    }
    if (gpu_seconds) *gpu_seconds = double(b.QuadPart - a.QuadPart) / double(s->hz.QuadPart);
    return FG_OK;
}

const char *d_key(void *st) { return static_cast<DState *>(st)->key; }

}  // namespace

/* Direct3D 12's fixed limits for compute shaders. */
static void d_limits(void *, uint32_t *gs, uint32_t *groups, uint32_t *shared) {
    *gs = D3D12_CS_THREAD_GROUP_MAX_THREADS_PER_GROUP, *groups = D3D12_CS_DISPATCH_MAX_THREAD_GROUPS_PER_DIMENSION,
    *shared = D3D12_CS_TGSM_REGISTER_COUNT;
}

extern "C" const fg_ops fg_d3d12_ops = {"d3d12", FG_HLSL, d_open, d_close, d_compile, d_release, d_run, d_key, d_limits};
