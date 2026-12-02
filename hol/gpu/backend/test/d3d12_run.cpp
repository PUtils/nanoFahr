// Runs dispatches through D3D12, on WARP (Windows' software adapter) or, given --gpu, on the first hardware adapter. Reads jobs on
// stdin, one per line:
//   hlsl-path gs ngroups nbufs reps then each buffer as: len w0 w1 ..., then the info words as: len w0 w1 ...
// and prints, per job, every buffer's words (hex, space separated, one line per job), then a line "time <seconds per dispatch>".
// Each .hlsl is compiled with dxc (on the path, or named by DXC) to shader model 6.2. Buffer i is u<i> and info is t0.
// Build: cl /std:c++17 /EHsc d3d12_run.cpp d3d12.lib dxgi.lib. Test code only.
#include <windows.h>
#include <d3d12.h>
#include <dxgi1_6.h>
#include <wrl/client.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <iterator>
#include <map>
#include <sstream>
#include <string>
#include <vector>
using Microsoft::WRL::ComPtr;

static void ck(HRESULT h, const char *what) {
    if (FAILED(h)) { fprintf(stderr, "%s: 0x%08lx\n", what, (unsigned long)h); exit(2); }
}

static ComPtr<ID3D12Device> dev;
static ComPtr<ID3D12CommandQueue> queue;
static ComPtr<ID3D12CommandAllocator> alloc;
static ComPtr<ID3D12GraphicsCommandList> cl;
static ComPtr<ID3D12Fence> fence;
static HANDLE ev;
static UINT64 fenceval = 0;

static ComPtr<ID3D12Resource> buffer(UINT64 bytes, D3D12_HEAP_TYPE type, D3D12_RESOURCE_FLAGS flags, D3D12_RESOURCE_STATES st) {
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
    ck(dev->CreateCommittedResource(&hp, D3D12_HEAP_FLAG_NONE, &d, st, nullptr, IID_PPV_ARGS(&r)), "CreateCommittedResource");
    return r;
}

static void barrier(ID3D12Resource *r, D3D12_RESOURCE_STATES a, D3D12_RESOURCE_STATES b) {
    D3D12_RESOURCE_BARRIER x = {};
    x.Type = D3D12_RESOURCE_BARRIER_TYPE_TRANSITION;
    x.Transition.pResource = r;
    x.Transition.Subresource = D3D12_RESOURCE_BARRIER_ALL_SUBRESOURCES;
    x.Transition.StateBefore = a;
    x.Transition.StateAfter = b;
    cl->ResourceBarrier(1, &x);
}

static void submit() {
    ck(cl->Close(), "Close");
    ID3D12CommandList *ls[] = {cl.Get()};
    queue->ExecuteCommandLists(1, ls);
    ck(queue->Signal(fence.Get(), ++fenceval), "Signal");
    if (fence->GetCompletedValue() < fenceval) {
        ck(fence->SetEventOnCompletion(fenceval, ev), "SetEventOnCompletion");
        WaitForSingleObject(ev, INFINITE);
    }
    ck(dev->GetDeviceRemovedReason(), "device removed");
}

static void begin() {
    ck(alloc->Reset(), "allocator Reset");
    ck(cl->Reset(alloc.Get(), nullptr), "list Reset");
}

struct Pipe {
    ComPtr<ID3D12RootSignature> root;
    ComPtr<ID3D12PipelineState> pso;
};
static std::map<std::string, Pipe> cache;

static Pipe &pipeline(const std::string &path, UINT nb) {
    auto it = cache.find(path);
    if (it != cache.end()) return it->second;
    const char *dxc = getenv("DXC");
    std::string obj = path + ".dxil";
    std::string cmd = std::string("\"\"") + (dxc ? dxc : "dxc") + "\" -nologo -T cs_6_2 -E main -Fo \"" + obj + "\" \"" + path + "\" 1>&2\"";
    if (system(cmd.c_str()) != 0) { fprintf(stderr, "dxc refused %s\n", path.c_str()); exit(2); }
    std::ifstream f(obj, std::ios::binary);
    std::vector<char> code((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());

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
    ck(D3D12SerializeRootSignature(&rd, D3D_ROOT_SIGNATURE_VERSION_1, &blob, &err), "D3D12SerializeRootSignature");
    Pipe p;
    ck(dev->CreateRootSignature(0, blob->GetBufferPointer(), blob->GetBufferSize(), IID_PPV_ARGS(&p.root)), "CreateRootSignature");
    D3D12_COMPUTE_PIPELINE_STATE_DESC pd = {};
    pd.pRootSignature = p.root.Get();
    pd.CS.pShaderBytecode = code.data();
    pd.CS.BytecodeLength = code.size();
    ck(dev->CreateComputePipelineState(&pd, IID_PPV_ARGS(&p.pso)), "CreateComputePipelineState");
    return cache[path] = p;
}

int main(int argc, char **argv) {
    bool gpu = argc > 1 && !strcmp(argv[1], "--gpu");
    ComPtr<IDXGIFactory4> fac;
    ck(CreateDXGIFactory2(0, IID_PPV_ARGS(&fac)), "CreateDXGIFactory2");
    ComPtr<IDXGIAdapter1> ad;
    if (gpu) ck(fac->EnumAdapters1(0, &ad), "EnumAdapters1");
    else ck(fac->EnumWarpAdapter(IID_PPV_ARGS(&ad)), "EnumWarpAdapter");
    ck(D3D12CreateDevice(ad.Get(), D3D_FEATURE_LEVEL_11_0, IID_PPV_ARGS(&dev)), "D3D12CreateDevice");
    DXGI_ADAPTER_DESC1 desc;
    ck(ad->GetDesc1(&desc), "GetDesc1");
    fprintf(stderr, "adapter: %ls\n", desc.Description);
    D3D12_COMMAND_QUEUE_DESC qd = {};
    qd.Type = D3D12_COMMAND_LIST_TYPE_COMPUTE;
    ck(dev->CreateCommandQueue(&qd, IID_PPV_ARGS(&queue)), "CreateCommandQueue");
    ck(dev->CreateCommandAllocator(D3D12_COMMAND_LIST_TYPE_COMPUTE, IID_PPV_ARGS(&alloc)), "CreateCommandAllocator");
    ck(dev->CreateCommandList(0, D3D12_COMMAND_LIST_TYPE_COMPUTE, alloc.Get(), nullptr, IID_PPV_ARGS(&cl)), "CreateCommandList");
    ck(cl->Close(), "Close");
    ck(dev->CreateFence(0, D3D12_FENCE_FLAG_NONE, IID_PPV_ARGS(&fence)), "CreateFence");
    ev = CreateEvent(nullptr, FALSE, FALSE, nullptr);
    LARGE_INTEGER hz;
    QueryPerformanceFrequency(&hz);

    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream in(line);
        std::string path;
        UINT gs, ng, nb, reps;
        if (!(in >> path >> gs >> ng >> nb >> reps)) continue;
        std::vector<std::vector<UINT32>> w(nb + 1);
        std::vector<ComPtr<ID3D12Resource>> up(nb + 1), def(nb + 1), rb(nb);
        for (UINT i = 0; i <= nb; i++) {
            size_t n;
            in >> std::dec >> n;
            w[i].resize(n);
            for (auto &x : w[i]) in >> std::hex >> x;
            UINT64 bytes = 4 * (n ? n : 1);
            up[i] = buffer(bytes, D3D12_HEAP_TYPE_UPLOAD, D3D12_RESOURCE_FLAG_NONE, D3D12_RESOURCE_STATE_GENERIC_READ);
            def[i] = buffer(bytes, D3D12_HEAP_TYPE_DEFAULT, i < nb ? D3D12_RESOURCE_FLAG_ALLOW_UNORDERED_ACCESS : D3D12_RESOURCE_FLAG_NONE,
                            D3D12_RESOURCE_STATE_COMMON);
            if (i < nb) rb[i] = buffer(bytes, D3D12_HEAP_TYPE_READBACK, D3D12_RESOURCE_FLAG_NONE, D3D12_RESOURCE_STATE_COPY_DEST);
            void *p;
            ck(up[i]->Map(0, nullptr, &p), "Map");
            if (n) memcpy(p, w[i].data(), 4 * n);
            up[i]->Unmap(0, nullptr);
        }
        Pipe &pp = pipeline(path, nb);
        double total = 0;
        for (UINT r = 0; r < reps; r++) {
            // Buffers go back to the common state after each submission, so every list starts from it.
            begin();
            for (UINT i = 0; i <= nb; i++) {
                barrier(def[i].Get(), D3D12_RESOURCE_STATE_COMMON, D3D12_RESOURCE_STATE_COPY_DEST);
                cl->CopyResource(def[i].Get(), up[i].Get());
                barrier(def[i].Get(), D3D12_RESOURCE_STATE_COPY_DEST, D3D12_RESOURCE_STATE_COMMON);
            }
            submit();
            begin();
            for (UINT i = 0; i <= nb; i++)
                barrier(def[i].Get(), D3D12_RESOURCE_STATE_COMMON,
                        i < nb ? D3D12_RESOURCE_STATE_UNORDERED_ACCESS : D3D12_RESOURCE_STATE_NON_PIXEL_SHADER_RESOURCE);
            cl->SetComputeRootSignature(pp.root.Get());
            cl->SetPipelineState(pp.pso.Get());
            for (UINT i = 0; i < nb; i++) cl->SetComputeRootUnorderedAccessView(i, def[i]->GetGPUVirtualAddress());
            cl->SetComputeRootShaderResourceView(nb, def[nb]->GetGPUVirtualAddress());
            cl->Dispatch(ng, 1, 1);
            for (UINT i = 0; i <= nb; i++)
                barrier(def[i].Get(), i < nb ? D3D12_RESOURCE_STATE_UNORDERED_ACCESS : D3D12_RESOURCE_STATE_NON_PIXEL_SHADER_RESOURCE,
                        D3D12_RESOURCE_STATE_COMMON);
            LARGE_INTEGER a, b;
            QueryPerformanceCounter(&a);
            submit();
            QueryPerformanceCounter(&b);
            total += double(b.QuadPart - a.QuadPart) / double(hz.QuadPart);
        }
        begin();
        for (UINT i = 0; i < nb; i++) {
            barrier(def[i].Get(), D3D12_RESOURCE_STATE_COMMON, D3D12_RESOURCE_STATE_COPY_SOURCE);
            cl->CopyResource(rb[i].Get(), def[i].Get());
            barrier(def[i].Get(), D3D12_RESOURCE_STATE_COPY_SOURCE, D3D12_RESOURCE_STATE_COMMON);
        }
        submit();
        for (UINT i = 0; i < nb; i++) {
            UINT32 *p;
            ck(rb[i]->Map(0, nullptr, (void **)&p), "Map");
            for (size_t j = 0; j < w[i].size(); j++) printf("%x ", p[j]);
            printf("| ");
            rb[i]->Unmap(0, nullptr);
        }
        printf("\ntime %g\n", reps ? total / reps : 0.0);
        fflush(stdout);
    }
    return 0;
}
