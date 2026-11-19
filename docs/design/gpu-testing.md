# Testing FahrGPU on GPUs

**Status: design, 2026-11-19. Postponed until the first public version.** Nothing here is built. It belongs to step 5 of
[graphics.md](graphics.md), the GPU backends, and starts once the repository is public, which also makes CI free. Steps 2 to 4 run
on the CPU and are covered by `hol/gpu/interp/test/run.sh` on any machine. Prices and quotas below were read from each provider's own
page on 2026-11-19, and change.

## What is tested, and what is not

**Our side is proved, not tested per platform.** FahrGPU's interpreter is proved against the definition, and the SPIR-V translator
will be, given SPIR-V's specification. Testing adds nothing to those claims.

**Everything below that line is tested, and can only be sampled.** That is each backend's host code, the cross-compilers, each
vendor's driver and shader compiler, and the GPU. No one can emulate a vendor's card, since the bugs are in its closed driver and
hardware. So testing lowers the chance of a wrong result and never removes it, which is why
[the trust levels](graphics.md#how-much-a-program-trusts-the-gpu) keep a program's state off the GPU unless it asks for the compute
level.

**The oracle is the interpreter.** Every test runs a kernel on a backend and compares every word of every buffer it wrote, bit for
bit, with FahrGPU's interpreter running the same dispatch on the CPU. There is no tolerance: a difference of one bit fails.

## The suite

| Part | What it holds | What it catches |
|---|---|---|
| **Random kernels** | The generator behind `hol/gpu/interp/test/check.py`: structured kernels with loops, barriers, atomics and shared memory, on random buffers | A backend, cross-compiler or driver that computes something else |
| **Fixed kernels** | `graphics.md`'s examples, a reduction, a prefix sum, a histogram, the rendering library's kernels once they exist | Real workloads, and the patterns games use |
| **Edge values** | Each operation on its corner cases: division by zero, `int_min / -1`, shifts of 32 or more, NaN, infinities, subnormals, float to integer out of range, loads and stores out of range | The rows of [the exactness table](graphics.md#what-exactness-costs-on-a-gpu) |
| **Probes** | One small kernel per exactness row, run first: does the device fuse `a * b + c`, flush subnormals, give approximate division or square root | Which emulation the translator must emit on this device, before anything else runs |
| **Frames** | Whole frames, compared by hash with the interpreter's | `present` and the pixel copy |

The probes are what the backend chooser runs at start. The rest is what a device's self-test, CI and the field run.

## Where it runs

### 1. This Mac, on every change

Apple's GPU through three backends, and a second Vulkan that is not Apple's:

| Backend | How | What you need to do |
|---|---|---|
| Metal | Directly | Nothing: Xcode's command-line tools have it |
| Vulkan on Metal | MoltenVK, from LunarG's Vulkan SDK | Install the Vulkan SDK for macOS from vulkan.lunarg.com: free, no account |
| WebGPU | A local test page in Safari and in Chrome | Nothing: Safari on macOS 26 and Chrome since 113 have WebGPU on by default |
| Vulkan in software | SwiftShader, Google's Vulkan on the CPU, which builds on macOS with CMake | Nothing to sign up for. The test script builds it |

This tests every backend's code path except D3D, and Apple's driver for real. It does not test any other vendor.

### 2. CI, on every change

Once the repository is public, GitHub's standard runners are free without limit, so CI can run on every change. While it is
private, Actions draws from the account's included compute: $12 a month on GitHub Free, as Linux at $0.006 a minute and Windows at
$0.010. Either way the standard runners have no GPU, so CI runs the software GPUs only:

| Runner | What it runs | Rough cost a run |
|---|---|---|
| Linux | lavapipe (Mesa's Vulkan on the CPU) and SwiftShader | 10 minutes, $0.06 |
| Windows | WARP, the software D3D12 that ships with Windows, for the D3D12 backend, and D3D11 | 10 minutes, $0.10 |

Public, that is free on every push. While private, once a week is under $1 a month, and on every push it would use up the $12
quickly.

**What you need to do:** nothing until there is a backend to test. Then add one workflow file. GitHub Actions is already on for the
repository, and with no payment method on file it stops at the $12 rather than charging.

### 3. Real phones, a few times a day

Firebase Test Lab's no-cost Spark plan gives 5 test runs a day on physical Android devices, and 10 on virtual ones. Physical phones
carry Qualcomm Adreno and Arm Mali GPUs, the two vendors this Mac and CI cannot reach. A run is a small Android app that runs the
suite through Vulkan and reports the results.

Firebase Test Lab is being shut down on 2027-09-30, and Google points to its Developer Device Platform instead. So this tier is
short-lived, and its successor's free quota is not known yet.

**What you need to do:** create a Firebase project on the Spark plan, which needs a Google account and no payment method, then
install the `gcloud` command-line tool and sign in. Each run is then one `gcloud firebase test android run` command.

### 4. Every device, in the field

This is the tier that reaches cards nobody here owns, and the only one that grows with use:

- **The self-test.** The first time a device uses a GPU backend, and after each driver update, the host runs the probes and a short
  part of the suite against the interpreter. It takes seconds and needs no network. A backend that disagrees is not used on that
  device.
- **Audit mode.** Later dispatches are rerun on the CPU at a sampled rate, and buffer hashes compared. A mismatch takes the backend
  off that device.
- **A public WebGPU test page.** Anyone who opens it runs the suite on their own GPU: WebGPU is on by default in Chrome on Windows,
  macOS and ChromeOS, on Android 12 and later with Qualcomm, Arm and Intel GPUs, on Linux with Intel and recent NVIDIA drivers, in
  Safari on macOS and iOS 26, and in Firefox on Windows and Apple Silicon. A visitor who agrees sends back the result, the GPU's name
  and the driver's version, and nothing else.

Reports from the page and from audit mode build the deny list: which backend not to use on which GPU and driver.

**What you need to do:** host the page. A Claude artifact can hold it and collect the reports in its own database, privately,
shared by link. GitHub Pages also works, and is free once the repository is public. Then share
the link with anyone willing to open it, and later make reporting part of programs that use FahrGPU, off unless the user agrees.

## Not used

- **Cloud GPU hosts** (AWS, Google Cloud, Azure): they need a remote machine to set up and pay for, which is not available here.
- **Free notebook GPUs** (Colab, Kaggle): they are meant for Python and CUDA, and whether a Vulkan driver is usable there is not
  known. Worth a try once there is a Vulkan backend, not worth planning on.
- **Emulating vendors:** there is no faithful emulator of any vendor's GPU. Mesa can run its real compilers for AMD, Intel, Qualcomm
  and Arm without the hardware (`drm-shim`), on Linux. That catches a kernel a vendor's compiler crashes on or refuses, but not a
  wrong result, so it is a possible addition to CI, not a replacement for real devices.

## What stays unknown

Until the WebGPU page or a phone run reaches NVIDIA, AMD and Intel GPUs, how often they fall back, and so how fast FahrGPU really is
on them, is unmeasured. Correctness does not wait on it: a device that fails falls back to a slower backend or the interpreter, and a
program at the proved or display level never rests on a GPU's answer.

## Order

1. With the first backend: the suite, the oracle comparison, the probes, and this Mac's four backends.
2. CI on every change, on lavapipe, SwiftShader and WARP, free once the repository is public.
3. The WebGPU test page and its reports.
4. The self-test and audit mode in the host.
5. Phone runs, while Firebase Test Lab lasts, or its successor if it is free.
