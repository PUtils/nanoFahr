# FahrGPU on a real AMD GPU: the run

[`tools/gpu_amd_conformance.sh`](../../tools/gpu_amd_conformance.sh) runs the SPIR-V that HOL printed
(`hol/gpu/backend/test/spirv-modules.tar.gz`, 423 modules: float operations, kernels with floats, integer kernels, the wide set
and fahrdraw's two kernels) on an AMD GPU through Mesa's RADV. Every word of every buffer is compared with FahrGPU's interpreter
(`gpu.pnk`, compiled by CakeML, proved against the definition), as the lavapipe CI does ([gpu-testing.md](gpu-testing.md)). It is
the execution that lavapipe and the RADV compile-only runs under drm-shim cannot give: RADV's own NIR lowering and ACO's machine
code, run on the GPU.

## The machine

- An x86-64 machine with an AMD GPU that RADV supports (GCN 3 or later; RDNA 1, 2 or 3 all do). Any of these works; the script
  depends on none of them:
  - AWS `g4ad.xlarge`: Radeon Pro V520 (RDNA 1, Navi 12), 4 vCPUs, 16 GB.
  - Azure `NGads V620` series: Radeon Pro V620 (RDNA 2).
  - A rented machine with a consumer Radeon (RDNA 2 or 3).
- Ubuntu 24.04, a fresh image. 20 GB of disk is enough.
- Network access to github.com (nanoFahr, fahrdraw and CakeML's release) and to the Ubuntu archive.
- A user with sudo.

## What the script does

1. Installs the Vulkan loader, `vulkaninfo`, SPIR-V Tools and Mesa's Vulkan drivers from Ubuntu's archive (Mesa 24 or later
   on 24.04; `MESA_PPA=1` takes a newer one from the kisak-mesa PPA instead).
2. Checks that an AMD GPU is on the PCI bus and that `amdgpu` drives it. Cloud kernels (`linux-aws`, `linux-azure`) ship
   `amdgpu` in the extra-modules package, and the script installs that package and `linux-firmware` if the module is missing.
3. Pins Vulkan to RADV's ICD alone and records the device as Vulkan reports it: `vulkaninfo` in full and in summary, with the
   device name, driver, Mesa version and `conformanceVersion` (the Khronos CTS version the driver claims to pass).
4. Fetches nanoFahr at a fixed commit (by default the one the script came from) and fahrdraw at the commit its kernels were
   printed from. It builds CakeML's compiler from release v3479, checks the commit it reports, compiles the interpreter, and runs
   the interpreter's own check against the definition (`wide.py`).
5. Validates every module with `spirv-val`, then runs each set with `check_gpu.py --interp` (and fahrdraw's set with
   `fahrdraw_gpu.py`) through `vk_run` on the GPU.
6. Writes the verdict, packs the results, and deletes the sources and builds (`KEEP=1` keeps them).

It takes about 15 minutes on a 4-core machine, most of it building CakeML's compiler, and well under an hour on any listed machine.

## Running it

```bash
curl -fsSLO https://raw.githubusercontent.com/PUtils/nanoFahr/main/tools/gpu_amd_conformance.sh
bash gpu_amd_conformance.sh
```

Name the commit to test with `NANOFAHR=<commit>`. Without a GPU, `DRIVER=lvp` runs everything on lavapipe instead, as a dry run.
The `gpu-amd-conformance-dry` workflow does exactly that on every change to the script or the test files.

After it finishes, copy `~/fahrgpu-amd/results.tar.gz` off the machine. Then the machine can be shut down: nothing else on it is
needed.

## Reading the result

`results/summary.txt` holds the verdict:

```
device:        AMD Radeon Pro V520 (RADV NAVI12)
driver:        radv, Mesa 24.2.8-1ubuntu1~24.04.1
conformance:   1.3.0.0
kernel:        6.8.0-1021-aws
nanoFahr:      <commit>
modules:       421 dispatched, 406 equal to the interpreter, 15 past the device's limits and refused (allowed), 0 otherwise
sets:          float-operations pass; floats pass; integers pass; wide pass; fahrdraw pass;
time:          14 min
VERDICT:       PASS (every dispatch equals FahrGPU's interpreter)
```

(The figures above are only an illustration of the format.)

- **PASS** means every dispatch on the GPU gave exactly the words the interpreter gives, in every buffer. A wide-set dispatch
  past what the device promises (threads per workgroup, workgroups, workgroup memory) is refused before it runs, as the
  host refuses it. That is allowed and counted apart. A refusal within the limits is a failure.
- **FAIL** lists the first modules that did not pass. `results/modules.tsv` has one line per dispatch: its module, then `pass`,
  `mismatch`, `refused` (within the promised limits), `refused-past-limits`, `unchecked` or `not-run`. The last two mean the
  runner stopped partway, a crash or a device loss. `results/set-*.txt` has each set's output, with the words due and the words
  got for the first mismatches.
- The script exits 2, with a `STOP:` line, when the machine cannot run it at all: no AMD GPU, no render node, no RADV device,
  a module `spirv-val` refuses, or an interpreter that fails its own check. None of these says anything about FahrGPU's kernels.

A pass is evidence for that one GPU, driver and kernel, on these kernel shapes. It is a sample, like the host's self-test, and
not a proof. It does not stand in for the self-test, which still gates every user's device.
