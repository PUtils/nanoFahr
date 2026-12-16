#!/bin/sh
# vendor_linux.sh BUNDLE.tar.gz: test the Vulkan backend on this Linux machine's GPU, from a bundle vendor_bundle.sh made.
# Needs the vendor's Vulkan driver installed (on Ubuntu: Mesa's radv for AMD and anv for Intel come with mesa-vulkan-drivers;
# NVIDIA's comes with its own driver package, for example nvidia-driver-580, not with the CUDA-only one).
# Installs the build tools and Mesa's drivers (vk_run still prefers a real GPU to lavapipe), prints the device and what it
# promises, then runs spirv-val, the Python port's kernels, the kernels HOL printed, fahrdraw's two kernels and the wide set (wide.py), each compared
# with FahrGPU's definition. Writes everything to vendor-results.txt.
set -e
B=$(mktemp -d)
if [ -d "$1" ]; then cp -R "$(find "$1" -maxdepth 2 -type d -name b | head -1)" "$B/b"; else tar -xzf "$1" -C "$B"; fi   # unpacked, as Kaggle does
B=$B/b
OUT=$(pwd)/vendor-results.txt
SUDO=$(command -v sudo || true)
$SUDO apt-get update -qq
$SUDO env DEBIAN_FRONTEND=noninteractive apt-get install -y -qq build-essential libvulkan-dev vulkan-tools mesa-vulkan-drivers spirv-tools python3-numpy
T=$B/hol/gpu/backend/test
cc -O2 "$T/vk_run.c" -lvulkan -o "$B/vk_run"
cc -O2 -o "$B/fahrdraw/build/fdinterp" "$B/fahrdraw/build/fdinterp.S" "$B/hol/gpu/interp/test/harness_ffi.c" "$B/fahrdraw/build/basis_ffi.c" -lm
{
  vulkaninfo --summary 2>&1 | sed -n '/^Devices:/,$p'
  "$B/vk_run" < /dev/null 2>&1
  bad=0; for f in "$B"/code/*/*.spirv; do spirv-val --target-env vulkan1.1 "$f" > /dev/null 2>&1 || { bad=$((bad+1)); echo "spirv-val refused $f"; }; done
  echo "spirv-val: $bad refused"
  cd "$T"
  echo "== Python port: float operations";  python3 check_gpu.py --target spirv --ops --count 30000 --run "$B/vk_run" 2>&1 | tail -1
  echo "== Python port: random with floats"; python3 check_gpu.py --target spirv --floats --count 200 --seed 7 --run "$B/vk_run" 2>&1 | tail -1
  echo "== Python port: integer kernels";   python3 check_gpu.py --target spirv --count 1000 --seed 7 --run "$B/vk_run" 2>&1 | tail -1
  echo "== HOL: float operations";          python3 check_gpu.py --target spirv --ops --count 3000 --code "$B/code/ops-spirv" --run "$B/vk_run" 2>&1 | tail -1
  echo "== HOL: random with floats";        python3 check_gpu.py --target spirv --floats --count 60 --seed 7 --code "$B/code/fl-spirv" --run "$B/vk_run" 2>&1 | tail -1
  echo "== HOL: integer kernels";           python3 check_gpu.py --target spirv --count 300 --seed 7 --code "$B/code/spirv" --run "$B/vk_run" 2>&1 | tail -1
  echo "== HOL: fahrdraw";                  python3 fahrdraw_gpu.py --fahrdraw "$B/fahrdraw" --target spirv --count 40 --code "$B/code/fd-spirv" --run "$B/vk_run" 2>&1 | tail -4
  echo "== HOL: wide set";                  python3 check_gpu.py --target spirv --wide --fahrdraw "$B/fahrdraw" --code "$B/code/wide-spirv" --run "$B/vk_run" 2>&1 | tail -2
} 2>&1 | tee "$OUT"
