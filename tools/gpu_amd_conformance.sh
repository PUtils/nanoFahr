#!/usr/bin/env bash
# FahrGPU's HOL-printed SPIR-V on a real AMD GPU, through Mesa's RADV, compared word for word with FahrGPU's interpreter.
#
# On a fresh Ubuntu 24.04 x86-64 machine with an AMD GPU:   bash gpu_amd_conformance.sh
# It needs sudo (packages, and the amdgpu module if it is not loaded) and network access to github.com and the Ubuntu archive.
# Everything else lives under $WORK (default ~/fahrgpu-amd), and the results under $WORK/results, packed as $WORK/results.tar.gz.
# See docs/design/gpu-amd-conformance.md.
#
# Settings, all optional:
#   DRIVER=radv          radv (the default: the AMD GPU through RADV) or lvp (lavapipe, Mesa on the CPU: a dry run with no GPU)
#   NANOFAHR=<commit>    the nanoFahr commit to test (default: the checkout this script is in, else main)
#   MESA_PPA=1           take Mesa from the kisak-mesa PPA rather than Ubuntu's archive (a newer RADV; a third-party archive)
#   KEEP=1               keep $WORK's sources and builds afterwards (by default only results/ and results.tar.gz stay)
#
# Exit status: 0 when every dispatch equals the interpreter, 1 when any differs or does not run, 2 when the machine is not usable.
set -uo pipefail

DRIVER=${DRIVER:-radv}
WORK=${WORK:-$HOME/fahrgpu-amd}
CAKEML=v3479
CAKEML_COMMIT=e8eca63affd1653105ca4b9cc2f5ca87a01cd0af
FAHRDRAW=3119da79d542fb7a44ce5bde19c3f12148c7a64c   # the fahrdraw the fahrdraw set was printed from
R=$WORK/results
mkdir -p "$WORK" "$R"
exec > >(tee -a "$R/log.txt") 2>&1
say() { printf '\n== %s\n' "$*"; }
die() { echo "STOP: $*"; exit 2; }
SECONDS=0

case "$DRIVER" in
  radv) ICD=radeon_icd; WANT='RADV' ;;
  lvp)  ICD=lvp_icd;    WANT='llvmpipe' ;;
  *)    die "DRIVER is radv or lvp, not $DRIVER" ;;
esac
. /etc/os-release
[ "$(uname -m)" = x86_64 ] || die "x86-64 only: the interpreter is compiled for it (this is $(uname -m))"
[ "${VERSION_ID:-}" = 24.04 ] || echo "note: written for Ubuntu 24.04; this is ${PRETTY_NAME:-unknown}"

say "Packages"
sudo apt-get update -qq || die "apt-get update failed"
if [ "${MESA_PPA:-}" = 1 ]; then
  sudo env DEBIAN_FRONTEND=noninteractive apt-get install -y -qq software-properties-common
  sudo add-apt-repository -y ppa:kisak/kisak-mesa && sudo apt-get update -qq
fi
sudo env DEBIAN_FRONTEND=noninteractive apt-get install -y -qq \
  build-essential git curl ca-certificates python3 python3-numpy libvulkan-dev libvulkan1 vulkan-tools spirv-tools \
  mesa-vulkan-drivers pciutils || die "package install failed"

if [ "$DRIVER" = radv ]; then
  say "The GPU and its kernel driver"
  lspci -nn | grep -Ei 'vga|display|3d' | tee "$R/pci.txt"
  grep -qi 'AMD\|ATI' "$R/pci.txt" || die "no AMD GPU on the PCI bus"
  if ! ls /dev/dri/renderD* > /dev/null 2>&1; then
    # Cloud kernels (linux-aws, linux-azure) keep amdgpu in the extra modules package; the GPU needs its firmware too.
    sudo modprobe amdgpu 2>/dev/null || {
      sudo env DEBIAN_FRONTEND=noninteractive apt-get install -y -qq "linux-modules-extra-$(uname -r)" linux-firmware
      sudo modprobe amdgpu; }
    sleep 3
  fi
  ls /dev/dri/renderD* > /dev/null 2>&1 || die "no render node (/dev/dri/renderD*) after loading amdgpu; dmesg: $(sudo dmesg | grep -i amdgpu | tail -5)"
  lsmod | grep -q '^amdgpu' || die "a render node, but not amdgpu's"
fi
# The runner needs the render node; a fresh user is often not in its group yet, so run it through sudo then.
SUDO=
for n in /dev/dri/renderD*; do [ -e "$n" ] && [ ! -r "$n" -o ! -w "$n" ] && SUDO="sudo -E"; done

ICDF=$(ls /usr/share/vulkan/icd.d/${ICD}*.json 2>/dev/null | head -1)
[ -n "$ICDF" ] || die "no $ICD in /usr/share/vulkan/icd.d"
export VK_DRIVER_FILES=$ICDF VK_ICD_FILENAMES=$ICDF MESA_SHADER_CACHE_DISABLE=true

say "The device, as Vulkan reports it"
$SUDO vulkaninfo > "$R/vulkaninfo.txt" 2>&1 || true
$SUDO vulkaninfo --summary 2>&1 | tee "$R/vulkaninfo-summary.txt" | grep -E 'deviceName|deviceType|driverName|driverInfo|conformanceVersion|apiVersion'
grep -q "$WANT" "$R/vulkaninfo-summary.txt" || die "Vulkan does not list a $WANT device"
CONF=$(grep -m1 conformanceVersion "$R/vulkaninfo-summary.txt" | awk -F= '{gsub(/ /,"",$2); print $2}')
MESAV=$(grep -m1 driverInfo "$R/vulkaninfo-summary.txt" | sed 's/.*= *//')
echo "${MESAV:-?}" | grep -Eq 'Mesa (2[4-9]|[3-9][0-9])\.' || echo "note: Mesa older than 24 (${MESAV:-unknown}); MESA_PPA=1 gives a newer one"

say "Sources"
cd "$WORK"
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
if [ -z "${NANOFAHR:-}" ] && git -C "$HERE/.." rev-parse HEAD > /dev/null 2>&1; then NANOFAHR=$(git -C "$HERE/.." rev-parse HEAD); fi
NANOFAHR=${NANOFAHR:-main}
[ -d nanoFahr ] || git clone -q https://github.com/PUtils/nanoFahr.git
git -C nanoFahr fetch -q origin "$NANOFAHR" 2>/dev/null; git -C nanoFahr checkout -q "$NANOFAHR" 2>/dev/null || git -C nanoFahr checkout -q FETCH_HEAD || die "no nanoFahr $NANOFAHR"
[ -d fahrdraw ] || git clone -q https://github.com/PUtils/fahrdraw.git
git -C fahrdraw checkout -q "$FAHRDRAW" || die "no fahrdraw $FAHRDRAW"
N=$WORK/nanoFahr G=$N/hol/gpu T=$G/backend/test
echo "nanoFahr $(git -C nanoFahr rev-parse HEAD), fahrdraw $FAHRDRAW"

say "FahrGPU's interpreter, compiled by CakeML $CAKEML, and its check against the definition"
if [ ! -x cake/cake ]; then
  curl -fsSL -o cake.tar.gz "https://github.com/CakeML/cakeml/releases/download/$CAKEML/cake-x64-64.tar.gz" || die "CakeML download failed"
  mkdir -p cake && tar -xzf cake.tar.gz -C cake --strip-components=1 && make -s -C cake cake > /dev/null || die "CakeML build failed"
fi
cake/cake --version 2>&1 | grep -q "$CAKEML_COMMIT" || die "CakeML is not commit $CAKEML_COMMIT"
cat "$G"/interp/test/harness_load.pnk "$G"/interp/gpu.pnk "$G"/interp/gpuops.pnk "$G"/interp/gpuload.pnk \
  | cake/cake --pancake --target=x64 > fdinterp.S && cc -O2 -o fdinterp fdinterp.S "$G"/interp/test/harness_ffi.c cake/basis_ffi.c -lm \
  || die "the interpreter did not compile"
python3 "$T"/wide.py "$WORK"/fdinterp > "$R/interp-selfcheck.txt" 2>&1 || { cat "$R/interp-selfcheck.txt"; die "the interpreter's self-check failed"; }
tail -1 "$R/interp-selfcheck.txt"
mkdir -p fahrdraw/build && cp fdinterp fahrdraw/build/fdinterp
rm -rf fahrdraw/third_party/nanoFahr && mkdir -p fahrdraw/third_party && ln -s "$N" fahrdraw/third_party/nanoFahr

say "The runner and the modules"
cc -O2 "$T"/vk_run.c -lvulkan -o vk_run || die "vk_run did not compile"
$SUDO ./vk_run < /dev/null > "$R/runner-device.txt" 2>&1 || true
cat "$R/runner-device.txt"
grep -q "$WANT" "$R/runner-device.txt" || die "the runner did not take the $WANT device"
rm -rf m && mkdir m && tar -xzf "$T"/spirv-modules.tar.gz -C m
n=0; bad=0
for f in m/*/*.spirv; do
  if spirv-val --target-env vulkan1.1 "$f" 2>/dev/null; then n=$((n+1)); else bad=$((bad+1)); echo "spirv-val refused $f"; fi
done
echo "spirv-val: $n modules valid, $bad refused" | tee "$R/spirv-val.txt"
[ "$bad" = 0 ] || die "spirv-val refused modules"

say "The runs, against the interpreter"
RUN="$SUDO $WORK/vk_run"
: > "$R/modules.tsv"
fail=0
set_() {  # name, then check_gpu's arguments
  local name=$1; shift
  echo "-- $name"
  if (cd "$T" && python3 check_gpu.py --target spirv "$@" --interp "$WORK"/fdinterp --run "$RUN" --report "$R/modules.tsv") \
       > "$R/set-$name.txt" 2>&1; then v=pass; else v=FAIL; fail=1; fi
  grep -Ev '^time ' "$R/set-$name.txt" | tail -4
  printf '%s\t%s\n' "$name" "$v" >> "$R/sets.tsv"
}
: > "$R/sets.tsv"
set_ float-operations --ops --count 3000 --code "$WORK"/m/ops-spirv
set_ floats           --floats --count 60 --seed 7 --code "$WORK"/m/fl-spirv
set_ integers         --count 300 --seed 7 --code "$WORK"/m/spirv
set_ wide             --wide --code "$WORK"/m/wide-spirv
echo "-- fahrdraw"
if (cd "$T" && python3 fahrdraw_gpu.py --fahrdraw "$WORK"/fahrdraw --target spirv --count 40 --code "$WORK"/m/fd-spirv --run "$RUN") \
     > "$R/set-fahrdraw.txt" 2>&1; then v=pass; else v=FAIL; fail=1; fi
grep -E 'scenes|commands' "$R/set-fahrdraw.txt"
for k in raster tiled; do
  grep -q "^$k: .*, 0 differ" "$R/set-fahrdraw.txt" && kv=pass || { kv=mismatch; v=FAIL; fail=1; }
  printf '%s\t%s\n' "m/fd-spirv/$k" "$kv" >> "$R/modules.tsv"
done
printf 'fahrdraw\t%s\n' "$v" >> "$R/sets.tsv"

say "Verdict"
sed -i "s|$WORK/||" "$R/modules.tsv"
total=$(wc -l < "$R/modules.tsv")
passed=$(awk -F'\t' '$2=="pass"' "$R/modules.tsv" | wc -l)
past=$(awk -F'\t' '$2=="refused-past-limits"' "$R/modules.tsv" | wc -l)
other=$((total - passed - past))
{
  echo "device:        $(grep -m1 deviceName "$R/vulkaninfo-summary.txt" | sed 's/.*= *//')"
  echo "driver:        $(grep -m1 driverName "$R/vulkaninfo-summary.txt" | sed 's/.*= *//'), ${MESAV:-?}"
  echo "conformance:   ${CONF:-not reported}"
  echo "kernel:        $(uname -r)"
  echo "nanoFahr:      $(git -C "$N" rev-parse HEAD)"
  echo "modules:       $total dispatched, $passed equal to the interpreter, $past past the device's limits and refused (allowed), $other otherwise"
  echo "sets:          $(awk -F'\t' '{printf "%s %s; ", $1, $2}' "$R/sets.tsv")"
  echo "time:          $((SECONDS / 60)) min"
  if [ "$fail" = 0 ] && [ "$other" = 0 ]; then echo "VERDICT:       PASS (every dispatch equals FahrGPU's interpreter)"
  else echo "VERDICT:       FAIL"; awk -F'\t' '$2!="pass" && $2!="refused-past-limits"' "$R/modules.tsv" | head -20; fi
} | tee "$R/summary.txt"

tar -czf "$WORK/results.tar.gz" -C "$WORK" results
echo "results: $WORK/results.tar.gz"
if [ "${KEEP:-}" != 1 ]; then rm -rf "$WORK"/nanoFahr "$WORK"/fahrdraw "$WORK"/cake "$WORK"/cake.tar.gz "$WORK"/m "$WORK"/fdinterp* "$WORK"/vk_run; fi
grep -q 'VERDICT:       PASS' "$R/summary.txt"
