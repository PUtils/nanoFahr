#!/bin/sh
# nftra.sh: Backend A for one file. Translates a .nfb file to Pancake, compiles it with CakeML's compiler in the logic, and proves that
# the machine code behaves as nfrun does on that file.
#
#   nftra.sh [-t arm8|x64|riscv] [-b BLOCK] [-o DIR] [-l] NAME FILE.nfb
#
# NAME is a lower-case identifier. -t picks the target (arm8 by default), -b the block length (63 by default; a block covers up to
# BLOCK + 1 instructions), -o the directory to write to (build/nftra/NAME-TARGET under the repository by default). -l also links the
# code with the runner's C side (hol/vm/rt/nfrt.c) into DIR/NAME: with cc for arm8, cc -arch x86_64 for x64 on macOS, and $RISCV_CC
# (a cross compiler, riscv64-linux-gnu-gcc for example) for riscv.
#
# It writes DIR/nftra<Name><Target>Script.sml, whose theory, built with Holmake, defines NAME's file from FILE's bytes, compiles
# tr_decls BLOCK for it (trFileLib, or trTargetFileLib), and saves
#   arm8:  NAME_compiled_correct        |- is_arm8_machine_config mc ==> tr_correct (:'ffi) mc NAME_oracle BLOCK NAME_file NAME_bytes ...
#   x64:   NAME_compiled_correct_x64    |- is_x64_machine_config mc ==> tr_correct_x64 (:'ffi) mc NAME_x64_oracle BLOCK ...
#   riscv: NAME_compiled_correct_riscv  |- is_riscv_machine_config mc ==> tr_correct_riscv (:'ffi) mc NAME_riscv_oracle BLOCK ...
# with no cheat or oracle (nftraLib), and the assembly of those bytes, DIR/NAME_compiled.S (arm8) or DIR/NAME_compiled_TARGET.S. It
# checks that the file the theory wrote, DIR/NAME.nfb, has FILE's bytes. A file the loader refuses (file_ok) stops it before the compile.
#
# The code is for this one file: given another file at run time it loads that file and runs this one's translation, which no theorem is
# about.
#
# Needs: CAKEMLDIR; Holmake on the PATH, or HOLMAKE; and the target's theories built in hol/tr/pan/compiled (Holmake there, or just
# trCompiled[X64|Riscv]Theory and trFileLib / trTargetFileLib). NFTRA_HOL names another checkout's hol/tr/pan/compiled to use instead.
# HOLMAKE may be a wrapper, such as "hol-one.sh Holmake". The heap is 4000 MB unless NFTRA_HEAP says otherwise.
set -e
usage() { echo "usage: nftra.sh [-t arm8|x64|riscv] [-b BLOCK] [-o DIR] [-l] NAME FILE.nfb" >&2; exit 2; }
HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../../.." && pwd)
T=arm8; B=63; O=; L=
while getopts t:b:o:l f; do
  case $f in t) T=$OPTARG ;; b) B=$OPTARG ;; o) O=$OPTARG ;; l) L=1 ;; *) usage ;; esac
done
shift $((OPTIND - 1))
[ $# -eq 2 ] || usage
N=$1; F=$2
echo "$N" | grep -Eq '^[a-z][a-z0-9_]*$' || { echo "nftra: NAME must be a lower-case identifier: $N" >&2; exit 2; }
echo "$B" | grep -Eq '^[0-9]+$' || { echo "nftra: BLOCK must be a number: $B" >&2; exit 2; }
[ -f "$F" ] || { echo "nftra: no file $F" >&2; exit 2; }
[ -n "$CAKEMLDIR" ] || { echo "nftra: CAKEMLDIR is not set" >&2; exit 2; }
D=${NFTRA_HOL:-$ROOT/hol/tr/pan/compiled}
D=$(cd "$D" && pwd)
case $T in
  arm8)  Thy=Arm8;  Comp=trCompiled;      Lib=trFileLib;       Anc="backend_arm8_cv arm8_config";   S=${N}_compiled.S ;;
  x64)   Thy=X64;   Comp=trCompiledX64;   Lib=trTargetFileLib; Anc="backend_x64_cv x64_config";     S=${N}_compiled_x64.S ;;
  riscv) Thy=Riscv; Comp=trCompiledRiscv; Lib=trTargetFileLib; Anc="backend_riscv_cv riscv_config"; S=${N}_compiled_riscv.S ;;
  *) echo "nftra: no target $T; the targets are arm8, x64 and riscv" >&2; exit 2 ;;
esac
for o in ${Comp}Theory.dat $Lib.uo; do
  [ -f "$D/.hol/objs/$o" ] || { echo "nftra: $D is not built: no $o (Holmake ${Comp}Theory $Lib.uo there first)" >&2; exit 1; }
done
O=${O:-$ROOT/build/nftra/$N-$T}
mkdir -p "$O"
O=$(cd "$O" && pwd)
Name=$(echo "$N" | cut -c1 | tr a-z A-Z)$(echo "$N" | cut -c2-)
Theory=nftra$Name$Thy

# The includes of hol/tr/pan/compiled, from wherever this directory is.
inc=$(sed -n '/^INCLUDES/,/[^\\]$/p' "$D/Holmakefile" | sed 's/^INCLUDES *=//; s/\\$//' | tr -s ' \t\n' '\n' |
      awk -v d="$D" 'NF { if ($0 ~ /^\// || $0 ~ /^\$/) print; else print d "/" $0 }' | tr '\n' ' ')
{
  echo "INCLUDES = $D $inc"
  echo 'HOLHEAP = $(CAKEMLDIR)/misc/cakeml-heap'
} > "$O/Holmakefile"
cp "$HERE/nftraLib.sig" "$HERE/nftraLib.sml" "$O/"

hexs=$(od -An -v -tx1 "$F" | tr -d ' \n' | fold -w 64 | sed 's/.*/     "&"/' | sed '$!s/$/,/')
[ -n "$hexs" ] || { echo "nftra: $F is empty" >&2; exit 1; }
cat > "$O/${Theory}Script.sml" <<EOF
(* Written by nftra.sh: $(basename "$F") through the translator and CakeML's $T compiler, in the logic, with its theorem. *)
Theory $Theory
Ancestors
  trCode $Anc ntl ntlMerge ntlPan ntlPanMain file $Comp
Libs
  preamble cv_transLib $Lib nftraLib

val bytes = [
$hexs];
val _ = nftraLib.check bytes;
val _ = $Lib.compile {$( [ $T = arm8 ] || echo "target = \"$T\", ")name = "$N", block = $B, bytes = bytes};
val _ = nftraLib.prove {target = "$T", name = "$N", block = $B};
EOF

rm -f "$O/$S" "$O/$N.nfb"
(cd "$O" && ${HOLMAKE:-Holmake} --no_prereqs --heap-size=${NFTRA_HEAP:-4000} ${Theory}Theory)
cmp -s "$O/$N.nfb" "$F" || { echo "nftra: the theory's file is not $F" >&2; exit 1; }
[ -s "$O/$S" ] || { echo "nftra: no $S was written" >&2; exit 1; }
th=${N}_compiled_correct; [ $T = arm8 ] || th=${th}_$T
echo "nftra: $O/$S; theorem $Theory.$th"

if [ -n "$L" ]; then
  case $T in
    arm8) cc -O2 -std=c11 -o "$O/$N" "$O/$S" "$ROOT/hol/vm/rt/nfrt.c" ;;
    x64) if [ "$(uname -s)" = Darwin ]; then a="-arch x86_64"; else a=; fi
         cc $a -O2 -std=c11 -o "$O/$N" "$O/$S" "$ROOT/hol/vm/rt/nfrt.c" ;;
    riscv) [ -n "$RISCV_CC" ] || { echo "nftra: -l for riscv needs RISCV_CC" >&2; exit 1; }
           $RISCV_CC -O2 -std=c11 -o "$O/$N" "$O/$S" "$ROOT/hol/vm/rt/nfrt.c" ;;
  esac
  echo "nftra: linked $O/$N"
fi
