# The ancestry of a64_run_correct (hol/tr/a64/a64RunScript), from HOL's three axioms: the shared HOL4-library prefix
# (hol-core.spec), hol/'s machine and theorems, then the normalised-tree intermediate (hol/tr), the L3 ARMv8 step model, and
# hol/tr/a64's theories, ending with a64_run_correct itself. a64_run_correct's ancestry needs NO reals or floating point
# (machine rests only on words/integer_word/list/rich_list), so this does not build hol/'s float theories — unlike hol.spec.
# certificates/articles.sh writes the repo theories' articles under build/certificates/hol, mirroring hol/'s layout
# (`articles.sh '' machine theorems`, then `articles.sh tr`, then `articles.sh tr/a64`); bridges prove what each next group
# assumes and nothing before it proves. Paths are relative to this file, as in hol.spec.
#
# Run:  python3 certificates/chain.py certificates/a64.spec > a64.stream
#       CML_HEAP_SIZE=3000 certificates/reader/reader a64.stream
# The reader's context is then the three axioms, and it reports a64_run_correct among the theorems.

include hol-core.spec
report ../build/certificates/hol/machine.art
report ../build/certificates/hol/theorems.art

# hol/tr: the normalised tree (ntl) and its merge. On machine/theorems/arithmetic and the integer/word bridges, all above.
interpretation? ../build/certificates/bridge-tr/bridge.int
bridge ../build/certificates/bridge-tr
report ../build/certificates/hol/tr/ntl.art
report ../build/certificates/hol/tr/ntlMerge.art

# The L3 ARMv8 step model (arm8_step) and its ancestry. First the model and the library it rests on, logged under the logging
# kernel in $HOLOTDIR/src/{n-bit,update,monad/more_monads} and examples/l3-machine-code/arm8/model: the n-bit bitvector
# theories (bitstring, alignment — both real-free, so no reals enter here), update/state_transformer, and arm8 itself. These
# assume nothing the prefix above does not already prove, so they need no bridge of their own.
articles arm8-model.txt
# Then arm8_step, behind a bridge: arm8_step cites arm8's datatype facts (e.g. MemOp_STORE <> MemOp_LOAD) in a form arm8 states
# the other way round, so the bridge — with arm8 now among the theorems before it — proves what arm8_step assumes and arm8 does
# not state verbatim. This is the one heavy external library in a64_run_correct's ancestry; library.sh builds all of it from
# arm8-model.txt and arm8-step.txt, as otknl-articles.patch's targets.
interpretation? ../build/certificates/bridge-arm8/bridge.int
bridge ../build/certificates/bridge-arm8
articles arm8-step.txt

# TODO(PR3): hol/tr/a64's theories, then a64_run_correct. `articles.sh tr/a64` writes these once arm8_step is logged.
#   interpretation? ../build/certificates/bridge-a64/bridge.int
#   bridge ../build/certificates/bridge-a64
#   report ../build/certificates/hol/tr/a64/a64Step.art
#   report ../build/certificates/hol/tr/a64/a64Lower.art
#   report ../build/certificates/hol/tr/a64/a64Data.art
#   report ../build/certificates/hol/tr/a64/a64Check.art
#   report ../build/certificates/hol/tr/a64/a64Ops.art
#   report ../build/certificates/hol/tr/a64/a64Ins.art
#   report ../build/certificates/hol/tr/a64/a64Block.art
#   report ../build/certificates/hol/tr/a64/a64Mem.art
#   report ../build/certificates/hol/tr/a64/a64Run.art
