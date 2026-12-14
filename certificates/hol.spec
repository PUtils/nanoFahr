# hol/'s theories, from HOL's three axioms: the shared HOL4-library prefix (hol-core.spec), then the articles of hol/'s
# theories (certificates/articles.sh writes them), the reals OpenTheory and HOL4 use, and the floating-point theories behind
# their bridges. certificates/chain.py reads this; paths are relative to this file, $HOLOTDIR and $OPENTHEORY_DATA from the
# environment.
include hol-core.spec
report ../build/certificates/hol/machine.art
report ../build/certificates/hol/theorems.art
report ../build/certificates/hol/encoding.art
report ../build/certificates/hol/isolation.art
report ../build/certificates/hol/file.art
# The reals: OpenTheory's, which HOL4's realax's axioms are proved from (realax's own construction of them is left out), and
# hol4-real-defs.art's of HOL4's inv and /, total where OpenTheory's are not.
package $OPENTHEORY_DATA real
interpretation? ../build/certificates/bridge4/bridge.int
bridge ../build/certificates/bridge4
article hol4-real-defs.art
articles hol-realax.txt
# HOL4's reals and bit strings.
interpretation? ../build/certificates/bridge5/bridge.int
bridge ../build/certificates/bridge5
articles hol-real.txt
# HOL4's IEEE floating point.
interpretation? ../build/certificates/bridge6/bridge.int
bridge ../build/certificates/bridge6
articles hol-ieee.txt
# hol/'s floating-point theories.
interpretation? ../build/certificates/bridge7/bridge.int
bridge ../build/certificates/bridge7
report ../build/certificates/hol/floatSpec.art
report ../build/certificates/hol/floatRound.art
report ../build/certificates/hol/floatWord.art
report ../build/certificates/hol/floatOps.art
report ../build/certificates/hol/endToEnd.art
