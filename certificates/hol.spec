# hol/'s theories, from HOL's three axioms: OpenTheory's base library and reals, HOL4's library from its articles, and the
# articles of hol/'s theories (certificates/articles.sh writes them). Each bridge proves, from what comes before it, what the
# articles after it assume and nothing before proves (certificates/bridge.sh writes its rounds). certificates/chain.py reads
# this; paths are relative to this file, $HOLOTDIR and $OPENTHEORY_DATA from the environment.
package $OPENTHEORY_DATA bool
package $OPENTHEORY_DATA unit
package $OPENTHEORY_DATA function
package $OPENTHEORY_DATA pair
package $OPENTHEORY_DATA natural
package $OPENTHEORY_DATA set
package $OPENTHEORY_DATA relation
package $OPENTHEORY_DATA sum
package $OPENTHEORY_DATA option
package $OPENTHEORY_DATA list
interpretation $HOLOTDIR/src/opentheory/hol4.int
rename HOL4.bool_defs.LET HOL4.bool.LET
rename HOL4.bool_defs.literal_case HOL4.bool.literal_case
rename HOL4.bool_defs.IN HOL4.bool.IN
rename HOL4.bool_defs.TYPE_DEFINITION HOL4.bool.TYPE_DEFINITION
rename HOL4.bool_defs.ARB HOL4.bool.ARB
# HOL4's base library: bool to lists and numbers.
interpretation? ../build/certificates/bridge/bridge.int
bridge ../build/certificates/bridge
articles hol-base.txt
# Its integers, words and strings.
interpretation? ../build/certificates/bridge2/bridge.int
bridge ../build/certificates/bridge2
articles hol-upper-a.txt
# The rest of what hol/ uses, then hol/'s theories that need no reals.
interpretation? ../build/certificates/bridge3/bridge.int
bridge ../build/certificates/bridge3
articles hol-upper-b.txt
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
