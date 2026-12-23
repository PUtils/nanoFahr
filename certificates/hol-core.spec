# The HOL4-library prefix shared by every repository stream: OpenTheory's base library, then HOL4's base library, its
# integers, words and strings, and the rest of what hol/ uses that needs no reals. Each bridge proves, from what comes before
# it, what the articles after it assume and nothing before proves (certificates/bridge.sh writes its rounds). A repository
# stream `include`s this, then reports its own theories (and adds the reals/floats only if it needs them: see hol.spec).
# certificates/chain.py reads this; paths are relative to this file, $HOLOTDIR and $OPENTHEORY_DATA from the environment.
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
# The rest of what hol/ uses that needs no reals.
interpretation? ../build/certificates/bridge3/bridge.int
bridge ../build/certificates/bridge3
articles hol-upper-b.txt
