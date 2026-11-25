# HOL4's base library, from HOL's three axioms: OpenTheory's base library, the bridge, then HOL4's articles of it.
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
interpretation? ../build/certificates/bridge/bridge.int
bridge ../build/certificates/bridge
articles hol-base.txt
