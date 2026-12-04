# The whole certificate: hol.spec's stream, then Pancake's semantics, its properties and its parser, the CakeML theories hol/vm
# is stated in. Not hol/vm itself: docs/design/certificates.md says why. certificates/chain.py reads this; paths are relative to
# this file, $HOLOTDIR, $OPENTHEORY_DATA and $CAKEMLOTDIR from the environment.
include hol.spec
# The rest of HOL4's library they use: finite maps, sptree, lazy lists, and from HOL4's examples the machine-code Hoare logic, PEGs,
# balanced_map and lprefix_lub.
interpretation? ../build/certificates/bridge8/bridge.int
bridge ../build/certificates/bridge8
articles pancake-lib.txt
# The CakeML theories Pancake rests on, from a copy of CakeML built under HOL4's logging kernel ($CAKEMLOTDIR).
interpretation? ../build/certificates/bridge9/bridge.int
bridge ../build/certificates/bridge9
articles pancake-cakeml.txt
# Pancake's semantics, behind a bridge of its own: its script uses theorems HOL4 derives when it needs them (such as a datatype's
# case elimination, or its size equations in another form), which that bridge proves from the theorems the articles above export.
interpretation? ../build/certificates/bridge10/bridge.int
bridge ../build/certificates/bridge10
reports pancake-sem.txt
# Its properties and its parser behind another: what they derive of the semantics' own datatypes, from what panSem's article exports.
interpretation? ../build/certificates/bridge11/bridge.int
bridge ../build/certificates/bridge11
reports pancake-props.txt
