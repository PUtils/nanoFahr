#!/usr/bin/env python3
"""Fails unless the C proofs rest on exactly the axioms VST is known to need.

An unfinished proof shows up here as an extra axiom, so this also catches an Admitted
anywhere under all_functions_correct.

usage: check_c_axioms.py ASSUMPTIONS.txt
"""

import re
import sys

ALLOWED = {
    "ClassicalDedekindReals.sig_not_dec",
    "ClassicalDedekindReals.sig_forall_dec",
    "prop_ext",
    "functional_extensionality_dep",
    "Classical_Prop.classic",
    "Ensembles.Extensionality_Ensembles",
}


def main():
    with open(sys.argv[1]) as f:
        text = f.read()
    if "Axioms:" not in text and "Section Variables:" not in text and "Closed under" not in text:
        print(f"FAIL check-c-axioms: no Print Assumptions output in {sys.argv[1]}")
        return 1
    block = text.split("Axioms:", 1)[1] if "Axioms:" in text else ""
    found = set(re.findall(r"^([A-Za-z_][\w.']*) :", block, flags=re.M))
    extra = sorted(found - ALLOWED)
    if extra:
        print(f"FAIL check-c-axioms: unexpected axioms: {extra}")
        return 1
    print(f"PASS check-c-axioms: {len(found)} axioms, all of them VST's known foundations, no admits")
    return 0


if __name__ == "__main__":
    sys.exit(main())
