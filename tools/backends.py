#!/usr/bin/env python3
"""Checks that backends.txt says what the Portability table of docs/roadmap.md says: each tier has the same targets, in the same order,
and each module of backends.txt is one that docs/design/instructions.md#modules lists.

usage: backends.py
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TIERS = {"Proved and tested": "proved", "Proved, direct backend": "proved-direct",
         "Proved through CakeML": "proved-cakeml",
         "CakeML has a backend, not built yet": "cakeml-unbuilt", "Tested, not proved": "tested", "No CakeML backend": "none"}


def main():
    bad = []
    targets, modules, names = {}, [], set()
    for n, line in enumerate(open(os.path.join(ROOT, "backends.txt"), encoding="utf-8"), 1):
        words = line.split()
        if not words or words[0].startswith("#"):
            continue
        if words[0] == "target" and len(words) >= 5:
            name, tier, built, label = words[1], words[2], words[3], " ".join(words[4:])
            if tier not in TIERS.values() or name in names:
                bad.append(f"backends.txt:{n}: {name}: no such tier, or the name is there twice: {tier}")
            names.add(name)
            targets.setdefault(tier, []).append(label)
        elif words[0] == "module" and len(words) == 2:
            modules.append(words[1])
        else:
            bad.append(f"backends.txt:{n}: not a target or a module line: {line.strip()}")
    roadmap = open(os.path.join(ROOT, "docs", "roadmap.md"), encoding="utf-8").read()
    part = roadmap.split("## Portability", 1)[1].split("\n## ", 1)[0]
    rows = re.findall(r"(?m)^\| ([^|]+?) \| ([^|]+?) \| [^|]*\|$", part)
    table = {}
    for tier, cell in rows:
        if tier in ("Tier", "---") or tier.startswith("-"):
            continue
        if tier not in TIERS:
            bad.append(f"docs/roadmap.md: a tier that backends.py does not know: {tier}")
            continue
        table[TIERS[tier]] = [t.strip() for t in cell.split(",")]
    for tier in sorted(set(table) | set(targets)):
        if table.get(tier, []) != targets.get(tier, []):
            bad.append(f"tier {tier}: the roadmap has {table.get(tier, [])}, and backends.txt {targets.get(tier, [])}")
    design = open(os.path.join(ROOT, "docs", "design", "instructions.md"), encoding="utf-8").read()
    listed = re.findall(r"(?m)^\| `(\w+)` \|", design.split("### Modules", 1)[1].split("\n#", 1)[0])
    if modules != listed:
        bad.append(f"modules: instructions.md lists {listed}, and backends.txt {modules}")
    for b in bad:
        print(b)
    print(f"backends: {sum(map(len, targets.values()))} targets in {len(targets)} tiers, and {len(modules)} modules, as the roadmap has them"
          if not bad else f"{len(bad)} are wrong")
    sys.exit(1 if bad else 0)


main()
