"""Check every #print axioms report from Audit.lean in source order.

Run after lake build. The independent Lean allowlist in AuditTheorem.lean
checks the main theorem directly. This additional audit also covers the
intermediate declarations in the chronological proof record.
"""

import os
from pathlib import Path
import re
import subprocess
from collections import Counter

ALLOWED = frozenset(["propext", "Classical.choice", "Quot.sound"])
SOURCE = Path(__file__).with_name("Audit.lean")
REPORT = re.compile(
    r"^'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
    re.MULTILINE,
)


def check(output):
    names = [
        "SquareFold." + x
        for x in re.findall(r"^#print axioms (.+)$", SOURCE.read_text(), re.M)
    ]
    if (
        not names
        or names[-1] != "SquareFold.beyond_one_third"
        or len(names) != len(set(names))
    ):
        raise ValueError("Missing final theorem, empty or duplicate audit requests")
    seen = REPORT.findall(output)
    if len(names) != len(seen):
        raise ValueError(f"Expected {len(names)} reports, received {len(seen)}")
    counts = Counter()
    for expected, (actual, raw) in zip(names, seen, strict=True):
        if expected != actual:
            raise ValueError(f"Expected {expected}, received {actual}")
        axioms = frozenset(raw.split(", ")) if raw else frozenset()
        if unexpected := axioms - ALLOWED:
            raise ValueError(f"{actual} uses unexpected axioms {sorted(unexpected)}")
        counts[tuple(sorted(axioms))] += 1
    return counts


def main():
    out = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-DautoImplicit=false",
            "-DwarningAsError=true",
            "-M8192",
            SOURCE.name,
        ],
        cwd=SOURCE.parent,
        env=dict(os.environ, LEAN_NUM_THREADS="1"),
        stdout=subprocess.PIPE,
        text=True,
    )
    if out.returncode:
        print(out.stdout)
        out.check_returncode()
    counts = check(out.stdout)
    print(sum(counts.values()), "distinct declarations passed")
    for names, n in sorted(counts.items()):
        print(n, ", ".join(names) if names else "(no axioms)")


if __name__ == "__main__":
    main()
