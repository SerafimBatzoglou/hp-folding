"""Stress-test printed single-order leaves with mixed short and long gaps.

The default replay takes all free gaps short or all free gaps long.
Here each changeable gap is also extended alone, followed by alternating
sets of changes. Does not run any of the search code.
"""

from collections import Counter
from pathlib import Path
import argparse
from replay_books import check
from replay_sheets import fixed
from replay_rich import rich


def audit(files):
    assert __debug__
    totals = Counter()
    hist = Counter()

    def mixed(word, marked, steps, target):
        n = len(word)
        small = [1 + (ch == word[(j + 1) % n]) for j, ch in enumerate(word)]
        lo = [marked.get(j, s) for j, s in enumerate(small)]
        free = [j for j, s in enumerate(small) if j not in marked or marked[j] > s]
        assert all(v in (s, s + 2) for v, s in zip(lo, small, strict=True))

        def trial(indices):
            gaps = lo.copy()
            for j in indices:
                gaps[j] += 2
            assert max(gaps) > 1
            value = check(gaps, steps)
            assert value >= target, (word, marked, gaps, steps, target, value)
            hist[value - target] += 1

        for j in free:
            trial([j])
            totals["single"] += 1
        for parity in (0, 1):
            selection = free[parity::2]
            if len(selection) >= 2:
                trial(selection)
                totals["alternating"] += 1

    for file in files:
        with file.open() as inp:
            for line in inp:
                if line.startswith("theorem link"):
                    m, t, a, b = map(int, line.split(" : Range ")[1].split()[:4])
                elif line.startswith("    (tree := "):
                    rich(m, t, a, b, line, totals, mixed)
                elif line.startswith("    (ticket := .packed "):
                    fixed(m, t, a, b, line, totals, mixed)

    assert totals["fixed"] and totals["single"]
    assert sum(hist.values()) == totals["single"] + totals["alternating"]
    print(dict(totals))
    print(
        "additional draws",
        sum(hist.values()),
        "margin histogram",
        dict(sorted(hist.items())),
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", type=Path, nargs="+")
    audit(p.parse_args().files)
