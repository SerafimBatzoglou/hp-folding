"""Compare the strip program against the optima from exact.cpp."""

import sys
from pathlib import Path
from collections import Counter
from fractions import Fraction
from solve import best, score


def run(n):
    data = Path(f".scratch/table{n}").read_bytes()
    assert len(data) == (1 << n)
    dist = Counter()
    worst = ""
    low = Fraction(2)
    for m, opt in enumerate(data):
        word = "".join("H" if m >> i & 1 else "P" for i in range(n))
        walk = best(word)
        v = score(word, walk)
        # Independent index-based contact count.
        assert v == sum(
            word[i] == word[j] == "H" and abs(x - a) + abs(y - b) == 1
            for i, (x, y) in enumerate(walk)
            for j, (a, b) in enumerate(walk)
            if j >= i + 2
        )
        assert 8 * v >= 3 * opt, (word, v, opt)
        assert 0 <= v <= opt
        if not opt:
            continue
        rat = Fraction(v, opt)
        dist[rat] += 1
        if rat < low:
            low = rat
            worst = word
    print(
        n,
        sum(dist.values()),
        "with contacts. Worst",
        low,
        worst,
        "failures",
        sum(a for r, a in dist.items() if r < 3 / 8),
        flush=True,
    )


if __name__ == "__main__":
    for i in range(4, int(sys.argv[1]) + 1):
        run(i)
