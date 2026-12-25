"""Test the physical offers against the original Python optimizer.

Extract masks and prices from Lean. For each entire offered block, require
one physical tile paying its price at the original recurrence, even if some
other tiling wins the DP. The special templates are checked separately.
"""
from collections import Counter
from itertools import product
import os
from pathlib import Path
import subprocess
import sys
from types import FunctionType

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import notched
import row_bands
import tiles

ALPHABET = (0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 15, 17, 18)
LONG = tuple(a for a in ALPHABET if a not in (0, 1))


def times(atoms):
    keep = [0]
    for a in atoms:
        if a in (0, 10):
            keep.append(keep[-1] + (2 if a == 0 else 4))
        else:
            k = a % 10
            keep.append(keep[-1] + (1 if k in (1, 4, 5, 8) else 3))
            for _ in range(2 if a >= 13 else int(k in (3, 5, 7, 8))):
                keep.append(keep[-1] + 2)
            keep.append(keep[-1] + (1 if k in (1, 6, 7, 8) else 3))
    return keep


def verify(atoms, table, price, key, stats):
    keep = times(atoms)
    ranks, codes = tiles.row(keep, 0)
    sites = [keep[r] for r in ranks]
    assert codes == [a % 10 for a in atoms]
    # The recurrence calls max once per suffix. Its last call is for
    # the whole row. A full-length choice then has zero suffix credit.
    offers = []

    def inspect(choice):
        offers[:] = choice
        return max(offers)

    f = tiles.optimize
    replay = FunctionType(f.__code__, dict(f.__globals__, max=inspect), argdefs=f.__defaults__)
    value, _ = replay(codes, returning=True, slabs=True, sites=sites, tight=True,
                      history=True, reset=True, exchange=True, adjacent=True, spaced=True,
                      notch=notched.Menu(sites, ranks, arches="bridge"), reprice=table)
    assert value >= price, (key, atoms, value, price)
    direct = [(g, t) for g, width, t in offers if width == len(atoms)]
    assert any(g >= price for g, _ in direct), (key, atoms, direct, price)
    stats[key] += 1


def specials():
    for a in ALPHABET:
        yield (10, 2, a), 15, "long"
        yield (2, 0, 2, a), 15, "across"
        for x, y in product((3, 13), repeat=2):
            yield (x, 10, y, a), 50, "spaced"
    for x, y in product((3, 13), (0, 1)):
        yield (x, y), 70, "pad"
    for x in (7, 17):
        yield (10, x, 1), 70, "seven"
    # Every one-atom long continuation, plus long and mixed tails.
    for gap in [(), *((x,) for x in LONG), LONG, (10,) * 50, LONG * 4]:
        for end in (0, 1):
            for a in (4, 5, 15):
                yield (a, *gap, end), 35, "lead"
            for b in ALPHABET:
                yield (2, b, *gap, end), 15, "join"
                if gap:
                    for a in (3, 13):
                        yield (b, a, *gap, end), 70, "delay"


def main():
    result = subprocess.run(["lake", "env", "lean", "-j2", "--run", "CheckIntervals.lean"],
                            cwd=HERE, env={**os.environ, "LEAN_NUM_THREADS": "2"},
                            capture_output=True, check=True, text=True)
    stats, seen = Counter(), set()
    for line in result.stdout.splitlines():
        l, h, k, price, regular, *masks = map(int, line.split())
        if not regular:
            continue
        seen.add((l, h, k))
        table = row_bands.TABLES[2*l + h]
        choices = [[a for a in ALPHABET if m >> (0 if a == 10 else a) & 1] for m in masks]
        assert all(choices)
        for atoms in product(*choices):
            verify(atoms, table, price, k, stats)
    assert len(seen) == 4 * 67
    print("fixed", sum(stats.values()), "regular rules", len(stats))
    stats.clear()
    for table in row_bands.TABLES:
        for atoms, u, key in specials():
            verify(atoms, table, table[u], key, stats)
    print("special", sum(stats.values()), dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The regression requires assertions")
    main()
