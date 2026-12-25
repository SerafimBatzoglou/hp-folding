"""Reproduce the periodic example from the printed polynomial and windows.csv.

This script needs only the files in the source bundle and Python 3.10 or newer.
It evaluates the asymptotic sheet estimate, not the optimal score of a fold.
"""
import csv
import re
from collections import Counter
from fractions import Fraction as F
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def transpose(j):
    if 24 <= j < 596:
        return j + (286 if j < 310 else -286)
    assert 596 <= j < 780
    return j + (92 if j < 688 else -92)


def polynomial():
    entries = re.findall(r"\$(-?\d+)(\^\{\*\})?\$ & (\d+(?:,\d+)+)",
                         (HERE / "polynomial.tex").read_text())
    assert len(entries) == 174
    terms = []
    for coeff, star, fields in entries:
        indices = tuple(map(int, fields.split(",")))
        other = tuple(sorted(map(transpose, indices)))
        assert (indices == other) == bool(star)
        terms.append((int(coeff), indices))
        if not star:
            terms.append((int(coeff), other))
    assert len(set(terms)) == len(terms) == 346
    return terms


def example():
    cycle = (7, 13, 1, 10, 7, 3, 3)
    rows = {cycle[i:] + cycle[:i] for i in range(7)}
    counts = Counter()
    with (HERE / "windows.csv").open() as inp:
        data = csv.reader(inp)
        next(data)
        for row in data:
            window = tuple(map(int, row[:7]))
            if window in rows:
                counts.update(map(int, row[-1].split()))
                rows.remove(window)
    assert not rows

    def z(j):
        return F(counts[j], 7)

    assert [z(i) for i in (24,25,28,310,311,314)] == [F(1,7), F(5,7), 0] * 2
    prices = Counter()
    for c, indices in polynomial():
        prices[len(indices)] += F(c, 8) * prod(map(z, indices))
    assert prices == {2: -F(4,7), 3: F(33,343), 4: F(3,343), 5: F(9,16807)}
    full = F(7,2) + F(4,7)
    target = F(3,4) * (29380 - F(4*2926 + 2*4338 + 2*4464, 7)) / 5876 + F(1,100000)
    simple = full - 9*z(24)*z(25)
    assert simple == F(309,98) < target < full + prices[2]
    total = full + sum(prices.values())
    assert total == F(121195,33614)
    print(f"Simple estimate  {simple} = {float(simple):.6f} (rounded)")
    print(f"Target           {target} = {float(target):.6f} (rounded)")
    for d in range(2,6):
        print(f"Degree {d}         {prices[d]}")
    print(f"Sheet estimate   {total} = {float(total):.6f} (rounded)")


if __name__ == "__main__":
    example()
