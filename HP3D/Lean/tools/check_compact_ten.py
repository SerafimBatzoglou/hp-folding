"""Standalone arc and polynomial checks for the ten-product bound."""

from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path
import re

import fourth_run_profile
import window_sheet

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[1] / "HP3D"


def check_arcs():
    rows = re.findall(r"def (\w+) : Dual.Bound := ⟨.*?,(\d+),(0x[0-9a-f]+)⟩",
                      (ROOT / "CompactNeighbors.lean").read_text())
    pot = {n: [int(d, 16) >> (i*int(w)) & ((1 << int(w))-1) for i in range(784)]
           for n, w, d in rows}
    assert len(pot) == 8
    arcs = fourth_run_profile.graph()
    for i, j, z in arcs:
        assert z[0] == 1
        mu = z[2]+z[4]
        for offset, suff in ((0, "L"), (286, "R")):
            price = {"pairs": z[offset+27]-mu+z[3],
                     "clear": z[offset+33]+mu+z[3]-1,
                     "blank": z[offset+41]+mu-1,
                     "follow": z[offset+39]-z[offset+61]}
            for name, value in price.items():
                t = pot[name+suff]
                assert t[j]-t[i] <= value
    print("Checked 8 prices on", len(arcs), "arcs")


def check_products():
    table = (ROOT / "CompactTen.lean").read_text()
    ten = literal_eval(table.split("def ten : List Row := ")[1].split("theorem pick")[0])
    want = Counter()
    for i, j in ((0, 286), (286, 0)):
        want[tuple(sorted([i+26, j+27]))] += 36
        for c, k in ((16, i+29), (36, i+61)):
            want[tuple(sorted([k, i+33, j+29]))] += c
            want[tuple(sorted([k, i+41, j+39]))] += c
    assert len(ten) == len(want) == 10
    for c, key in ten:
        assert want.pop(tuple(key)) == c
        match = [(a, t) for a, t in window_sheet.terms() if a > 0 and sorted(t) == key]
        assert len(match) == 1 and match[0][0] == 18
        if c == 16:
            # Check the entire group of losses already reserved against this donor.
            raw = (ROOT / "CompactReduction.lean").read_text()
            buckets = raw.split("def buckets")[1].split("def losses")[0]
            charges, = [q for k, b, q in map(literal_eval, re.findall(r"⟨(.*?)⟩", buckets))
                        if k == key and b == 18]
            assert sum(x[0] for x in charges) == 20
        else:
            assert c == 36
    print("Checked the coefficients of ten retained products")


def solve(matrix):
    """Return the weights of the columns matching the last column."""
    n = len(matrix[0])-1
    for i in range(n):
        k = next(k for k in range(i, len(matrix)) if matrix[k][i])
        matrix[i], matrix[k] = matrix[k], matrix[i]
        pivot = matrix[i][i]
        matrix[i] = [v/pivot for v in matrix[i]]
        for j, r in enumerate(matrix):
            if j != i and r[i]:
                matrix[j] = [a-r[i]*b for a, b in zip(r, matrix[i], strict=True)]
    assert all(not any(row) for row in matrix[n:])
    return [r[-1] for r in matrix[:n]]


def check_polynomials():
    source = (ROOT / "CompactThree.lean").read_text()
    blocks = source.split("· linarith only [")[1:]
    assert len(blocks) == 3
    for idx, block in enumerate(blocks):
        deg = 2 if idx < 2 else 3
        support = [[int(j) for j in re.findall("a([1-9])", row)]
                   for row in block.split("]")[0].split(",")]
        assert all(1 <= len(s) <= deg for s in support)
        matrix = []
        # Unisolvent integer simplex of order deg in the four variables.
        for pt in combinations_with_replacement(range(5), deg):
            x, g, r, v = (Q(pt.count(i)) for i in range(1, 5))
            mu = g+v
            a = Q(3, 4)*(5-g/2-Q(3, 4)*(r+x+v)-(57*(x+v)-69*r-12*g)/5876)+Q(1, 100000)
            forms = [Q(1), x, g-v-x, 2*r-v, 1-g-r, g-x-r, 1-mu,
                     a-(744-138*g-145*r)/200, a-(720-75*g-112*r)/200, v-Q(163, 1000)]
            val = Q(7, 2)+g-a-9*mu*x
            val += (mu*x, Q(9, 4)*x*(mu-r), Q(13, 2)*x*x*(2-2*mu-r))[idx]
            row = [Q(1)]
            for s in support:
                entry = Q(1)
                for j in s:
                    entry *= forms[j]
                row.append(entry)
            matrix.append(row+[val])
        weights = solve(matrix)
        assert min(weights) >= 0 and weights[0] > 0
        print("Price", idx+1, "has", len(weights), "nonnegative coefficients, margin", weights[0])


if __name__ == "__main__":
    check_arcs()
    check_products()
    check_polynomials()
