"""Rational checks of the 24-term comparison and each of its four price proofs."""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import re

from check_compact_ten import ROOT, solve
import fourth_run_profile
import window_sheet

if not __debug__:
    raise RuntimeError("Enable assertions")


def graph():
    rows = re.findall(r"def (\w+) : Dual.Bound := ⟨.*?,(\d+),(0x[0-9a-f]+)⟩",
                      (ROOT / "CompactSlots.lean").read_text())
    pot = {n: [int(d, 16) >> (i*int(w)) & ((1 << int(w))-1) for i in range(784)]
           for n, w, d in rows}
    assert len(pot) == 8
    arcs = fourth_run_profile.graph()
    for i, j, z in arcs:
        t = z[2]+z[4]-z[3]
        for k, name in ((0, "L"), (286, "R")):
            price = dict(step=z[k+64]+z[k+27]-t-z[k+61], right=z[k+32]-t,
                         tail=z[k+42]-z[k+61], split=z[k+30]+z[k+60]+z[k+61]-z[k+29])
            for label, value in price.items():
                d = pot[label+name]
                assert d[j]-d[i] <= value
    print("Checked 8 additional prices on", len(arcs), "arcs")


def donors():
    original = Counter((c, tuple(sorted(t))) for c, t in window_sheet.terms())
    groups = (ROOT / "CompactReduction.lean").read_text().split("def buckets")[1].split("def losses")[0]
    credits = {}
    for keys, price, debits in map(literal_eval, re.findall(r"⟨(.*?)⟩", groups)):
        original[price, tuple(keys)] -= 1
        credits[tuple(keys)] = 500*price
        for d, index, rest in debits:
            assert index in (29, 315)
            original[-d, tuple(sorted(keys+[index]+rest))] -= 1
            credits[tuple(keys)] -= 73*d
    for (c, key), val in original.items():
        assert val >= 0
        if val and c > 0:
            assert val == 1 and key not in credits
            credits[key] = c*500
    assert len(credits) == 312 and min(credits.values()) > 0
    raw = (ROOT / "CompactTwentyFour.lean").read_text().split("def rows : List Row := ")[1]
    entries = literal_eval(raw.split("set_option")[0].strip())
    out = {tuple(k): c for c, k in entries}
    assert len(out) == len(entries) == 24
    for i, j in ((0, 286), (286, 0)):
        keys = [[i+26, j+27], [i+26, i+41, j+64], [i+29, i+32, j+29], [i+32, i+42, j+42]]
        for k in (29, 30, 60, 61):
            keys.extend([[i+33, j+29, i+k], [i+41, j+39, i+k]])
        for k in keys:
            t = tuple(sorted(k))
            assert out.pop(t) == credits[t]
    assert not out
    print("Checked all 24 products with the revised reserves")


def coefficients():
    source = (ROOT / "CompactFourPrices.lean").read_text()
    blocks = source.split("· linarith only [")[1:]
    assert len(blocks) == 4
    for idx, block in enumerate(blocks):
        support = [[int(j) for j in re.findall("a([1-9])", row)]
                   for row in block.split("]")[0].split(",")]
        assert all(1 <= len(s) <= 3 for s in support)
        table = []
        for point in combinations_with_replacement(range(5), 3):
            x, g, r, v = (Q(point.count(i)) for i in range(1, 5))
            mu = g+v
            a = Q(3, 4)*(5-g/2-Q(3, 4)*(r+x+v)-(57*(x+v)-69*r-12*g)/5876)+Q(1, 100000)
            forms = [Q(1), x, g-v-x, 2*r-v, 1-g-r, g-x-r, 1-mu,
                     a-(744-138*g-145*r)/200, a-(720-75*g-112*r)/200, v-Q(7, 50)]
            t = mu-r
            b = 1-mu
            k = Q(153, 50)
            prices = (
                2*mu*x+x*x*(2*k*(b-r)+t),
                Q(9, 4)*x*(t+b*x),
                mu*x+x*x*((2*k+1)*(b-r)+k*b+t),
                2*x*x*((k+1)*(2*b-r)+t),
            )
            val = Q(7, 2)+g-a-9*x*mu+prices[idx]
            row = [Q(1)]
            for s in support:
                entry = Q(1)
                for j in s:
                    entry *= forms[j]
                row.append(entry)
            table.append(row+[val])
        weights = solve(table)
        assert min(weights) >= 0 and weights[0] > 0
        print(idx+1, len(weights), "nonnegative weights, margin", weights[0])


if __name__ == "__main__":
    graph()
    donors()
    coefficients()
