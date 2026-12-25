"""Count runs of four H's or more alongside all fourth-group charges."""
from collections import defaultdict
from itertools import groupby, product
from random import Random

import fourth_group_profile as groups
import window_sheet

LONG = 301
assert all(LONG not in js for _, js in window_sheet.terms())


def graph(audit=False):
    original, *_ = groups.graph(True)
    extended = []
    for u, v, w in original:
        z = bytearray(w)
        assert not z[LONG]
        z[LONG] = bool(v[-1][0]) and not any(a[0] for a in v[-4:-1])
        extended.append((u, v, bytes(z)))
    small, colors = window_sheet.minimize(extended)
    final, _ = window_sheet.remember(small)
    if audit:
        return extended, colors, small, final
    return final


def check():
    from window_sheet_checks import annotate
    large, colors, small, edges = graph(True)
    arcs = defaultdict(set)
    expected = defaultdict(set)
    for a, b, w in large:
        arcs[a].add((colors[b], w))
    for i, j, w in small:
        expected[i].add((j, w))
    for v, row in arcs.items():
        assert row == expected[colors[v]]
    print(len(set(colors.values())), len(small), len({i for i, _, _ in edges}), len(edges))
    lookup = {(u, v[-1]): w for u, v, w in large}
    rng = Random(273)
    tests = 0
    for n in range(9):
        for digits in product(range(3), repeat=n):
            seq = list(digits)+[1]
            if n == 8:
                seq.extend(rng.choices([0, 1, 2], weights=[6, 2, 2], k=40))
                seq.append(1)
            path = annotate(seq)
            path = (path*6)[-6:]+path
            charges = [lookup[path[j-6:j], path[j]] for j in range(6, len(path))]
            lengths = [len(list(xs)) for zero, xs in groupby(seq, lambda t: not t) if zero]
            assert sum(c[3]-c[7] for c in charges) == sum(x >= 2 for x in lengths)
            assert sum(c[LONG] for c in charges) == sum(x >= 3 for x in lengths)
            tests += 1
    print(tests, 'paired run-count checks')


if __name__ == '__main__':
    check()
