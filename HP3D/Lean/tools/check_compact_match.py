"""Check the five domain constraints on arcs and the high match bound at rational vertices."""

from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import re

import fourth_run_profile

if not __debug__:
    raise RuntimeError("Enable assertions")


def check_domain():
    source = Path(__file__).resolve().parents[1] / "HP3D" / "CompactDomain.lean"
    rows = re.findall(r"def (\w+) : Dual.Bound := ⟨.*?,(\d+),(0x[0-9a-f]+)⟩", source.read_text())
    potentials = {key: [int(raw, 16) >> (i * int(w)) & ((1 << int(w)) - 1)
                        for i in range(784)] for key, w, raw in rows}
    arcs = fourth_run_profile.graph()
    for tail, head, features in arcs:
        one, x, g, r, v = features[:5]
        assert one == 1
        actual = dict(longs=g-x-v, blocks=g-x-r, starts=1-g-r, supply=2*r-v, used=1-g-v)
        assert actual.keys() == potentials.keys()
        for key, delta in actual.items():
            assert delta >= potentials[key][head] - potentials[key][tail]
    print(f"{len(arcs)} arcs checked for all five count inequalities")


def meet(rows):
    mat = [list(r) for r in rows]
    for j in range(4):
        i = next((i for i in range(j, 4) if mat[i][j]), None)
        if i is None:
            return None
        mat[i], mat[j] = mat[j], mat[i]
        pivot = mat[j][j]
        mat[j] = [a/pivot for a in mat[j]]
        for i in range(4):
            if i != j:
                mat[i] = [a-mat[i][j]*b for a, b in zip(mat[i], mat[j], strict=True)]
    return [-row[-1] for row in mat]


def test(x, g, r, v, h):
    a = Q(3, 4)*(5*h-g/2-Q(3, 4)*(r+x+v)-(57*(x+v)-69*r-12*g)/5876)+h/100000
    return (x, g-x-r, h-g-r, g-x-v, 2*r-v, h-g-v, v-Q(178, 1000)*h,
            a-(744*h-138*g-145*r)/200, a-(720*h-75*g-112*r)/200,
            Q(92, 1000)*h-x, g+v-Q(356, 1000)*h,
            Q(7, 2)*h+g-a-9*(Q(92, 1000)*(g+v)-Q(356, 1000)*(Q(92, 1000)*h-x)))


def vertices():
    columns = [test(*(Q(i == j) for j in range(5))) for i in range(5)]
    rows = list(zip(*columns, strict=True))
    checks = set()
    for indices in combinations(rows[:9], 4):
        pt = meet(indices)
        if pt is None:
            continue
        val = test(*pt, Q(1))
        if min(val[:9]) >= 0:
            assert min(val[9:]) >= 0
            checks.add(tuple(pt))
    assert checks
    print(f"{len(checks)} vertices checked, smallest linear margin",
          min(test(*pt, Q(1))[-1] for pt in checks))


if __name__ == "__main__":
    check_domain()
    vertices()
