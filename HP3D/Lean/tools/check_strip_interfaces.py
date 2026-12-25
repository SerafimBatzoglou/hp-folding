"""Additional audit of the old-to-dense joins, independent of the proof.

Count actual nearest neighbors in cubic coordinates. Check each old pair
against the worst independently chosen dense ends. Also check the masks
used to factor this calculation inside Lean. The three masks were found
by assigning links to endpoints with linear programming. No optimizer
is needed here or in the proof.
"""

import re
from functools import reduce
from operator import or_
from strip_lanes import ROOT, mask
from run_stacks_checks import hits, BAR
import crossing
import run_stacks

if not __debug__:
    raise RuntimeError("Enable assertions")


def panels():
    for _, _, _, pair in run_stacks.catalogue()[:723]:
        for x in pair:
            yield 1, tuple(sorted(x))
    for _, _, path, _ in crossing.paths():
        yield 3, tuple(sorted((x, y, z) for x, y, z in path if (x, y, 0) not in BAR))


def edge(p, top):
    n, a = p
    return tuple((x, y, 0) for x, y, z in a if z == (n - 1 if top else 0))


def main():
    original = list(panels())
    old = sorted(set(original))
    assert (len(original), len(old)) == (1490, 460)
    new = [tuple(sorted(p[3][0])) for p in run_stacks.catalogue()[723:]]
    assert len(new) == 47
    assert all(set(new[2]) <= set(a) or set(new[6]) <= set(a) for a in new)
    text = (ROOT / "Lean/HP3D/StripSplitMasks.lean").read_text()
    m, *betas = (int(s, 16) for s in re.findall(r"0x[0-9a-f]+", text))
    assert len(betas) == 3 and m == reduce(or_, (mask(a) for n, a in old))
    upper = dict(zip([428, 429, 462], betas))
    first = [edge(p, False) for p in old]
    last = [edge(p, True) for p in old]
    left = [min(hits(a, s) for s in new) for a in last]
    right = [min(hits(s, b) for s in new) for b in first]
    for k, (n, a) in enumerate(old):
        e = mask(a)
        assert sum(
            (e & (((m ^ upper.get(d, 0)) << (n * 429)) >> d)).bit_count()
            for d in [1, 33, 34, *upper]
        ) <= left[k]
        assert sum((e & b).bit_count() for b in betas) <= right[k]
    deficit = max(
        hits(x, y) - left[i] - right[j]
        for i, x in enumerate(last)
        for j, y in enumerate(first)
    )
    assert deficit == 0
    print(len(old) ** 2, "old mask pairs, maximum uncovered contacts", deficit)


if __name__ == "__main__":
    main()
