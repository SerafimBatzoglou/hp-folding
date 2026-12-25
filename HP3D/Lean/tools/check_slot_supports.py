"""Read the six emitted Lean modules and replay every potential without lane packing."""
from ast import literal_eval
from fractions import Fraction as Q
from pathlib import Path
import re

import fourth_run_profile
import slot_cubic as slot
from slot_cubic_checks import LOCAL, expansion

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[1]/"HP3D"
SCALE = 29967600000000000000000


def check(name, rows, graph):
    src = (ROOT/f"CompactSlot{name}.lean").read_text()
    keys = re.findall(r"\((\d+),Merge.readVector (\[.*?\])\)", src)
    columns = {int(k): literal_eval(s) for k,s in keys}
    assert columns.keys() == set().union(*(set(row) for row in rows))
    assert len(columns) == len(keys) and len(rows) == 78
    for j, vals in columns.items():
        assert len(vals) == 78 and all(Q(c, SCALE) == r.get(j, 0) for c,r in zip(vals,rows))
    assert sum(max(map(abs,c)) for c in columns.values()) < 2**86

    def mirror(j):
        if j in LOCAL:
            return j+286
        return j-286 if j-286 in LOCAL else j

    for rev in [False, True]:
        text = (ROOT/f"CompactSlot{name}Rev.lean").read_text() if rev else src
        digits = list(map(lambda t: int(t,16), re.findall("0x[0-9a-f]+", text)))
        assert len(digits) == 784 and max(digits) < 2**(78*88)
        prices = [[x >> (88*i) & (2**88-1) for x in digits] for i in range(78)]
        assert max(map(max,prices)) < 2**85
        keys = {j:mirror(j) if rev else j for j in columns}
        arcs = [(a,b,[j for j,k in keys.items() if z[k]]) for a,b,z in graph]
        for i, phi in enumerate(prices):
            for a,b,ids in arcs:
                assert phi[b]-phi[a] <= sum(columns[j][i] for j in ids)
    print(name, "matched all linear forms and", 156*len(graph), "individual arc inequalities")


if __name__ == "__main__":
    tables = slot.read()
    arcs = fourth_run_profile.graph()
    assert len(arcs) == 2621
    for label, a, b in zip("ABC", slot.EDGES[:-1], slot.EDGES[1:], strict=True):
        check(label, expansion(a,b,tables[a]), arcs)
