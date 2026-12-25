"""Decode the Lean input and check the 513 supports against a separate product expansion."""
from fractions import Fraction as Q
from pathlib import Path
import re

import fourth_run_profile
import paired_cubic
from paired_cubic_checks import expansion, retained

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[1]/"HP3D"
SCALE = 31289700000000000000000


def check(name, rows, graph, *, family="Paired", scale=SCALE, width=150, count=171):
    src = (ROOT/f"Compact{family}{name}.lean").read_text()
    tokens = re.findall(r"(?:\((\d+),|def streak := )Vector.signed (\d+) (\d+) (0x[0-9a-f]+)", src)
    columns = {}
    assert len(tokens) == width and len(rows) == count
    for label, k, b, x in tokens:
        l = int(label or "8")
        base = 2 ** (int(k)+1)
        val = int(x,16)
        assert l not in columns and 2*int(b) == base
        c = []
        for row in rows:
            val, digit = divmod(val, base)
            c.append(digit-int(b))
            assert Q(c[-1], scale) == row.get(l,0)
        assert not val
        columns[l] = c
    assert set().union(*(set(r) for r in rows)) <= columns.keys()
    assert sum(max(map(abs,c)) for c in columns.values()) < 2**86
    bank = [int(x,16) for x in re.findall("0x[0-9a-f]+", src.split("def bank")[1])]
    assert len(bank) == 784 and max(bank) < 2**(count*88)
    arcs = [(a,b,[j for j in columns if z[j]]) for a,b,z in graph]
    for i in range(count):
        phi = [(x >> (88*i)) % 2**88 for x in bank]
        assert max(phi) < 2**85
        for a,b,ids in arcs:
            assert phi[b]-phi[a] <= sum(columns[j][i] for j in ids)
    print(family+name, "matched all", count, "linear forms and", count*len(graph), "individual arc inequalities")


if __name__ == "__main__":
    _, near = retained()
    arcs = fourth_run_profile.graph()
    assert len(arcs) == 2621
    for label, (band, table) in zip("ABC", paired_cubic.read().items(), strict=True):
        check(label, expansion(band,table,near), arcs)
