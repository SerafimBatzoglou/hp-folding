"""Independent checks on the graph and monomials for the reduced savings."""

from ast import literal_eval
from collections import Counter
from pathlib import Path
import re

import fourth_run_profile
import window_sheet

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[1] / "HP3D"


def verify_graph():
    arcs = fourth_run_profile.graph()
    marks = (ROOT / "CompactHalves.lean").read_text()
    for k, d in zip((29, 315), re.findall("0x[0-9a-f]+", marks), strict=True):
        tails = {u for u, v, b in arcs if b[k]}
        heads = {v for u, v, b in arcs if b[k]}
        assert heads.isdisjoint(tails)
        assert sum(1 << v for v in heads) == int(d, 16)
    rows = re.findall(
        r"def p(\d+) : Dual.Bound := ⟨.*?,(\d+),(0x[0-9a-f]+)⟩",
        (ROOT / "CompactPrices.lean").read_text(),
    )
    assert {int(i) for i, _, _ in rows} == {24, 28, 310, 314, 25, 311}
    for index, w, d in rows:
        k = int(index)
        val = [(int(d, 16) >> (int(w) * a)) % (2 ** int(w)) for a in range(784)]
        for u, v, b in arcs:
            expected = b[2] + b[4] if k in (25, 311) else b[1]
            assert b[k] + val[v] <= expected + val[u]
    run = re.findall(
        r"def (\w+) : Dual.Bound := ⟨(\[.*?\]),(\d+),(0x[0-9a-f]+)⟩",
        (ROOT / "CompactRun.lean").read_text(),
    )
    assert {n for n, _, _, _ in run} == {"n", "m", "u", "w", "v", "vR"}
    for name, form, w, d in run:
        coefficients = literal_eval(form)
        val = [(int(d, 16) >> (int(w) * a)) % (2 ** int(w)) for a in range(784)]
        for u, v, b in arcs:
            residual = val[u] - val[v] + sum(c * b[j] for c, j in coefficients)
            assert residual >= 0
            if name in ("n", "m", "u", "w"):
                assert residual == 0
    print(len(arcs), "arcs checked for two run counts and twelve column comparisons")


def verify_terms():
    rows = Counter((c, tuple(sorted(l))) for c, l in window_sheet.terms())
    assert rows.total() == 346
    text = (
        (ROOT / "CompactReduction.lean")
        .read_text()
        .split("def buckets")[1]
        .split("def losses")[0]
    )
    count = 0
    for raw in re.findall(r"⟨(.*?)⟩", text):
        core, p, charges = literal_eval(raw)
        rows[p, tuple(core)] -= 1
        residual = 2 * p
        for w, i, extra in charges:
            assert w > 0 and i in (29, 315)
            rows[-w, tuple(sorted(core + [i] + extra))] -= 1
            residual -= w
            count += 1
        assert residual > 0
    assert min(rows.values()) == 0 and count == 30
    left = [(k, l) for (k, l), n in rows.items() if k < 0 and n]
    assert sorted(left) == sorted(
        [(-28, (24, 311)), (-28, (25, 310)), (-8, (28, 311)), (-8, (25, 314))]
    )
    assert rows.total() == 302
    print(count, "higher-order losses absorbed, 312 positive terms retained")


if __name__ == "__main__":
    verify_graph()
    verify_terms()
