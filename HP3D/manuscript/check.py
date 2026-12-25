"""Check Section 6.11 against the unified TeX sources and public Lean data."""
import itertools
import re
import sys
from collections import Counter
from pathlib import Path

import example
import tables

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PAPER = ROOT.parent / "paper" / "source" / "fcc"
sys.path.insert(0, str(ROOT / "Lean" / "tools"))
import check_k11 as corner

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def read(file):
    return (PAPER/file if file.endswith(".tex") else HERE/file).read_text()


def compare_tables():
    # The two versions have different margins, references and line spacing.
    for file in ["polynomial.tex", "directions.tex"]:
        def rows(source):
            return [line.strip() for line in source.splitlines() if "&" in line]
        combined = rows(read(file))
        assert combined and combined == rows((HERE/file).read_text()), file
    print("Both published tables match the generated data")


def check_prices():
    fees = re.findall(r"([BCE]\d+)&\s*(-?\d+)", read("appendix.tex"))
    assert len(fees) == len(corner.prices) == 162
    assert {(key[0], tuple(map(int, key[1:]))): int(price)
            for key, price in fees} == corner.prices
    source = read("../Lean/HP3D/CoreBand.lean").split("def offer :")[1].split("| _")[0]
    expected = dict(re.findall(r"\| (\d+) => (.*)", source))
    expected[r"\star"] = read("../Lean/HP3D/LowMatch.lean").split("def mix (z : Stats) := ")[1].splitlines()[0]
    del expected["32"]  # used only as a case split
    found = {}
    for line in read("profiles.tex").splitlines():
        m = re.match(r"(\d+)&\$(.*?)\$&(\d+)&", line)
        if m:
            i, num, den = m.groups()
            found[i] = f"({num})/{den}"
        elif line.startswith("$") and line.count(" & ") == 6:
            i, *args = line.replace("$", "").rstrip("\\").split(" & ")
            found[i] = "returnPrice " + " ".join(args)
    for i, val in expected.items():
        target = val.replace("z.", "").replace("*", "")
        if "returnPrice" in target:
            target = target.replace("(", "").replace(")", "")
        assert found.get(i) == target, (i, found.get(i), target)
    assert set(found) == set(expected) and len(found) == 37
    print("162 boundary prices and 37 construction bounds matched")


def check_scans():
    alphabet, edges = tables.sheet.coupled_profile.edges()
    pairs = [(-1,-1), (-1,1), (0,-1), (0,0), (1,-1), (1,0), (1,1)]
    assert alphabet == [(g, a, b) for g in (0,1,2)
                        for a,b in (pairs if g != 1 else [(0,0)])]
    def allowed(left, right):
        g, a, b = left
        h, c, d = right
        eligible = {g,h} == {0,2}
        return ((a == 1) == (c == -1) and (b == 1) == (d == -1)
                and (eligible or (a != 1 and b != 1))
                and (not eligible or (a != 0 and d != 0)))
    assert set(edges) == {(i,j) for i in alphabet for j in alphabet if allowed(i,j)}
    def phi(x):
        return int(alphabet.index(x) in {1,10,12})
    for i,j in edges:
        g,a,b = i
        assert (g == 2 and a != 0) - (g == 2 and b != 0) == phi(j)-phi(i)
    print("43 transitions and the telescoping identity matched")


def check_line_count():
    # Translate the article's direct flag definitions into the integers
    # used by the independent, more economical star checker.
    D = corner.D
    crown = {p: frozenset({p} | corner.link[p]) for p in D}
    for p in D:
        assert Counter(len(crown[p] & crown[q]) for q in D-{p}) == {0:1, 1:4, 2:2, 3:4}
    def sub(p,q):
        return tuple(x-y for x,y in zip(p,q))
    traces = {d: [(sub(w,d),w) for w in D if sub(w,d) in D] for d in D}
    negative = {d: tuple(-x for x in d) for d in D}
    def incoming(o,d,u):
        return (negative[d] not in o and d not in u and
                all((v in o) == (w in u) for v,w in traces[d]))
    flags = []
    for face in corner.faces:
        for p,q,r in itertools.permutations(face):
            kept = (face,crown[p],crown[q],crown[r])
            d = sub(q,p)
            assert all((d in u) == (u == crown[q]) and
                       (negative[d] in u) == (u == crown[p]) for u in kept)
            assert sub(q,r) not in crown[p] and sub(p,r) not in crown[q]
            flags.append((kept,d,sub(q,r),sub(p,r)))
    assert len(flags) == 48
    for mask in range(4096):
        o = frozenset(p for i,p in enumerate(sorted(D)) if (mask >> i) & 1)
        K = A = N = J = 0
        for kept,d,f,g in flags:
            K += o in kept
            A += o == kept[1]
            N += o not in kept and any(incoming(o,d,u) for u in kept)
            J += ((o != kept[1] and incoming(o,f,kept[1])) or
                  (o != kept[2] and incoming(o,g,kept[2])))
        ridge,faces,n,slots = corner.metrics(o)
        assert -11*A + K + 9*N + 45*J == -44*ridge + 6*faces + 9*n + 90*slots, mask
    print("48 ordered triangles on all 4096 opposite sets matched")


if __name__ == "__main__":
    compare_tables()
    check_prices()
    check_scans()
    check_line_count()
    sys.argv.append("--check")
    tables.directions()
    tables.polynomial()
    assert sorted(example.polynomial()) == sorted(
        (c, tuple(sorted(indices))) for c,indices in tables.sheet.terms())
    example.example()
