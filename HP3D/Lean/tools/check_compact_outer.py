"""Decode the outer support proofs and compare to the direct polynomial rebuild."""
from fractions import Fraction as Q
from pathlib import Path
import re
from fourth_run_profile import graph
import vertex_prices_checks as alt

if not __debug__:
    raise RuntimeError("Enable assertions")

DIR = Path(__file__).resolve().parents[1]/"HP3D"


def decode(x,w,n):
    out = []
    for j in range(n):
        x, y = divmod(x, 1 << w)
        out.append(y)
    assert x == 0
    return out


def replay(name, tests, edges):
    src = (DIR/f"Compact{name}.lean").read_text()
    scale = int(re.search(r"def scale : ℕ := (\d+)",src)[1])
    k,n = map(int,re.search(r"Vector.Lane.fast (\d+) (\d+)",src).groups())
    cols = [(8,re.search(r"def streak := (0x\w+)",src)[1])]
    cols += [(int(a),x) for a,x in re.findall(r"\((\d+),(0x\w+)\)",src)]
    assert len(set(a for a,_ in cols)) == len(cols)
    rows = [{} for _ in range(n)]
    for i,x in cols:
        for r,t in zip(rows,decode(int(x,16),k+1,n),strict=True):
            assert 0 <= t < (1 << (k-10))
            if (a := t-(1 << (k-11))) != 0:
                r[i] = a
    for r,test in zip(rows,tests,strict=True):
        assert {i:Q(a,scale) for i,a in r.items()} == {i:a for (i,),a in test.items() if a}
    indices = decode(int(re.search(r"let j := \((0x\w+)",src)[1],16),10,784)
    text = src.split("def bank",1)[1].split("def price",1)[0]
    bank = [decode(int(x,16),k+1,n) for x in re.findall(r"0x\w+",text)]
    assert set(indices) == set(range(len(bank)))
    assert max(map(max,bank)) < (1 << (k-2))
    costs = [(a,b,tuple(i for i,_ in cols if z[i])) for a,b,z in edges]
    for j,r in enumerate(rows):
        p = [bank[u][j] for u in indices]
        for a,b,active in costs:
            assert p[b]-p[a] <= sum(r.get(i,0) for i in active)
    print(name,"columns",len(cols),"bank",len(bank),"rows",n,"inequalities",n*len(edges))


if __name__ == "__main__":
    arcs = graph()
    for key,(b,t) in zip("ACDEFG",alt.alg.read().items(),strict=True):
        labels = "GBF" if key in "ACDEFG" else "G"
        tests = list(alt.reprice(b,t))
        for label,rows in zip("GBF",[tests[:231],tests[231:891],tests[891:]],strict=True):
            if label in labels:
                replay("Vertex"+key+label,rows,arcs)
