"""Reconstruct all transition witnesses from the emitted Lean numerals.

No use of the certificate search, reduction, or its demand and cost functions.
"""
import ast
from pathlib import Path
import re

from fourth_run_profile import graph
from reservation_bound_checks import physical
from scan_cone_checks import observe

if not __debug__:
    raise RuntimeError("Enable assertions")

DATA = (Path(__file__).resolve().parents[1]/"HP3D"/"CompactScanData.lean").read_text()


def digits(x, width, n):
    out = []
    for _ in range(n):
        x, d = divmod(x, 2**width)
        out.append(d)
    assert not x
    return out


def vec(x):
    return tuple(t-16 for t in digits(x, 5, 22))


def array(name, width, n):
    return digits(int(re.search(r"def "+name+r" .*? := \((0x[0-9a-f]+)", DATA)[1], 16), width, n)


def table(name, n):
    s = DATA.split("def "+name+" :", 1)[1].split("\n  | _", 1)[0]
    rows = re.findall(r"^  \| (\d+) => (.+)$", s, re.M)
    assert [int(i) for i,_ in rows] == list(range(n))
    return [ast.literal_eval(x.replace("⟨","(").replace("⟩",")")) for _,x in rows]


def directions():
    words = ("012 002 022 0222 0012 0021 0122 0221 00102 00122 00201 00221 "
             "01222 02221 001222 002221 0022 002212 0022212 002122 00222 "
             "00222122 0021222 00221222 002222").split()
    words += ["1"+"2"*b+"0"+"2"*a for a in range(1,8) for b in range(1,8) if a != b]
    for word in words:
        d = observe(physical(word))
        t = tuple(map(abs,(*d[9:],-sum(d[9:]))))
        yield d+tuple(a+b for a,b in zip(t[:5],t[1:6],strict=True))+(t[5]+2*t[6],t[6])
    for j in range(15,22):
        yield tuple(int(i == j) for i in range(22))


def check():
    C, J = array("state",5,784), array("index",7,2621)
    E, V, H = table("edge",93), table("prices",32), table("steps",93)
    R = list(map(vec,table("ray",74)))
    assert R == list(directions())
    assert set(C) == set(range(32)) and set(J) == set(range(93))
    assert all(V)
    for (a,b,z), k in zip(graph(),J,strict=True):
        x = [z[i]+z[286+i] for i in (29,52,71,187,199,203)]
        w = observe(z)+tuple(x[j]-x[j+1] for j in range(5))+(x[5],2*z[1]-sum(x))
        i,j,v = E[k]
        assert (C[a],C[b],w) == (i,j,vec(v))
    sums = set()
    for (a,b,v), hops in zip(E,H,strict=True):
        for p, (q,ids) in zip(V[a],hops,strict=True):
            assert q in V[b] and all(0 <= i < 74 for i in ids)
            diff = tuple(x+w-y for x,w,y in zip(vec(p),vec(v),vec(q),strict=True))
            assert diff == tuple(sum(R[j][i] for j in ids) for i in range(22))
            sums.add(diff)
    print("arc labels",len(J),"directions",len(R),"prices",sum(map(len,V)),
          "steps",sum(map(len,H)),"distinct sums",len(sums),"max matches",max(s[0] for s in sums))


if __name__ == "__main__":
    check()
