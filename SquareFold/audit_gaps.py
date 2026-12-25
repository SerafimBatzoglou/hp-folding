"""S135. Independently inspect exceptional orders and realize literal repairs."""
from collections import Counter
from itertools import groupby
from pathlib import Path
from random import Random
from audit_blocked import exercise,matches
from audit_concentration import C
from audit_lift import audit
from concentration import GAP_TARGETS


def canonical(word):
    return min(s[i:]+s[:i] for s in (word,word[::-1]) for i in range(len(s)))


def read(path,y):
    rows=Path(path).read_text().splitlines()
    assert len(rows)=={19:32,20:10,21:235}[y]
    for row in rows:
        assert Counter(row)==Counter(X=64-2*y,Y=y)
        w=canonical(row)
        gaps=sorted([len(list(run)) for ch,run in groupby(w) if ch=="Y"],reverse=True)
        assert w[0]=="X" and w[-1]=="Y"
        if y==19:
            assert sum(gaps[:2])>=10
        elif len(gaps)>8:
            assert (sum(gaps[:2])>=9 if y==20 else
                    sum(gaps[:2])>=10 or sum(gaps[:3])>=12)
        assert not matches(row,16)
    return Counter(map(canonical,rows))


def orders():
    rng=Random(135)
    for y in (19,20,21):
        first=read(f".scratch/o{64-2*y}_{y}out",y)
        second=read(f".scratch/rep{y}out",y)
        assert first==second
        for j,s in enumerate(sorted(first.elements())):
            exercise(s,rng,j,16,0,40 if y==19 else 39)
        print("doubles",y,"orders up to reflection",len(first),"walks",dict(C),flush=True)
    assert C["need 1"]+C["need 2"]==277 and C["across"] and C["inside"] and C["both"]


if __name__=="__main__":
    audit(GAP_TARGETS,(41,119),135,tuple(GAP_TARGETS),(90,91,92,180))
    orders()
