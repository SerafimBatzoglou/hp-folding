"""Weighted color junction bound checked against an interval optimum."""

from collections import Counter
from itertools import product
from random import Random

from junctions import bonus
from priced import maximum, units, fold
from check_joined import recount
from sparse import ceiling


def audit(w,c):
    a = w.count("X")
    b = len(w)-a
    if min(a,b)==0:
        return
    s = w.count("S")
    k = next(i for i in range(len(w)) if w[i]=="X" and w[i-1]!="X")
    z = w[k:]+w[:k]
    parts = []
    for i,x in enumerate(z):
        if x=="X" and z[i-1]!="X":
            parts.append([0,0])
        parts[-1][int(x!="X")] += 1
    r = len(parts)
    g = bonus(parts)
    val,_ = maximum(w)
    assert g >= 2*min(a,b) + r*(r-2)
    assert 2*(a+b)*val >= 2*a*(3*b+s)+3*g+int(s>0)
    c["circles"] += 1
    if s and b>=a-1 and a>=4:
        assert val >= (3*(a//2+1) if a%2==0 else 3*(a//2+1)+1)
        c["near equal or surplus units"] += 1
    if a>b:
        p = a-b
        h = max(sum(0 if x=="X" else 3+(x=="S") for x in (w+w)[i:i+p])
                for i in range(len(w)))
        assert 2*val >= 3*b+s+h
        c["overlap tests"] += 1


def boundary():
    # Check all ordered length lists of four runs at the exceptional count.
    from itertools import product
    def lists(n):
        for i,j,k in product(range(1,12),repeat=3):
            t=n-i-j-k
            if 1 <= t <= 11:
                yield tuple(sorted((i,j,k,t)))
    x,y = set(lists(22)),set(lists(18))
    assert min(sum(min(i,j) for i in a for j in b) for a in x for b in y)==42
    print(len(x)*len(y),"pairs of run partitions at m=22")
    for m in range(19,3000):
        c = [2,3,4,1][m%4]
        C = (m+1)//2
        for r in range(4,10):
            low = (C-1)*r*r+2*(m-r)*(m-4-r)
            for u,v in ((0,0),(1,0),(0,1)):
                a = m+u
                t = c if u+v else [0,-1,0,1][m%4]
                for z in range(5):
                    need = (3*m+t)*(a+m-z)-2*a*(3*m-2*z+v)
                    assert 3*(68*(C-1) if (m,r)==(22,4) else low) >= need*(C-1)


def main():
    boundary()
    c=Counter()
    for n in range(2,11):
        for w in map("".join,product("XSL",repeat=n)):
            audit(w,c)
    print(c,flush=True)
    rng = Random(107)
    for j in range(800):
        a = rng.randint(17,77)
        b = a + rng.choice([-4,-4,-3,-2,-1,0,1,4])
        s = rng.randint(max(1,a-b),b)
        z = list("X"*a + "S"*s + "L"*(b-s))
        rng.shuffle(z)
        audit("".join(z),c)
        h = [rng.randrange(3)]
        p = (h[0]+(z[0]!="X")) % 2
        for i,t in enumerate(z):
            if i:
                d = 3 if (z[i-1]=="X")!=(t=="X") else 4
                h.append(h[-1]+d+2*rng.randrange(3))
            if t=="S":
                h.append(h[-1]+2)
        hs = set(h)
        w = "".join("H" if i in hs else "P" for i in range(h[-1]+1+rng.randrange(3)))
        assert "".join(t for t,_ in units(h,p))=="".join(z)
        pairs = recount(w,fold(w,h,p))
        assert 8*len(pairs) >= 3*ceiling(w)
        c["physical walks"] += 1
    print(c)


if __name__=="__main__":
    main()
