"""Compare the run-pair formula to physical alignments and weighted optima."""

from collections import Counter
from itertools import product
from random import Random

from check_joined import recount
from check_recover import cyclic
from multiple import counts, windows
from priced import fold, maximum, units
from ranks import statistics
from recover import alignment, rows


def audit(w,c):
    a,l,s = w.count("X"),w.count("L"),w.count("S")
    b = l+s
    if not a>b>0:
        return
    u,v = rows(w)
    old,m,_ = statistics(w)
    length,arc,cover = windows(w)
    assert min(length,a-b)<=arc<=cover<=old
    raw = counts(w)
    assert sum(i for i,j in raw)==old
    total = sum(j for i,j in raw)
    opt,_ = maximum(w)
    base = 2*a*(4*b-l)-4*b*b+l*l+m
    assert base+3*total<=2*a*opt
    weight = 0
    for shift,(prev,k) in enumerate(raw):
        z = v[shift:]+v[:shift]
        pairs,extra = alignment(w,u,z,multiple=True)
        assert extra==k>=prev
        assert cyclic([i for i,j in pairs],1) and cyclic([j for i,j in pairs],-1)
        assert all((w[i]=="X")!=(w[j]=="X") for i,j in pairs)
        overlap = sum(w[i[-1]]!="X" and w[j[-1]]!="X" for i,j in zip(u,z))
        assert len(pairs)==2*b-overlap+k
        score = sum(3+("S" in (w[i],w[j])) for i,j in pairs)
        assert score<=2*opt
        weight += score
        c["shifts"] += 1
        c["increased shifts"] += k>prev
    assert weight>=base+3*total
    c["circles"] += 1
    c["extra recoveries"] += total-old
    c["bound gains"] += (base+3*total+2*a-1)//(2*a)>(base+3*old+2*a-1)//(2*a)


def built(t):
    m = 3*t*t
    ell = m-4*t
    return "X"*(2*t-1)+"S"*t+"X"*(t+1)+"LX"*(ell-1)+"L"+"X"*(t+1)+"S"*t


def drawing(z,c,rng):
    h = [0]
    p = int(z[0]!="X")
    for i,t in enumerate(z):
        if i:
            h.append(h[-1]+(3 if (t=="X")!=(z[i-1]=="X") else 4)+2*rng.randrange(4))
        if t=="S":
            h.append(h[-1]+2)
    hs = set(h)
    word = "".join("H" if i in hs else "P" for i in range(h[-1]+1))
    assert "".join(t for t,_ in units(h,p))==z
    a,l,s = z.count("X"),z.count("L"),z.count("S")
    b = l+s
    old,m,_ = statistics(z)
    total = sum(k for o,k in counts(z))
    bound = (2*a*(4*b-l)-4*b*b+l*l+3*total+m+2*a-1)//(2*a)
    actual = len(recount(word,fold(word,h,p)))
    assert actual>=bound//2
    if a==l+2*s and a%4==3 and 3*total+m>a:
        assert 4*actual>=3*(a+1)
    c["walks"] += 1


def main():
    c = Counter()
    rng = Random(77941)
    for n in range(3,12):
        for w in map("".join,product("XSL",repeat=n)):
            audit(w,c)
    print(c,flush=True)
    for _ in range(400):
        m = 4*rng.randrange(4,21)+3
        s = rng.randint(1,m//2)
        u = list("X"*m+"S"*s+"L"*(m-2*s))
        rng.shuffle(u)
        z = "".join(u)
        audit(z,c)
        drawing(z,c,rng)
    for t in range(3,50,2):
        z = built(t)
        a = 3*t*t
        prev,m,_ = statistics(z)
        total = sum(k for o,k in counts(z))
        assert (prev,m,total)==(12*t-9,2*t*(t-1),4*t*t)
        if t>=35:
            assert 4*t*t-prev>=a and 3*prev+m<=a<3*total+m
        if t<=9:
            audit(z,c)
            drawing(z,c,rng)
        c["structured"] += 1
    print(c)


if __name__=="__main__":
    main()
