"""Direct per-shift tests and physical audit of the mixed-rank bound."""

from collections import Counter
from itertools import product
from random import Random

from check_joined import recount
from priced import maximum, units, fold
from ranks import lower, statistics
from recover import alignment, rows


def scan(w,c):
    a = w.count("X")
    b = len(w)-a
    if not a>b>0:
        return
    opt,_ = maximum(w)
    bound = lower(w)
    assert bound <= opt
    e,m,d = statistics(w)
    p,q = rows(w)
    c["words"] += 1
    if not m:
        c["zero mixed"] += 1
    l = w.count("L")
    base = 2*a*(4*b-l)-4*b*b+l*l+3*e
    c["strict weighted gains"] += ((base+m+2*a-1)//(2*a) > (base+2*a-1)//(2*a))
    c["new whole contacts"] += (base+m+2*a-1)//(4*a) > (base+2*a-1)//(4*a)
    hit = 0
    for step in range(a):
        r = q[step:]+q[:step]
        pairs,bonus = alignment(w,p,r)
        first = [w[t[-1]] for t in p]
        second = [w[t[-1]] for t in r]
        used = [set(i for i,j in pairs),set(j for i,j in pairs)]
        val = sum(4-("L" in (w[i],w[j])) for i,j in pairs)
        # Walk backwards from each mixed column to the nearest plain slot.
        gains = overlap = ll = 0
        for i,(x,y) in enumerate(zip(first,second)):
            if "X" in (x,y):
                continue
            overlap += 1
            ll += x==y=="L"
            if x==y:
                continue
            k = 1
            while first[i-k]!="X" and second[i-k]!="X":
                k += 1
            if first[i-k]==second[i-k]:
                continue
            side = int(first[i-k]=="X")
            if (x,y)[side]=="S":
                assert (p,r)[side][i][-1] in used[side]
                gains += 1
        hit += gains
        assert 2*opt >= val >= 2*(4*b-l)-4*overlap+ll+3*bonus+gains
        c["shifts"] += 1
    assert hit==m
    c["mixed savings"] += hit


def physical(rng,c):
    for turn in range(450):
        m = 4*rng.randrange(4,30)+3
        x = m + (rng.randrange(1,5) if turn%3==1 else 0)
        y = m + (rng.randrange(1,5) if turn%3==2 else 0)
        s = rng.randrange(5+y-m,y//2+1)
        v = list("X"*x+"S"*s+"L"*(y-2*s))
        rng.shuffle(v)
        z = "".join(v)
        h = [0]
        p = int(v[0]!="X")
        for i,label in enumerate(v):
            if i:
                h.append(h[-1]+(3 if (label=="X")!=(v[i-1]=="X") else 4)
                         +2*rng.randint(0,3))
            if label=="S":
                h.append(h[-1]+2)
        assert "".join(t for t,_ in units(h,p))==z
        hs = set(h)
        w = "".join("H" if j in hs else "P" for j in range(h[-1]+1))
        actual = len(recount(w,fold(w,h,p)))
        assert actual >= lower(z)//2
        if x==y:
            e,b,d = statistics(z)
            if s*s-e < m or 3*e+b>m:
                assert 4*actual >= 3*(m+1)
                c["balanced passes"] += 1
        c["walks"] += 1


def main():
    c = Counter()
    for n in range(3,12):
        for v in product("XSL",repeat=n):
            scan("".join(v),c)
    print(c,flush=True)
    rng = Random(395802)
    for k in range(400):
        a = rng.randint(4,70)
        z = list("X"*a)+rng.choices("SL",k=rng.randint(1,a-1))
        rng.shuffle(z)
        scan("".join(z),c)
    physical(rng,c)
    print(c)


if __name__ == "__main__":
    main()
