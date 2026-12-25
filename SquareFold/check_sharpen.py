"""Check the strictness proof, including flat windows and the second saved pair."""

from collections import Counter
from itertools import product
from math import gcd
from random import Random

from check_balance import optimal, cyc
from priced import maximum
from ranks import statistics
from recover import pattern, rows, runs
from selection import guaranteed
from fractions import Fraction
from sharpen import count
from surplus import credit, plan


def rotate(z, i):
    return z[i:] + z[:i]


def plateau(w, v, u, c):
    """V has one marked run, the B-1 windows in U have equal totals."""
    a,b = len(v), w.count("Y")
    d = gcd(a,b-1)
    assert 1 <= d <= a-b+1
    q = pattern(w,u)
    assert q == rotate(q,d)
    assert len(list(runs(q))) >= 2
    v = rotate(v, next(runs(pattern(w,v)))[0])
    assert pattern(w,v) == [True]*b + [False]*(a-b)
    j = next(i for i,z in enumerate(u) if len(z)>=3)
    u = rotate(u,(j-b+1)%a)
    q = pattern(w,u)
    h = q.index(False)
    assert 1 <= h < b and q[b-1] and not all(q[b:])
    left = [i for z in v[:h] for i in z if w[i]=="X"]
    right = [i for z in u[h:b] for i in z if w[i]=="X"]
    pairs = list(zip(left, [z[-1] for z in u[:h]]))
    pairs += list(zip([z[-1] for z in v[h-1:b]], right))
    pairs += list(zip([z[0] for z in v[b:]], [z[-1] for z in u[b-1:] if w[z[-1]]=="Y"]))
    old = plan(w,v,u)[0]
    assert all(w[i]!=w[j] for i,j in pairs)
    sign = 1 if v[1][0] == (v[0][-1]+1)%len(w) else -1
    assert cyc([i for i,j in pairs],sign) and cyc([j for i,j in pairs],-sign)
    assert len(pairs) == len(old)+1 == 2*b-sum(q[:b])+2
    assert len(pairs) <= 2*optimal(w)
    c["flat witnesses"] += 1


def inspect(w,c):
    a,b = w.count("X"),w.count("Y")
    if not a>b>=2:
        return
    c["unequal words"] += 1
    v,u = rows(w)
    if len(list(runs(pattern(w,v)))) > 1:
        v,u = u,v
    if len(list(runs(pattern(w,v)))) > 1:
        assert credit(w)>b
        c["many runs"] += 1
        return
    q = pattern(w,u)*2
    vals = [sum(q[j+1:j+b]) for j in range(a)]
    assert sum(vals)==b*(b-1)
    if min(vals)==max(vals):
        plateau(w,v,u,c)
    else:
        assert a*min(vals)<b*(b-1)
        c["varying windows"] += 1


def weight(w,c):
    a,s,l = (w.count(ch) for ch in "XSL")
    b = s+l
    if not a>b or not s:
        return
    v,u = sorted(rows(w),key=lambda z:max(t for i,t in runs(pattern(w,z))))
    total = 0
    for k in range(a):
        pairs, _ = plan(w,v,rotate(u,k))
        total += sum(3+("S" in (w[i],w[j])) for i,j in pairs)
    _,rank,_ = statistics(w)
    base = 2*a*(4*b-l)-4*b*b+l*l+3*credit(w)+rank
    assert 2*a*maximum(w)[0] >= total >= base+s
    c["weighted circles"] += 1
    c["weighted shifts"] += a


def cases():
    for a in range(2,320):
        for b in range(2,a+1):
            ref = int(b-Fraction(b*(b-1),2*a))+1
            assert count(a,b) == max(ref,min(a//2,b-b*(b-1)//(2*a+2)))
            if a+b<=15:
                assert count(a,b)==ref
    nr = 0
    for m in range(17,221):
        goal = (6*m+13)//8
        for d in range(20):
            for x,y in ((m,m+d),(m+d,m)):
                assert guaranteed(x,y) >= goal
                assert count(x,y) >= (min(x,y)*(2*max(x,y)-min(x,y)+1))//(2*max(x,y))+1
                nr += 1
            if d:
                if m%4 in (0,3):
                    assert guaranteed(m-1,m+d) >= goal
                if (m%4 in (0,3) or m%4==1
                        or m%4==2 and d>=3):
                    assert guaranteed(m+d,m-1) >= goal
    print(nr,"count pairs, plus omission cases",flush=True)


def main():
    c = Counter()
    for n in range(5,16):
        for w in map("".join, product("XY",repeat=n)):
            inspect(w,c)
    print(c,flush=True)
    for r in range(2,8):
        for p in range(1,6):
            t = (r-1)*p+1
            w = "X"*(r*p+1)+"Y"*t+("X"*p+"XY"*t)*(r-1)
            before = c["flat witnesses"]
            inspect(w,c)
            assert c["flat witnesses"]>before
    for n in range(3,11):
        for w in map("".join, product("XSL",repeat=n)):
            weight(w,c)
    rng = Random(443422)
    for _ in range(250):
        a = rng.randint(3,75)
        w = list("X"*a)+rng.choices("SL",k=rng.randrange(1,a))
        rng.shuffle(w)
        weight("".join(w),c)
    print(c,flush=True)
    cases()


if __name__=="__main__":
    main()
