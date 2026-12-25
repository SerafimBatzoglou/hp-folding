"""S70. Compare the shift ledger with literal matches, then stress the count argument."""

from collections import Counter
from itertools import product
from random import Random

from check_balance import cyc, optimal
from check_joined import recount
from priced import maximum
from ranks import statistics
from recover import pattern, rows, runs
from selection import half_weight
from side import bound, fold
from surplus import plan


def boundary(w, c):
    a = w.count("X")
    b = len(w)-a
    if a<=b or b<=a//2:
        return
    f = optimal(w)
    if f<=a//2:
        assert 2*(a+1)*(b-f)<=b*(b-1)
    for sign, v in zip((1,-1),rows(w)):
        for start,t in runs(pattern(w,v)):
            k = a//2
            if t<=k:
                continue
            first = (start+t-k)%a
            segment = v[first:]+v[:first]
            inner = [i for group in segment[:k] for i in group if w[i]=="X"]
            outer = [i for group in segment[k:] for i in group if w[i]=="X"]
            y = [group[-1] for group in segment[:k]]
            prior = segment[-1][-1]
            assert all(w[i]=="Y" for i in y+[prior])
            if len(outer)>k:
                left, right = outer[:k+1], [prior]+y
                c["external"] += 1
            else:
                assert len(outer)==len(inner)==k and len(segment[0])>=2
                left, right = outer+[prior], [inner[0]]+y
                c["internal"] += 1
            assert cyc(left+right,sign)
            assert all(w[i]!=w[j] for i,j in zip(left,reversed(right)))
            assert f>=k+1


def inspect(w, c):
    a, s, l = map(w.count, "XSL")
    b = s+l
    if not a>b>0:
        return
    base = 2*a*(4*b-l)-4*b*b+l*l
    _, rank, _ = statistics(w)
    h = maximum(w)[0]
    left, right = rows(w)
    cap = (b+1)//2
    best = 0
    for v, u in ((left,right), (right,left)):
        vs = list(runs(pattern(w, v)))
        us = list(runs(pattern(w, u)))
        cap = max(cap, *(r for i,r in vs))
        total = 0
        extra = sum(min(t,r) for i,t in vs for j,r in us)
        heavy = sum(w[v[(i+k)%a][-1]]=="S"
                    for i,t in vs for j,r in us for k in range(min(t,r)))
        best = max(best, 3*extra+heavy)
        sign = 1 if v is left else -1
        for k in range(a):
            pairs, _ = plan(w, v, u[k:]+u[:k])
            assert cyc([i for i,j in pairs], sign)
            assert cyc([j for i,j in pairs], -sign)
            assert all((w[i]=="X") != (w[j]=="X") for i,j in pairs)
            total += sum(3+("S" in (w[i],w[j])) for i,j in pairs)
        assert 2*a*h >= total >= base+3*extra+rank+heavy, w
        c["shifts"] += a
    assert best >= 4*b+8*(b-cap)-2*l
    c["words"] += 1


def parts(n, top):
    if n==0:
        yield ()
    for i in range(min(n,top),0,-1):
        for p in parts(n-i,i):
            yield (i,)+p


def partitions(c):
    # Independent adversarial assignment of the L's in each reading.
    # A light token removes most credit when it has the lowest rank.
    for b in range(1,19):
        def contribution(v):
            return [sum(t>=r for t in v) for r in range(1,b+1)]
        data = [(v[0],contribution(v)) for v in parts(b,b)]
        for i,(v1,v) in enumerate(data):
            for u1,u in data[:i+1]:
                f = max((b+1)//2,v1,u1)
                raw = sum(x*y for x,y in zip(v,u))
                # Position costs of replacing each S by L, largest first.
                dv = [y for x,y in zip(v,u) for _ in range(x)]
                du = [x for x,y in zip(v,u) for _ in range(y)]
                assert len(dv)==len(du)==b
                k = h = 0
                for l in range(b+1):
                    assert 4*raw-min(k,h) >= 4*b+8*(b-f)-2*l
                    if l<b:
                        k += dv[l]
                        h += du[l]
                c["partition pairs"] += 1
                c["light counts"] += b+1


def counts(c):
    for m in range(18,2500,4):
        a = m+1
        target = 3*m//2+3
        for l in range(0,m+1,2):
            b = (m+l)//2
            s = b-l
            h = half_weight(a,m,s)
            c["counts"] += 1
            if h>=target:
                continue
            c["improved weights"] += 1
            assert 2<=l and 3*l<=m+4
            f = (target-1+l)//4
            assert b<=2*f and f<a//2
            base = 2*a*(4*b-l)-4*b*b+l*l
            assert base+12*b-8*f-2*l > 2*a*(target-1)
        v = bound(a,m)
        assert v>=target//2 and bound(a,m-1)<=v<=bound(a,m+1)
        c["improved minima"] += min(half_weight(a,m,s) for s in range(m//2+1))<target


def minority(c):
    for m in range(2,501,2):
        for d in range(1, min(m,32)+1):
            y = m+d
            for pairs in range(d+1,y//2+1):
                b = y-pairs
                p = m-b
                l = y-2*pairs
                raw = 2*m*(4*b-l)-4*b*b+l*l
                credit = 3*(3*b-m)+pairs
                assert raw+credit > m*(3*m+4)
                c["minority counts"] += 1
            if m%4==2 and m>=18:
                assert bound(m,y) >= (3*m+6)//4
    for m in range(18,92,4):
        rng = Random(100+m)
        for d in (1,2,3):
            x = m
            y = m+d
            # A short pair on both sides of a singleton Y. Extend
            # just one of these X runs. Both ends are minority H.
            seq = list("X"*(x-7)+"Y"*(y-4))
            rng.shuffle(seq)
            seq = "XYXXXYXXY"+"".join(seq)+"YX"
            h = [0]
            for i in range(1,len(seq)):
                if seq[i]!=seq[i-1]:
                    gap = 3
                elif seq[i]=="Y":
                    gap = rng.choice([2,2,2,4,6])
                else:
                    gap = 2 if i in (3,7) else 4
                h.append(h[-1]+gap)
            w = ["P"]*(h[-1]+1)
            for i in h:
                w[i] = "H"
            w = "".join(w)
            assert w[::2].count("H")==m and w[1::2].count("H")==y
            assert len(recount(w,fold(w,h,0))) >= bound(m,y)
            c["minority folds"] += 1


def middle():
    """The middle gap 2 of 4,2,4 breaks a direct extension of S69."""
    from hook_pairs import draw, realize
    from priced import both
    from solve import best

    w = "HPPPHPHPPPHPPHPPPHPPPHPPPH"
    xs = [0,4,6,10]
    ys = [25,21,17,13]
    assert sorted(xs+ys)==[i for i,v in enumerate(w) if v=="H"]
    for plan in both([(1,xs,ys)]):
        claimed, trace = realize(w,plan,turns=True)
        walk, _ = draw(w,trace)
        assert claimed==len(recount(w,walk))==5
    assert len(recount(w,best(w)))>=6


def physical(c):
    # Both minority endpoints, one exceptional run and arbitrary Y spacings.
    rng = Random(70)
    for m in range(34,100,4):
        for _ in range(12):
            lengths = [0]*(m-1)
            k = rng.randrange(m-1)
            lengths[k] = 3
            for j in range(m-2):
                i = rng.randrange(m-1)
                lengths[i] += 1
            h = [0]
            for i, count in enumerate(lengths):
                if not count:
                    h.append(h[-1]+rng.choice((2,2,2,4,6)))
                    continue
                h.append(h[-1]+3)
                for j in range(1,count):
                    close = (i==k and j==1) or (count==2 and rng.randrange(2))
                    h.append(h[-1]+(2 if close else 4))
                h.append(h[-1]+3)
            w = ["P"]*(h[-1]+1)
            for i in h:
                w[i] = "H"
            w = "".join(w)
            assert w[0]==w[-1]=="H" and w[::2].count("H")==m
            assert w[1::2].count("H")==m+1
            assert len(recount(w,fold(w,h,1))) >= bound(m+1,m)
            c["physical"] += 1


if __name__ == "__main__":
    c = Counter()
    for n in range(3,17):
        for w in map("".join,product("XY",repeat=n)):
            boundary(w,c)
    for n in range(3,11):
        for w in map("".join,product("XSL",repeat=n)):
            inspect(w,c)
    print(c,flush=True)
    partitions(c)
    counts(c)
    minority(c)
    physical(c)
    middle()
    print(c)
