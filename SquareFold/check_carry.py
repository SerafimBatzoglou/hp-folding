"""Adversarial clearance checks and original-index edge verification for carry."""

from collections import Counter
from itertools import product
from random import Random

from audit_bridge import lower
from capacity import match
from carry import draw, move, select
from check_balance import optimal
from check_joined import adjacent, recount
from pivot import repack
from sparse import ceiling


def geometry(c):
    for state,change in product("HVW",(False,True)):
        if state=="H" and not change:
            continue
        level = "HVW".index(state)
        if change:
            dx = 5 if state=="W" else 3
            dy = 3+2*level
        else:
            dx = 2 if state=="V" else 6
            dy = 2
        for d,e,r in product(range(dx,42,2),range(dy,42,2),range(0,42,2)):
            if not change and (d==4 or d==2 and r or state=="W" and (
                    d==6 and not r or d>=8 and e==2)):
                continue
            a,b,end = move(state,d,e,r)
            st = [(0,0),(1,0)] if state=="H" else [(0,0),(0,1)]
            full = st+a+b
            assert len(a)==d and len(b)==e+r
            assert len(full)==len(set(full))
            starts = st[::-1] if change and state!="H" else st
            for z,arm in zip(starts,(a,b)):
                assert all(adjacent(h,k) for h,k in zip([z]+arm,arm))
            assert all(j>level or state!="H" and i>0 and j>=0 for i,j in a+b)
            assert adjacent(a[-1],b[e-1]) and adjacent(a[-1],b[-1])
            if d==2:
                assert adjacent(a[-1],st[-1])
            x,y = a[-1]
            if end=="H":
                assert not r and y>=level and b[-1]==(x+(1 if change else -1),y)
                assert max(j for i,j in full)==y
            else:
                assert b[-1]==(x,y+1)
                sign = -1 if change else 1
                height = y+(1 if end=="V" else 2)
                assert height>=level and (y>level or sign==1 and x>=0 and state!="H")
                assert all(j<=height and (j<y or (i-x)*sign<=0) for i,j in full)
            c["moves"] += 1


def verify(w,plan,c,join=False):
    v,claims,trace = draw(w,plan,join)
    actual = recount(w,v)
    edges = {tuple(sorted(e)) for e in claims}
    assert len(edges)==len(claims)>=sum(len(y) for _,x,y in plan)
    assert edges<=actual
    if join:
        seam = (0,len(w)-1)
        assert seam in actual-edges
        c["seams"] += 1
    c["walks"] += 1
    c["contacts"] += len(edges)
    c["carry"] += sum(a==b=="W" for a,b in zip(trace,trace[1:]))
    c["enter"] += trace.count("VW")
    c["leave"] += trace.count("WV")+trace.count("WH")
    c["final"] += trace.endswith("W")
    return len(actual)


def physical(w,h,p,c,join=False):
    pairs = match(h,p)
    s = "".join("XX" if i%2==p else "Y" for i in h)
    assert len(pairs)==optimal(s)
    return verify(w,repack(h,p,pairs),c,join)


def targeted(c):
    # Arms built independently in index space, then embedded in the word.
    for left,n,a,b,g,last,tail in product((False,True),range(8),(2,4,14),
                                          (2,4,16),(2,4,12),(1,2),range(5)):
        steps = [(False,2,a,b)]
        steps.extend([(False,6,g,a)]*n)
        if tail==1:
            steps.append((False,8,b,g))
        if tail==2:
            steps += [(False,18,g,b),(False,2,b,a)]
        if tail==3:
            steps.append((True,7,7,g))
        if tail==4:
            steps += [(True,15,11,g),(True,7,5,b)]
        plan = [(left,0,[0,g])]
        ends = [0,0]
        ends[left] = g
        if last==1:
            steps[-1] = (*steps[-1][:3],0)
        for turn,d,e,r in steps:
            left ^= turn
            ends[not left] += d
            ends[left] += e
            plan.append((left,ends[not left],[ends[left]]+([ends[left]+r] if r else [])))
            ends[left] += r
        size = sum(ends)+8
        assert size%2==0
        actual = [(side,x if side else size-1-x,
                   [size-1-y if side else y for y in ys]) for side,x,ys in plan]
        hs = {i for l,x,ys in actual for i in [x]+ys}
        w = "".join("H" if j in hs else "P" for j in range(size))
        verify(w,actual,c)


def random_tests(c):
    rng = Random(7458656)
    for k in range(650):
        m = rng.randrange(19,43)
        x = m+(k%5 if k%3==1 else 0)
        y = m+(k%5 if k%3==2 else 0)
        endpoints = (["X","Y"],["Y","X"],["Y","Y"],["X","X"])[k%4]
        v = list("X"*(x-endpoints.count("X"))+"Y"*(y-endpoints.count("Y")))
        rng.shuffle(v)
        v = [endpoints[0]]+v+[endpoints[1]]
        sites = [0]
        short = False
        for i,(u,t) in enumerate(zip(v,v[1:])):
            if u!=t:
                d = rng.choice([7,7,9,11,19])
                short = False
            elif u=="X":
                d = rng.choice([6,8,12] if short else [2,2,6,8,10])
                short = d==2 or d==6 and short
            else:
                d = rng.choice([2,4,6,8,10,22])
            sites.append(sites[-1]+d)
        p = v[0]!="X"
        set_sites = set(sites)
        w = "".join("H" if i in set_sites else "P" for i in range(sites[-1]+1))
        assert select(w,p)==sites
        total = physical(w,sites,p,c)
        if endpoints[0]!=endpoints[1]:
            total = max(total,physical(w,sites[1:-1],p,c,True))
        assert 8*total>=3*ceiling(w)
    for _ in range(350):
        w = "".join(rng.choices("HP",k=rng.randint(26,112)))
        for p in (0,1):
            h = select(w,p)
            assert physical(w,h,p,c)>=lower(2*sum(i%2==p for i in h),sum(i%2!=p for i in h))


if __name__=="__main__":
    stats = Counter()
    geometry(stats)
    print(stats,flush=True)
    targeted(stats)
    print(stats,flush=True)
    random_tests(stats)
    print(stats)
