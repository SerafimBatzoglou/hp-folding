"""S98. Rebuild both incidence products and identify each duplicate's actual payment."""
from collections import Counter
from itertools import product
from random import Random
from audit_paired_credits import reading
from audit_restore import grouping
from three_sponsors import prepare
from paired_slots import align
from matched_edges import candidate
from audit_coupled_marks import inspect

stats = Counter()


def product_check(x,y,n):
    if not x or not y:
        return
    counts = []
    for i in range(2):
        q,gamma,_,_,_,v,A,D = reading(x,y,n)
        Y = set(y)
        index = {p:g for g in A for p in g}
        B = sum(g[-1]-1 in Y and g[-1]+1 not in Y for g in A)
        long = [g for g,t in D.items() if t in (3,4,8)]
        double = [g for g in long if len(g)==2]
        h,d = len(long),len(double)
        assert B<=h and len({index[g[0]+1] for g in long})==h
        assert all(A[index[g[0]+1]] in (3,4,5,7,8,9) for g in double)
        F = sum(t>=8 for t in A.values())
        r = q-F
        assert h<=r
        C = v+4*q
        assert 4*C>=7*h*h
        bound = F*q+(h-d)*(2*q-3*F)+d*(min(q,len(x)-len(A))-2*F+max(F,d))
        assert C>=bound
        counts.append((q,gamma,B,F,h,C))
        x,y = ([n-1-p for p in reversed(a)] for a in (x,y))
        stats["products"] += 1
    _,g,_,_,_,C = map(max,zip(*counts))
    for fwd,rev in (counts,counts[::-1]):
        assert fwd[1]+fwd[3]<=rev[0]+fwd[4]
        assert fwd[1]<=fwd[3]+rev[4]
    assert 100*C>=69*g*g
    assert 217**2*100*C>=69*100**2*(g+sum(z[2] for z in counts))**2


def payments(x,y,n,*,extended=False):
    if not len(grouping(x))>len(grouping(y))>0:
        return
    (a,s),(b,t) = prepare(x,y,2,extended=extended)
    if not s:
        return
    A = len(a)
    rows = (a,b)
    owners = [{g[-1]:h[-1] for g,h in v} for v in (s,t)]
    yprev = []
    for row in rows:
        order = [v for _,v,_ in row if v]
        yprev.append({u:order[i-1] for i,u in enumerate(order)})
    Y = set(y)
    for tie in (0,1):
        prices = {}
        charges = []
        for j in range(A):
            pairs = align(a,b,j,tie,Y,premium=True,n=n,extended=extended)
            actual = {}
            for l,r,w in pairs:
                side = int(l[0]%2!=x[0]%2)
                g = (l,r)[side]
                actual[side,g[-1]] = w
            uses = {}
            for i,(v,z) in enumerate(zip(a,b[j:]+b[:j])):
                if not v[2] and not z[2]:
                    continue
                side = tie if v[2]==z[2] else int(v[2]>z[2])
                (g,copy),_,_ = (v,z)[side]
                h = (z,v)[side][1]
                name = side,g[-1]
                uses.setdefault(name,[]).append((copy,h))
                price = actual[name]
                if g[-1] not in owners[side]:
                    assert (side,g[-1],h) not in prices
                    prices[side,g[-1],h] = price
            assert set(actual)==set(uses)
            for key,ls in uses.items():
                if len(ls)==2:
                    (i,f),(ii,h) = sorted(ls)
                    side,p = key
                    assert (i,ii)==(0,1) and yprev[1-side][h]==f
                    charges.append((side,p,f,h,actual[key]))
        paid = set()
        for side,p,f,h,cost in charges:
            pay = side,owners[side][p],h
            assert pay not in paid
            paid.add(pay)
            extra = prices[pay]-2-len(h)
            assert extra>=len(h)-1
            loss = 4+len(f)+len(h)-cost-extra
            stats["duplicates"] += 1
            stats["sizes "+str(len(f))+str(len(h))] += 1
            if len(h)==1:
                assert loss<=2
            elif len(f)==1:
                assert loss<=1
                if loss>0:
                    assert len(yprev[1-side][f])==1,(x,y,n,tie,side,p,f,h,cost,extra,rows)
                    stats["preceding single"] += 1
            elif loss>0:
                d = 2*side-1
                p = h[0]-3*d
                assert loss==1 and p in x and p-1 in Y and p+1 in Y
                if extended:
                    assert any(g[-1]==p for g in grouping(x[::d]))
                stats["two neighbors"] += 1


def boundary():
    rng = Random(981891)
    for m,M in [(255,320),(256,320),(256,321),(512,512),(512,633),
                (1536,1881),(2048,2505)]:
        n = 8*m
        x = sorted(rng.sample(range(0,n,2),m))
        y = set()
        while len(y)<M:
            p = rng.randrange(1,n-2,2)
            if p not in y and p+2 not in y:
                y.add(p)
                if len(y)<M:
                    y.add(p+2)
        selection = set(x)|y
        w = "".join("H" if p in selection else "P" for p in range(n))
        v = inspect(w,candidate(w))
        if (m,M) in [(256,321),(512,633),(1536,1881),(2048,2505)]:
            assert 4*v>=3*(m+1)
        if m>=512:
            assert 100000*v>69500*m-180000
        print(m,M,v,flush=True)


if __name__=="__main__":
    for n in range(3,15):
        for bits in product("HP",repeat=n):
            x,y = [[i for i in range(p,n,2) if bits[i]=="H"] for p in (0,1)]
            for a,b in [(x,y),(y,x)]:
                product_check(a,b,n)
                payments(a,b,n+4+n%2)
    print(stats,flush=True)
    rng = Random(9813)
    for i in range(1300):
        n = rng.randrange(25,200)
        x,y = [[i for i in range(j,n,2) if rng.randrange(8)<p] for j,p in
               enumerate(rng.choice([(4,3),(6,2),(4,4),(2,1),(7,6)]))]
        product_check(x,y,n)
        payments(x,y,n+4+n%2)
    print(stats,flush=True)
    boundary()
