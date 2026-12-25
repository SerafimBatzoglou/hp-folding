"""S97. Count credits on concrete products and recount at the surplus boundary."""
from collections import Counter
from itertools import product
from random import Random
from audit_restore import grouping
from audit_matched_edges import classify
from audit_coupled_marks import inspect
from bilateral import cuts
from matched_edges import bonus, candidate

counts = Counter()


def reading(x,y,n):
    X,Y = grouping(x),grouping(y[::-1])
    I,J = set(x),set(y)
    edges = {p for p in x if p-1 in J}
    A = classify(X,edges,1)
    B = classify(Y,{p-1 for p in edges},-1)
    q = len(edges)
    gamma = sum(len(g)==2 and (g[-1]-1 in J or g[-1]+1 in J) for g in X)
    blocked = sum(g[-1]-1 in J and g[-1]+1 not in J for g in X)
    isolated = {p for p in edges if p-2 not in I and p+1 not in J}
    unmatched = {g[-1]+1 for g in X if len(g)==2 and g[-1]+1 in J and
                 g[-1]-1 not in J and g[-1]+2 not in I}
    assert all(A[g] in (3,4) for g in X if isolated.intersection(g))
    assert all(B[h] in (3,4) for h in Y if any(p+1 in isolated for p in h))
    gross = sum(bonus(i,j) for i in A.values() for j in B.values())
    loss = 0
    for pairs in cuts(X,Y):
        g,h = pairs[0]
        loss += bonus(A[g],B[h])
    retained = gross-loss
    a,b = len(I)-len(X),len(J)-len(Y)
    assert 2*gross>=min(q,a,b)**2
    assert 2*(retained+5*q)>=min(q,a,b)**2
    assert retained+5*q>=blocked*min(2*blocked,a)
    counts["readings"] += 1
    return q,gamma,isolated,unmatched,gross,retained,A,B


def check(x,y,n):
    if not x or not y:
        return
    x0,y0 = len(x)-len(grouping(x)),len(y)-len(grouping(y))
    dirs = [reading(x,y,n),
            reading([n-1-p for p in reversed(x)],[n-1-p for p in reversed(y)],n)]
    u = sum(z[0] for z in dirs)
    for (p,gamma,_,needed,gross,net,_,_),(q,_,isolated,_,gross2,net2,A,B) in (dirs,dirs[::-1]):
        assert q>=gamma and p+len(needed)>=gamma
        assert {n-i for i in needed}<=isolated
        g = min(gamma,y0)
        assert gross+gross2>=g*g and net+net2+9*u>=g*g
        delta = g-p
        if delta<=0:
            continue
        counts["removals"] += 1
        counts["isolated pairs removed"] += delta
        drop = set(sorted(isolated)[:delta])
        vals = Counter()
        for v,i in A.items():
            for w,j in B.items():
                vals[v[0] in drop,w[0]+1 in drop] += bonus(i,j)
        h = g-delta
        assert 2*vals[False,False]>=min(q-delta,x0-delta,y0-delta)**2
        assert vals[False,True]>=h*delta and vals[True,False]>=h*delta
        assert vals[True,True]==2*delta**2


def boundary():
    rng = Random(973814)
    for m in [383,384,385,512,640]:
        target = (1221*m+999)//1000+8
        for M,flip in ([(target+i,False) for i in (-1,0,1)]+[(target,True)] if m<500 else [(m,False)]):
            n = 10*m
            a,b = (M,m) if flip else (m,M)
            x = sorted(rng.sample(range(0,n,2),a))
            y = set()
            while len(y)<b:
                t = rng.randrange(1,n-2,2)
                if t not in y and t+2 not in y:
                    y.add(t)
                    if len(y)<b:
                        y.add(t+2)
            sites = set(x)|y
            w = "".join("H" if p in sites else "P" for p in range(n))
            v = inspect(w,candidate(w))
            if M>=((1227*m+999)//1000+7 if m<384 else target):
                assert 4*v>=3*(m+1)
            if m>=512:
                assert 100000*v>=69420*m-205000
            if m>=640:
                assert 100000*v>=69400*m-155000
            print(m,M,"sparse majority" if flip else "sparse minority",v,flush=True)


if __name__=="__main__":
    for n in range(3,15):
        for mask in product("PH",repeat=n):
            x,y = [[p for p in range(j,n,2) if mask[p]=="H"] for j in (0,1)]
            check(x,y,n)
            check(y,x,n)
    rng = Random(978012)
    for _ in range(450):
        n = rng.randrange(22,151)
        x,y = [[p for p in range(j,n,2) if rng.randrange(5)<3] for j in (0,1)]
        check(x,y,n)
    print(counts,flush=True)
    boundary()
