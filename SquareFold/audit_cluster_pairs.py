"""S119. Selection by subsets, matching by fixed-cut subsequences, literal walks."""
from collections import Counter
from itertools import product
from random import Random

import cluster_pairs as cp
from audit_coupled_marks import inspect
from solve import best
from sparse import ceiling

stats = Counter()
rng = Random(119)


def cut_optimum(a,b):
    """Choose the cut and split explicitly. Solve two disjoint linear lists."""
    n = len(a)
    high = 0
    for i in range(n):
        f = a[i:]+a[:i]
        r = (b[i:]+b[:i])[::-1]
        row = [0]*(n+1)
        for j,u in enumerate(f):
            prev,row = row,[0]
            for k,v in enumerate(r[:n-1-j]):
                pay = max(u,v) if (u==0<v or v==0<u) else 0
                row.append(max(prev[k+1],row[-1],prev[k]+pay))
            high = max(high,row[-1])
    return high


def compressed(row):
    # Repeatedly cancel adjacent X-token pairs in a circular linked order.
    keep = [i for i,t in enumerate(row) if t>=0]
    while len(keep)>row.count(0)-sum(t>0 for t in row):
        j = next(j for j,i in enumerate(keep) if row[i]>0 and not row[keep[j-1]])
        keep.pop(j)
        keep.pop(j-1)
    assert keep and all(row[i]==0 for i in keep)
    a = keep[0]
    stops = set(keep)
    sizes = [0]
    for j in range(a+1,a+len(row)):
        i = j%len(row)
        if i in stops:
            sizes.append(0)
        elif row[i]>0:
            sizes[-1] += 1
    return max(sizes),sizes,row.count(4)


def check_weight(a,b,t):
    x = a.count(0)
    y = 2*a.count(4)+a.count(3)
    assert y==2*b.count(4)+b.count(3)
    if min(a.count(4),b.count(4))<=y-x:
        return
    v,u = sorted((compressed(a),compressed(b[::-1])))
    c = sum(min(i,j) for i in v[1] for j in u[1])
    base = 6*x*y-3*y*y+2*(y-x)*(v[2]+u[2])
    assert 2*x*t>=base+3*c+v[2]
    stats["weighted inequalities"] += 1


def physically(w,p,h,exact=False):
    xs = [i for i in h if i%2==p]
    ys = [i for i in h if i%2!=p]
    x = min(len(xs),len(ys))
    price,plan = cp.match(w,p,h)
    if x:
        n = len(w)+4+len(w)%2
        kept = sorted(xs[:x]+ys[:x+x%2])
        a,b,_,_ = cp.tokens(kept,p,n)
        t,pairs = cp.maximum(a,b)
        assert sum(a[i]+b[j] for i,j in pairs)==t<=price
        check_weight(a,b,t)
        if exact:
            assert t==cut_optimum(a,b)
            stats["cut optima"] += 1
        assert x<3 or 2*t>=3*(x+1)
        if a.count(4)!=b.count(4):
            stats["unequal heavy counts"] += 1
        assert x<3 or 2*price>=3*(x+1)
    walk = cp.fold(w,(price,plan))
    actual = inspect(w,walk)
    assert 2*actual>=price
    if x>=3:
        assert actual>=(3*x+6)//4
    stats["physical folds"] += 1


def subsets(n):
    for p in (0,1):
        possible = []
        for k in range(1<<n):
            if k&(k<<1):
                continue
            x = [j for j in range(p,n,2) if k>>j&1]
            y = [j for j in range(1-p,n,2) if k>>j&1]
            if any(i+2 in x and i+4 in x for i in x):
                continue
            heads = [j for j in y if j-2 not in y]
            if any(sum(1 for _ in cluster)%2 for cluster in y_groups(y,heads)):
                continue
            possible.append((k,min(len(x),len(y))))
        for mask in range(1<<n):
            w = "".join("PH"[mask>>i&1] for i in range(n))
            z = max(z for a,z in possible if a&mask==a)
            h = cp.select(w,p)
            assert z==min(sum(i%2==r for i in h) for r in (0,1))
            stats["selection optima"] += 1
            if z:
                physically(w,p,h,True)


def y_groups(y,heads):
    for i in heads:
        group = []
        while i in y:
            group.append(i)
            i += 2
        yield group


def run_profiles():
    for k in range(1,7):
        for sizes in product((2,4,6),repeat=k):
            j = 0
            cc = []
            for size in sizes:
                cc.append(list(range(j,j+2*size,2)))
                j += 2*size+2
            labels = cp.prices(cc)
            for q in range(1,len(labels)-labels.count(-1)+1):
                groups = list(cp.assign(cc,q))
                assert sum(1+(a=="C") for a,_ in groups)==q
                assert sum(dict(A=4,B=3,C=6)[a] for a,_ in groups)==sum(labels[:q])
                flat = [i for _,g in groups for i in g]
                assert sorted(set(flat))==flat
                assert all(b-a==2 for _,(a,b) in groups)
                for i,(a,g) in enumerate(groups):
                    if a=="C":
                        assert g[-1]<cc[-1][-1]
                    if not i:
                        continue
                    old,prev = groups[i-1]
                    if g[0]==prev[1]+2:
                        assert old==a=="A"
                    elif old=="A":
                        if i==1:
                            assert a!="B"
                        else:
                            assert prev[0]==groups[i-2][1][-1]+2
                stats["run profiles with quota"] += 1


def structured():
    for t in range(360):
        h = []
        def put(d):
            h.append(h[-1]+d if h else t%2)
        for r in range(rng.randrange(1,10)):
            put(rng.choice((3,3,5,7)))
            short = False
            for _ in range(rng.randrange(1,10)):
                d = rng.choice((4,4,6,12) if short else (2,2,2,4,6))
                put(d)
                short = d==2
            sizes = rng.choice(((2,2,4),(4,2,2),(2,4),(2,),(4,),(2,2,2),(6,4,2)))
            for i,size in enumerate(sizes):
                put(rng.choice((4,6,8)) if i else rng.choice((3,3,5,9)))
                for _ in range(size-1):
                    put(2)
        w = "".join("H" if i in h else "P" for i in range(h[-1]+1+t%3))
        p = h[0]%2
        physically(w,p,h,len(h)<=20)
        if t%3==0:
            fuller = "".join("H" if c=="H" or rng.randrange(4)==0 else "P" for c in w)
            physically(fuller,p,cp.select(fuller,p))
        if t<6:
            assert 8*inspect(w,best(w))>=3*ceiling(w)
            stats["full solver"] += 1


if __name__=="__main__":
    run_profiles()
    for n in range(12):
        subsets(n)
    structured()
    print(dict(stats))
