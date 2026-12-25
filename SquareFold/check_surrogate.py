"""Audit the surrogate-partner argument without relying on the geometry proof."""

from collections import Counter
from itertools import product
from random import Random

from audit_bridge import lower
from audit_carry import legal
from check_balance import optimal
from check_joined import recount
from sparse import ceiling
from surrogate import draw, guarantee, prepare, select, separate


def interval_check(h,p,k,c):
    # Look at all contiguous arcs in the linearization, including partial Y ends.
    assert h[0]%2!=p
    hits,arc = separate(h,p,k)
    n = len(h)
    if arc:
        _,xs,ys = arc[0]
        assert len(xs)==k//2+1 and len(ys)==k-1
        assert not (set(xs)&set(ys)) and set(xs+ys)<=set(h)
        assert all(i%2==p for i in xs) and all(i%2!=p for i in ys)
        inds = [h.index(i) for i in xs+ys[::-1]]
        assert len(set(inds))==len(inds)
        assert sum(i>j for i,j in zip(inds,inds[1:]+inds[:1]))==1
        c["surplus arcs"] += 1
        return
    assert all(z%2==p and z in h for z in hits)
    x = sum(z%2==p for z in h)
    assert k*len(hits)<=2*x
    for i in range(1,n):
        centers = outside = 0
        for j in range(i,n):
            if h[j]%2==p:
                centers += 1
                outside += 2-int(h[j] in hits)
            if n-x-(j-i+1-centers)>=k-1:
                assert outside<k
            c["subintervals"] += 1
    c["stabbings"] += 1
    c["hits"] += len(hits)


def word(labels,rng):
    h = [rng.randrange(2)]
    used = False
    for a,b in zip(labels,labels[1:]):
        if a!=b:
            d = rng.choice((7,9,13))
        elif a=="Y":
            d = rng.choice((2,4,6,18))
        else:
            d = rng.choice((6,6,8,10) if used else (2,2,6,8,10))
        used = d==2 and a==b=="X" or used and d==6 and a==b=="X"
        h.append(h[-1]+d)
    p = h[labels.index("X")]%2
    hh = set(h)
    w = "".join("H" if i in hh else "P" for i in range(h[-1]+1))
    return w,h,p


def physical(w,h,p,plan,extra,k,c):
    v,claimed,path = draw(w,plan,extra=extra)
    exact = recount(w,v)
    edges = {tuple(sorted(pair)) for pair in claimed}
    assert len(edges)==len(claimed)>=k and edges<=exact
    assert all(i in h and j in h and i%2==p and j%2!=p for i,j in claimed)
    if extra is not None:
        if path[extra]=="W":
            c["shared or carried"] += 1
        elif plan[extra][0]==plan[extra+1][0]:
            c["slide"] += 1
        else:
            c["square"] += 1
            if path[extra+1:extra+3]=="HW":
                c["square then short"] += 1
    c["walks"] += 1
    c["claimed"] += len(edges)
    return len(exact)


def circles():
    c = Counter()
    rng = Random(6174197)
    for n in range(3,15):
        for z in product("XY",repeat=n-1):
            labels = "Y"+"".join(z)
            x = labels.count("X")
            if not x:
                continue
            b = n-x
            w,h,p = word(labels,rng)
            for k in range(4,min(2*x,b+1)+1,2):
                interval_check(h,p,k,c)
            k = guarantee(2*x,b)
            if k<=lower(2*x,b):
                continue
            assert k==lower(2*x,b+1)
            plan,extra = prepare(h,p,k)
            physical(w,h,p,plan,extra,k,c)
            c["past token maximum"] += optimal(labels.replace("X","XX"))<k
    print(c,flush=True)


def formerly_open():
    rng = Random(3501)
    c = Counter()
    for m in range(22,87,4):
        for iteration in range(24):
            middle = list("X"*(m-3)+"Y"*(m-2))
            rng.shuffle(middle)
            w,h,p = word("YXX"+"".join(middle)+"XXY",rng)
            w = w[h[0]:]
            h = [z-h[0] for z in h]
            p = 1
            assert ceiling(w)==2*m+2
            k = guarantee(2*m+2,m)
            assert k==3*(m//4)+3
            plan,extra = prepare(h,p,k)
            assert 8*physical(w,h,p,plan,extra,k,c)>=3*ceiling(w)
            c["multiple short gaps"] += sum(j-i==2 and i%2==p
                                              for i,j in zip(h,h[1:]))>=2
    print(c,flush=True)


def arithmetic():
    for x in range(301):
        for y in range(301):
            base = lower(2*x,y)
            d = guarantee(2*x,y)
            assert base<=d<=base+1
            assert d<=guarantee(2*x+2,y) and d<=guarantee(2*x,y+1)
            if d>base:
                assert d>=3 and lower(2*x-(0 if d%2 else 2*x//d),y+1)>=d
    for m in range(6,100003,4):
        assert 8*guarantee(2*m+2,m)>=3*(2*m+2)
    print("90,601 count checks, 25,000 endpoint checks",flush=True)


def subsets(n):
    for p in (0,1):
        tab = []
        for mask in range(1<<n):
            h = [i for i in range(n) if mask>>i&1]
            if legal(h,p) is None:
                tab.append(-1)
            else:
                x = sum(i%2==p for i in h)
                tab.append(guarantee(2*x,len(h)-x))
        for j in range(n):
            for mask in range(1<<n):
                if mask>>j&1:
                    tab[mask] = max(tab[mask],tab[mask^(1<<j)])
        for mask,k in enumerate(tab):
            w = "".join("H" if mask>>i&1 else "P" for i in range(n))
            h = select(w,p,guarantee)
            x = sum(i%2==p for i in h)
            assert legal(h,p) and all(w[i]=="H" for i in h)
            assert guarantee(2*x,len(h)-x)==k
    print(2<<n,"subset maxima",flush=True)


if __name__=="__main__":
    arithmetic()
    circles()
    formerly_open()
    subsets(15)
