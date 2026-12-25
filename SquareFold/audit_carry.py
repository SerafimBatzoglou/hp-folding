"""Selection and arithmetic audits independent of the move generator."""

from itertools import combinations, product
from random import Random

from audit_bridge import lower
from carry import select
from check_carry import physical
from collections import Counter


def legal(h,p,n=None):
    # No component tags. Check all pairs of centers and the distances to Y.
    centers = [i for i in h if i%2==p]
    others = [i for i in h if i%2!=p]
    def distance(i,j):
        d = abs(i-j)
        return d if n is None else min(d,n-d)
    if any(distance(i,j)==4 for i,j in combinations(centers,2)):
        return None
    near = {i for i,j in product(centers,others) if distance(i,j)<7}
    if any(distance(i,j)<5 for i,j in product(centers,others)):
        return None
    todo = set(centers)
    while todo:
        comp = {todo.pop()}
        while True:
            add = {i for i in todo if any(distance(i,j)<8 for j in comp)}
            if not add:
                break
            todo -= add
            comp |= add
        count = sum(distance(i,j)==2 for i,j in combinations(comp,2))
        if count>1 or count and comp&near:
            return None
    return lower(2*len(centers),len(others)),len(h),len(others)


def subsets(n):
    joins = 0
    for p in (0,1):
        rows = []
        for mask in range(1<<n):
            h = [i for i in range(n) if mask>>i&1]
            v = legal(h,p)
            rows.append(v or (-1,-1,-1))
            if v and n%2==0 and {0,n-1}<=set(h):
                assert legal(h[1:-1],p,n)
                joins += 1
        for j in range(n):
            for mask in range(1<<n):
                if mask>>j&1:
                    rows[mask] = max(rows[mask],rows[mask^(1<<j)])
        for mask,best in enumerate(rows):
            word = "".join("H" if mask>>j&1 else "P" for j in range(n))
            h = select(word,p)
            assert all(word[i]=="H" for i in h) and sorted(set(h))==h
            assert legal(h,p)==best
    print(2<<n,"subset maxima,",joins,"circular checks",flush=True)


def arithmetic():
    tests = 0
    for m in range(17,10001):
        for x,y in [(m,m),(m+1,m),(m+2,m),(m,m+1)]:
            u = 2*m+(1 if x==y or x==m+1 and m%4==2 else 2)
            f = lower(2*x,y)
            if x==y and m%4==1:
                assert 8*f>=6*m
                f = max(f,1+lower(2*x-2,y-1))
            assert 8*f>=3*u, (m,x,y,u,f)
            tests += 1
    print(tests,"rounding checks",flush=True)


def seams():
    # Both extremes have a short pair. Deletion leaves a 5-step crossing.
    rng = Random(828760)
    c = Counter()
    for k in range(180):
        a = 4*rng.randint(4,12)+1
        mid = list("X"*(a-2)+"Y"*(a-2))
        rng.shuffle(mid)
        labels = "XX"+"".join(mid)+"YY"
        h = [0]
        short = False
        for i,(l,r) in enumerate(zip(labels,labels[1:])):
            d = 7
            if l==r=="X":
                d = 2 if i==0 else rng.choice((6,8) if short else (2,6,8))
                short = d==2 or short and d==6
            if l==r=="Y":
                d = 2 if i==len(labels)-2 else rng.choice((2,4,8))
            h.append(h[-1]+d)
            if l!=r:
                short = False
        n = h[-1]+1
        hs = set(h)
        w = "".join("H" if j in hs else "P" for j in range(n))
        for word,sites,p in ((w,h,0),(w[::-1],[n-1-i for i in reversed(h)],1)):
            assert legal(sites,p) and legal(sites[1:-1],p,n)
            assert n-sites[-2]+sites[1]==5
            actual = physical(word,sites[1:-1],p,c,True)
            assert 8*actual>=3*(2*a+1)
    print(c)


if __name__=="__main__":
    arithmetic()
    subsets(16)
    seams()
