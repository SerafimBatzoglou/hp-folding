"""Physical and counting audit for S88. No tables from either induction are used."""
from collections import Counter
from itertools import product
from random import Random
from coupled_marks import plans,fold,candidate

stats = Counter()


def inspect(w,walk):
    assert len(w)==len(walk)==len(set(walk))
    def adjacent(i,j):
        return sum(abs(a-b) for a,b in zip(walk[i],walk[j]))==1
    assert all(adjacent(i,i+1) for i in range(len(w)-1))
    contacts = sum(adjacent(i,j) for j,h in enumerate(w) if h=="H"
                   for i in range(j-1) if w[i]=="H")
    stats["drawings"] += 1
    stats["contacts"] += contacts
    return contacts


def check(w,x,y,all_plans):
    n = len(w)+len(w)%2+4
    if not x or not y:
        return
    # Independent spacing count and a fixed set of thinned centers.
    def spaced(h):
        t = []
        for i in h:
            if not t or i>=t[-1]+4:
                t.append(i)
        return t
    K = spaced(x)
    a,b = len(K),len(spaced(y))
    d = len(x)-a
    p = sum(abs(i-j)==1 for i in K for j in y)
    u = sum(abs(i-j)==1 for i in x for j in y)
    assert p<=len(y) and p<=u<=p+2*d
    best = total = 0
    for rev in (False,True):
        if rev:
            w = w[::-1]
            x,y,K = ([len(w)-1-i for i in reversed(h)] for h in (x,y,K))
        v = sum(i-1 in y for i in K)
        h = max(0,v-d)*max(0,v-3)
        extra = value = 0
        rows = list(plans(x,y,n))
        data = max(rows,default=None,key=lambda t:t[0])
        used = set()
        for row in rows:
            val,raw,matches = row
            value += val
            bonus = 0
            for k,(r,s) in enumerate(matches):
                assert (r,s) not in used
                used.add((r,s))
                if k and len(r)==1 and r[0]-1 in y and any(j+1 in x for j in s):
                    bonus += 1
                    stats["internal" if s[0]+1 not in x else "entry"] += 1
            assert raw==sum(2+len(r)*len(s) for r,s in matches)+2*bonus
            stats["cuts"] += 1
            extra += bonus
            if all_plans or row is data:
                actual = inspect(w,fold(w,raw,matches))
                assert actual>=val
                best = max(best,val)
        assert extra>=h,(w,x,y,K,v,h,extra)
        assert 2*value>=len(x)*len(y)+2*a*b-a-b-2*u+2*h
        total += extra

    assert total>=4*(u-4*d-6)
    assert 2*(a+b)*best>=len(x)*len(y)+2*a*b-a-b-2*u+total
    stats["selections"] += 1


def main():
    rng = Random(880088)
    for size in range(4,11):
        for letters in product("HP",repeat=size):
            w = "".join(letters)
            x,y = [[i for i in range(j,size,2) if w[i]=="H"] for j in (0,1)]
            check(w,x,y,True)
            check(w,y,x,False)
    for t in range(420):
        n = rng.randrange(10,125)
        p = rng.uniform(.3,1)
        w = "".join("H" if rng.random()<p else "P" for _ in range(n))
        x,y = [[i for i in range(j,n,2) if w[i]=="H" and rng.random()<.85] for j in (0,1)]
        check(w,x,y,t%80==0)
        check(w,y,x,False)
        inspect(w,candidate(w))
    for s in ("HH","HHHPH","HHHPPH","HHPPHPH","HHHHPHPH","HHPPPHHPPHPHH"):
        w = (s*35)[:150]
        x,y = [[i for i in range(j,len(w),2) if w[i]=="H"] for j in (0,1)]
        check(w,x,y,False)
        check(w,y,x,False)
    print(stats)


if __name__=="__main__":
    main()
