"""Independent finite tests for S79 length estimates and cyclic selection."""

from collections import Counter
from itertools import groupby, product
from math import isqrt
from random import Random

from chain import plan
from check_joined import recount
from long_changes import sufficient as previous
from offsets import coefficient, kernel, select, sufficient, terms, threshold, worst
from reflected_sites import sufficient as any_sizes
from sparse import realize


def measure(pos,L):
    rows = [(c,len(list(g))) for c,g in groupby(i%2 for i in pos)]
    if len(rows)<2:
        return 0
    if rows[0][0]==rows[-1][0]:
        rows[0] = (rows[0][0],rows[0][1]+rows.pop()[1])
    lengths = [k for _,k in rows]
    if L>2 and min(lengths)<L:
        return 0
    a = sum(i%2 for i in pos)
    return min(a,len(pos)-a)+len(rows)-(lengths.count(1) if L==2 else 0)


def brute(w,c):
    best = [0,0,0]
    def iterate(i,pos):
        if i>=len(w):
            c["independent subsets"] += 1
            for j,L in enumerate((2,3,4)):
                best[j] = max(best[j],measure(pos,L))
            return
        iterate(i+1,pos)
        if w[i]=="H":
            iterate(i+2,pos+[i])
    iterate(0,[])
    return best


def numeric(c):
    for L in range(2,41):
        H = L+1
        for b in range(L,3*L+1):
            for d in range(b,3*L+1):
                x,y = max(1,2*L+1-b),max(1,2*L+1-d)
                assert kernel(b,d,L)<=y*(x-y)
                c["kernel"] += 1
        # Bound on a distribution with the optimizing rational tail probabilities.
        from fractions import Fraction
        for k in range(1,H+1):
            den = 1-sum((Fraction(1,2*j-1) for j in range(k+1,H+1)),Fraction())
            if den<=0:
                continue
            p = [min(1,k/(den*(2*j-1))) for j in range(1,H+1)]
            if sum(p)==k/den:
                break
        else:
            raise AssertionError(H)
        a = [p[i]-v for i,v in enumerate(p[1:]+[0])]
        assert sum(a)==1
        assert worst(L)==sum(min(i,j)*abs(i-j)*x*y for i,x in enumerate(a,1)
                             for j,y in enumerate(a,1))
        C = coefficient(L)
        for m in range(1,2001):
            r = threshold(m,L)
            assert C*(r-1)**2+4*m*(r-1)>=m*m
            assert C*(r-2)**2+4*m*(r-2)<m*m
            c["threshold"] += 1
    for n in range(17,401):
        old = isqrt(88*n*n)
        # Outside the old S76 condition. For each pair of counts and r
        # enumerate the allowed singletons; use only the integer form of (5).
        for m in range(1,n+1):
            for r in range(1,m+1):
                if 3*(2*r+m-3)+5*n>old:
                    break
                start = max(0,2*r-m)
                for z in range(start,2*r+1):
                    t = 2*r-z+m-n-2
                    if t<0 or 89*t*t+112*n*t<56*n*n:
                        break
                    assert 2*z<r
                    p = 356*r*r-728*r*z+280*z*z-9*r*max(0,5*r-m)
                    assert p>0
                    assert 112*m*(m+2*r-2)+p>56*m*(3*n+2)
                    assert 4*(m+r-1)>3*n+2
                    c["rounding"] += 1


def sample(m,r,L,rng,extra):
    # Mixed lengths, with most two-step gaps confined to one parity.
    sizes = [L]*(2*r)
    for p in (0,1):
        for _ in range(m-L*r):
            sizes[2*rng.randrange(max(1,r//3))+p] += 1
    pos = [0]
    for i,b in enumerate(sizes):
        if i:
            pos.append(pos[-1]+3)
        for _ in range(1,b):
            pos.append(pos[-1]+(2 if i%2==0 or rng.randrange(31)==0 else 4))
    chosen = set(pos)
    if extra:
        chosen.add(1)
    return "".join("H" if i in chosen else "P" for i in range(pos[-1]+1))


def main():
    c = Counter()
    for n in range(13):
        for w in map("".join,product("HP",repeat=n)):
            for L,v in enumerate(brute(w,c),2):
                value,h = select(w,L)
                assert all(w[i]=="H" for i in h) and all(j-i>=2 for i,j in zip(h,h[1:]))
                assert v==value==measure(h,L)
                c["optimizations"] += 1
    print("short",c,flush=True)
    numeric(c)
    print("counts",c,flush=True)
    rng = Random(79080)
    for L in range(2,7):
        for m in (40,50,60,70):
            r = threshold(m,L)
            if r*L>m:
                continue
            for extra in (False,True):
                w = sample(m,r,L,rng,extra)
                yes,h = sufficient(w,L)
                assert yes and terms(h,L)["guarantee"]>2*len(h)*((6*m+5)//8)
                k,pairs,moves = plan(w,extended=True)
                contacts = recount(w,realize(len(w),pairs,moves))
                assert len(contacts)>=k>=(6*m+13)//8
                c["walks"] += 1
                c["with HH"] += extra
                c["both earlier tests miss"] += not (previous(w)[0] or any_sizes(w)[0])
    print("all",c)


if __name__=="__main__":
    main()
