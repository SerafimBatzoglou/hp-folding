"""S92. Literal cap geometry, availability and counting at every chosen product cut."""
from collections import Counter
from itertools import product
from random import Random
from audit_coupled_marks import inspect,stats
from audit_matched_edges import classify
from audit_restore import grouping
from bilateral import draw
from matched_edges import plans, fold, candidate, threshold
from unit_switch import costs

counts = Counter()


def local():
    for distance in range(5,101,2):
        for middle in (3,5,9,17):
            for direction in (-1,1):
                for kind,out,r in (("opening",3,0),("opening",2,2),("vertical opening",4,2)):
                    n = distance+middle+r
                    x = 0
                    y = (-direction*distance)%n
                    z = (y-direction*r)%n
                    coords = draw("H"*n,[(direction,x,y,z,kind,out)],joined=True)
                    inspect("H"*n,coords)
                    a,b = (x-direction)%n,(y+direction)%n
                    assert abs(a-b)>1 and abs(a-b)<n-1
                    assert sum(abs(k-t) for k,t in zip(coords[a],coords[b]))==1
                    counts["explicit shapes"] += 1


def check(w,x,y,physical):
    if not x or not y:
        return
    X,Y = grouping(x),grouping(y[::-1])
    n = len(w)+4+len(w)%2
    q = sum(j+1 in x for j in y)
    u = q+sum(j-1 in x for j in y)
    A = classify(X,{i for i in x if i-1 in y},1)
    B = classify(Y,{i for i in y if i+1 in x},-1)
    K = []
    for i in x:
        if not K or i-K[-1]>2:
            K.append(i)
    p = sum(abs(a-b)==1 for a in K for b in y)
    v = sum(a-1 in y for a in K)
    r = max(0,q-u+p)
    s = max(v,(q+1)//2)
    assert sum(a in [3,4,8] for a in A.values())>=r
    assert sum(b>=3 for b in B.values())>=s
    seen = set()
    stops = []
    bonus = value = 0
    for val,h,pairs in plans(x,y,n):
        g,t = pairs[0]
        gap = (g[0]-t[0])%n
        first = g[0]-1,t[0]+1
        use = first[0] in y and first[1] in x and gap>3
        if gap<=3 and first[0] in y and first[1] in x:
            stops.append((g,t))
        assert val==h//2-costs(pairs,n)+int(use)
        if use:
            assert abs(first[0]-first[1])>=3
            assert set(first).isdisjoint(i for pair in pairs for arm in pair for i in arm)
            counts["cap gains"] += 1
        for a,b in pairs:
            assert (a,b) not in seen
            seen.add((a,b))
        base = sum(2+len(a)*len(b) for a,b in pairs)
        bonus += h-base+2*int(use)
        value += val
        if physical or use and len(w)<=42:
            walk = fold(w,h,pairs)
            assert inspect(w,walk)>=val
            if use:
                i,j = first
                assert sum(abs(x-y) for x,y in zip(walk[i],walk[j]))==1
        counts["cuts"] += 1

    # A singly marked singleton may share an exceptional endpoint with a double.
    # The proof uses uniqueness only on the three indicated products.
    for subset in [[(a,b) for a,b in stops if min(A[a],B[b])>=8],
                   [(a,b) for a,b in stops if A[a]==5 and B[b] in (3,4,8)],
                   [(a,b) for a,b in stops if B[b]==5 and A[a] in (3,4,8)]]:
        assert len(subset)==len({a for a,b in subset})==len({b for a,b in subset})
    if len(stops)>min(len({a for a,b in stops}),len({b for a,b in stops})):
        counts["shared openings"] += 1
    for a,b in product(X,Y):
        if (a,b) not in seen:
            assert A[a]!=5 and B[b]!=5
    def parts(d):
        f = list(d.values())
        return sum(t>=3 for t in f),sum(t>=8 for t in f),f.count(5),f.count(6)
    R,l,c,e = parts(A)
    S,m,d,k = parts(B)
    assert c+d+k<=S and c+d+e<=R
    main = max(0,R*S-c*k-d*e-R-S-min(R-c,S-d))
    add = max(0,l*m-2*min(l,m))+c*(c-1)+d*(d-1)
    lower = max(0,4*q-21,(7*q*q-48*q+15)//16,r*s-r-s-min(r,s))
    assert bonus>=main+add and bonus>=lower
    assert 2*value>=len(x)*len(y)+2*len(X)*len(Y)-len(X)-len(Y)-2*u+bonus
    counts["orders"] += 1


def main():
    local()
    for t in range(4,12):
        for bits in product("HP",repeat=t):
            w = "".join(bits)
            x,y = [[i for i in range(j,t,2) if w[i]=="H"] for j in [0,1]]
            check(w,x,y,True)
            check(w,y,x,True)
    rng = Random(920031)
    for t in range(520):
        n = rng.randrange(12,115)
        w = ''.join(rng.choice("HHHHP") for _ in range(n))
        x,y = [[i for i in range(j,n,2) if w[i]=="H" and rng.random()<.89] for j in (0,1)]
        check(w,x,y,t%81==0)
        check(w,y,x,t%81==0)
        inspect(w,candidate(w))
    for m in (17,18,22,26,27,30,31,32,41,42,43,44,57,66,67,80,81,83):
        for other in (m+1,threshold(m)):
            w = "HH"*m+"HP"*(other-m)
            inspect(w,candidate(w))
    print(counts,stats)


if __name__=="__main__":
    main()
