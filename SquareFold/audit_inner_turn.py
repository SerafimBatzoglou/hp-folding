"""S94. Rebuild incidences and every overlap charge from actual word indices."""
from collections import Counter
from itertools import product
from random import Random
from audit_restore import grouping
from audit_matched_edges import classify
from audit_coupled_marks import inspect, stats
from matched_edges import candidate, bonus, plans, fold
from bilateral import cuts
from check_inner_counts import bound

counts = Counter()


def audit(word,x,y,draw):
    if not x or not y:
        return
    X,Y = grouping(x),grouping(y[::-1])
    n = len(word)+4+len(word)%2
    A = classify(X,{p for p in x if p-1 in y},1)
    B = classify(Y,{p for p in y if p+1 in x},-1)
    edges = [(p,p-1) for p in x if p-1 in y]
    q = len(edges)
    u = q+sum(p+1 in y for p in x)
    idx = {p:i for arm in (X,Y) for unit in arm for i,p in enumerate(unit)}
    z = sum(idx[a]==idx[b]==1 for a,b in edges)
    e = sum(idx[a]==idx[b]==0 for a,b in edges)

    def census(types):
        return tuple(sum(v in group for v in types.values())
                     for group in ((8,9),(5,),(6,7),(3,4)))
    P,Q = census(A),census(B)
    f,c,i,R = P
    g,d,j,S = Q
    assert e==q-f-i-g-j+z
    # The product is rebuilt separately from the solver's yielded (truncated) lists.
    actual = iter(plans(x,y,n,inner=True))
    total = gain = h = cross = short = weak = 0
    seen = set()
    for pairs in cuts(X,Y):
        counts["cuts"] += 1
        for p in pairs:
            assert p not in seen
            seen.add(p)
        (a,b),(v,w) = pairs[0],pairs[-1]
        delta = (w[0]-v[0])%n
        gap = (a[0]-b[0])%n
        inward = delta<=(len(v)+len(w)-2)*2
        if inward:
            counts["distance "+str(delta)] += 1
            h += delta==1 and len(v)==len(w)==2
            cross += delta==3
            weak += delta==1 and (A[v] in (6,7) or B[w] in (6,7))
            assert (A[v]>=3 and B[w]>=3 and 5 not in (A[v],B[w]))
            assert sum(abs(k-l)==1 for k in v for l in w)*2==2+len(v)*len(w)
            last = 3+int(delta==1 or min(A[v],B[w])>=8)
            credit = last-2*int(delta==1)
            assert credit>=bonus(A[v],B[w])
            gain += credit
            if len(pairs)==1:
                counts["single match allowance"] += 1
                total += 2
                continue
            plan = pairs[:-1]+[(v[:1],w[:1])]
        else:
            plan = pairs
        prefix = pairs[:-1] if inward else pairs
        inc = sum(bonus(A[l],B[r]) for l,r in prefix[1:])
        both = a[0]-1 in y and b[0]+1 in x
        cap = both and gap>=5
        short += both and gap==3
        gain += inc+2*cap
        weight = sum(2+len(l)*len(r) for l,r in prefix)+inc+(last if inward else 0)
        price = weight//2+cap-(gap==1)-((plan[-1][1][-1]-plan[-1][0][-1])%n==1)
        value,want,kept = next(actual)
        assert (value,want,kept)==(price,weight,plan)
        total += value
        if inward:
            old,_,oldplan = next(actual)
            assert oldplan==prefix
            counts["strict improvement"] += value>old
        if draw or inward and len(word)<=48:
            walk = fold(word,weight,plan)
            assert inspect(word,walk)>=value
    assert next(actual,None) is None and len(seen)==len(X)*len(Y)
    assert z==cross and weak>=max(i-z,0)+max(j-z,0)
    l,m = max(0,d-R),max(0,c-S)
    assert short<=min(f+c-l,g+d-m,q-f-i+c-e,q-g-j+d-e)
    if h==f==g>0 and not (R or S or c or d):
        assert short<h
        counts["forced break"] += 1
    assert gain>=bound(q,P,Q,z,h)
    assert gain>=4*q-11 and 16*gain>=7*q*q-32*q
    assert 2*total>=len(x)*len(y)+2*len(X)*len(Y)-len(X)-len(Y)-2*u+gain
    counts["orientations"] += 1


def main():
    for size in range(4,12):
        for bits in product("HP",repeat=size):
            word = "".join(bits)
            a,b = [[i for i in range(p,size,2) if word[i]=="H"] for p in (0,1)]
            audit(word,a,b,True)
            audit(word,b,a,True)
    rng = Random(940026)
    for t in range(600):
        n = rng.randrange(12,108)
        word = "".join(rng.choice("HHHHP") for _ in range(n))
        a,b = [[i for i in range(p,n,2) if word[i]=="H" and rng.random()<.9] for p in (0,1)]
        audit(word,a,b,t%90==0)
        audit(word,b,a,t%90==0)
        inspect(word,candidate(word))
    for m in [17,18,21,28,31,38,39,41,54,80,158,256,287,288,429]:
        word = "HPHHPPPH"* (m//2)+"HH"*(m%2)
        assert sum(c=="H" for c in word[::2])==m
        assert inspect(word,candidate(word))*100000>=34622*(2*m+1)-108100
    for m in range(17,27):
        for extra in (6,7):
            r = (1227*m+999)//1000+extra
            word = "HH"*m+"HP"*(r-m)
            value = inspect(word,candidate(word))
            if extra==7:
                assert 4*value>=3*(m+1)
    print(counts)
    print(stats)


if __name__=="__main__":
    main()
