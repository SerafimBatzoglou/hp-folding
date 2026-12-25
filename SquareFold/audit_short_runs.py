"""S99. Compare the run projection with actual positions and audited walks."""
from collections import Counter
from itertools import product
from random import Random
from audit_restore import grouping
from audit_matched_edges import classify
from audit_coupled_marks import inspect,stats
from check_short_runs import credit
from replay_short_runs import directed
from matched_edges import bonus, candidate, plans
from check_inner_counts import bound

hits = Counter()


def audit(word):
    sites = {p for p,h in enumerate(word) if h=="H"}
    runs = []
    def flank(p,d):
        t = 0
        while p+2*d in sites:
            p += 2*d
            t += 1
        if t>3:
            hits["long flanks"] += 1
            t = 2+t%2
        return t
    for p in sorted(sites):
        if p-1 not in sites and p+1 in sites:
            j = p+1
            while j+1 in sites:
                j += 1
            runs.append((j-p,p%2,flank(p,-1),flank(j,1)))
    if not runs:
        return
    u = sum(n for n,*_ in runs)
    if len(runs)>1 and any(word[a:a+5]=="HHPHH" for a in range(len(word)-4)):
        hits["joined runs"] += 1
    x,y = [sorted(p for p in sites if p%2==i) for i in (0,1)]
    K = set()
    for p in x:
        if p-2 not in K:
            K.add(p)
    scores = []
    upper = []
    for d in (1,-1):
        X,Y = grouping(x[::d]),grouping(y[::-d])
        edges = [(p,p-d) for p in x if p-d in sites]
        q = len(edges)
        A = classify(X,{p for p,j in edges},d)
        B = classify(Y,{j for p,j in edges},-d)
        def census(types):
            return tuple(sum(v in group for v in types.values())
                         for group in ((8,9),(5,),(6,7),(3,4)))
        f,g = census(A),census(B)
        assert sum(i in K for i,j in edges)<=q-max(f[0],g[0])
        z = h = raw = 0
        for l,r in product(X,Y):
            a,b = A[l],B[r]
            gap = d*(r[0]-l[0])
            if 0<gap<=2*(len(l)+len(r)-2):
                raw += 2 if gap==1 else 3+int(min(a,b)>=8)
                z += gap==3
                h += gap==1 and len(l)==len(r)==2
            elif l[0]-d in sites and r[0]+d in sites and gap not in (-1,-3):
                raw += bonus(a,b)
        assert raw==credit(runs,d<0)==directed(runs,d<0),(word,runs,d,raw)
        longs = tuple(sum(v==8 for v in types.values()) for types in (A,B))
        assert f[3]+g[3]+sum(longs)==len(runs)+2*q-u
        bnd = bound(q,f,g,z,h,longs)
        scores.append(max(raw,bnd))
        n = len(word)+4+len(word)%2
        xx,yy = (x,y) if d==1 else ([len(word)-1-i for i in x[::-1]],
                                   [len(word)-1-i for i in y[::-1]])
        v = max(2,max((o for o,_,_ in plans(xx,yy,n,inner=True)),default=0))
        upper.append(2*(len(X)+len(Y))*v-len(x)*len(y)-2*len(X)*len(Y)+len(X)+len(Y)+2*u)
        assert upper[-1]>=scores[-1]
        hits["readings"] += 1
    assert max(scores)>=2*u-10


def main():
    for size in range(2,14):
        for v in product("HP",repeat=size):
            audit("".join(v))
    rng = Random(99007)
    for i in range(500):
        w = "".join(rng.choice("HHHHP") for _ in range(rng.randrange(16,97)))
        audit(w)
    for u in (10,12,14):
        for a in range(1,u):
            for length in range(1,10):
                w = "HP"*5+"H"*(a+1)+"P"+"HP"*length+"H"*(u-a+1)+"PH"*4
                audit(w)
                audit(w[::-1])
    # Ordered words with the newly required counts. Use exact coordinates.
    for m in [27,28,*range(53,249,13)]:
        for extra in (0,1):
            p = list(range(2*m+extra))
            if extra:
                p[-1] += 2*rng.randrange(1,16)
            w = "".join("H" if i in p else "P" for i in range(p[-1]+1))
            v = inspect(w,candidate(w))
            assert 26*(v+1)>=9*(2*m+1+extra)
            assert 100000*v>=34622*(2*m+1+extra)-105332
    # Reproduce mixed inventories at the two small exceptional sizes.
    # Start with one long H run. Add separated singletons and doubles,
    # keeping the parity counts and the prescribed double counts exact.
    for m,N,L,x,y in [(27,27,27,4,13),(28,29,28,5,13),(28,29,28,4,13)]:
        for length in range(2,4*x+2):
            for parity in (0,1):
                w = "P"*parity+"H"*length
                parts = []
                for i,h,duos in [(0,N,x),(1,L,y)]:
                    a = w[i::2].count("H")
                    pairs = duos-a//2
                    assert pairs>=0 and h>=a+2*pairs
                    parts += [(i,"HPH")]*pairs+[(i,"H")]*(h-a-2*pairs)
                rng.shuffle(parts)
                for i,part in parts:
                    w += "P"*(3+(len(w)+1-i)%2)+part
                assert [w[i::2].count("H") for i in (0,1)]==[N,L]
                assert [len(grouping([j for j in range(i,len(w),2) if w[j]=="H"]))
                        for i in (0,1)]==[N-x,L-y]
                audit(w)
                assert inspect(w,candidate(w))>=m-8
    print(hits)
    print(stats)


if __name__=="__main__":
    main()
