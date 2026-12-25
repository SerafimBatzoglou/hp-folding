"""S111. Literal products of cyclic cuts, physical walks and ratio thresholds."""
from collections import Counter
from itertools import product
from random import Random
from audit_restore import grouping
from audit_matched_edges import classify
from audit_coupled_marks import inspect, stats
from bilateral import cuts
from matched_edges import candidate, plans, bonus, fold

counts = Counter()


def read(w,X,Y,draw):
    left,right = grouping(X),grouping(Y[::-1])
    q = sum(i-1 in Y for i in X)
    A = classify(left,{i for i in X if i-1 in Y},1)
    B = classify(right,{i for i in Y if i+1 in X},-1)
    x,y = len(X)-len(left),len(Y)-len(right)
    lone = {u[0] for u in grouping(Y) if len(u)==1}
    gamma = sum(len(u)==2 and (u[-1]-1 in Y or u[-1]+1 in lone) for u in left)
    J = sum(u[-1]-1 in Y for u in left)
    H = sum(u[-1]-1 in Y and u[-1]+1 not in Y for u in left)
    marked = added = noninitial = pairs = 0
    for cut in cuts(left,right):
        for i,(a,b) in enumerate(cut):
            price = bonus(A[a],B[b])
            pairs += 1
            if min(A[a],B[b])>=3:
                marked += price
            else:
                added += price
            if i:
                noninitial += price
    assert pairs==len(left)*len(right)
    rx,ry = (sum(v>=4 for v in arm.values()) for arm in (A,B))
    lx,ly = (sum(v in (4,8) for v in arm.values()) for arm in (A,B))
    assert added==lx*(y-ry)+ly*(x-rx)
    assert marked+added<=noninitial+4*q+x+y
    counts["products"] += 1
    counts["unmarked credits"] += added
    counts["pairs"] += pairs
    if draw:
        n = len(w)+4+len(w)%2
        choice = max(plans(X,Y,n,inner=True),key=lambda p:p[0],default=None)
        if choice:
            v,h,matches = choice
            actual = inspect(w,fold(w,h,matches))
            assert actual>=v
            u = q+sum(i+1 in Y for i in X)
            assert 2*(len(left)+len(right))*max(2,v)>=(len(X)*len(Y)+2*pairs
                -len(left)-len(right)-2*u+noninitial)

    def total(a,b,w):
        if 2*x<a*q or y<b*q:
            return None
        z = 2*marked+lx*(2*b*q-2*ry)+ly*(a*q-2*rx)
        assert z<=2*(noninitial+w*q)
        return z

    return gamma,J,H,q,total(2,3,8),total(3,4,10)


def test(w,draw):
    X,Y = [[i for i in range(p,len(w),2) if w[i]=="H"] for p in (0,1)]
    if not X or not Y:
        return
    counts["words"] += 1
    for x,y in ((X,Y),(Y,X)):
        a = read(w,x,y,draw)
        b = read(w[::-1],*[sorted(len(w)-1-i for i in arm) for arm in (x,y)],draw)
        J,H = a[1]+b[1],a[2]+b[2]
        for i,G,F in [(4,61,173),(5,59,165)]:
            if a[i] is None or b[i] is None:
                continue
            for v,r in ((a,b),(b,a)):
                g = v[0]
                assert 40*(10*g)**2<=G*(3*v[i]+17*r[i])
                assert 8*(10*g+2*J+2*H)**2<=F*(v[i]+3*r[i])
                if a[3]+b[3]:
                    counts["active "+str(G)] += 1


def ratios():
    for t in (34300,34400,34500,34550,34600,34620,34650,34670,34700,34720,34740,34750,34760,34770,
              34775,34780,34790,34795,34799,*range(34800,34813)):
        bad = [u for u in range(1,160000//(34813-t)+1)
               if (34813*u-60001)//100000*100000<t*u]
        start = (max(bad)+1)//2
        assert 2*start+1>max(bad)
        print(t,start)


if __name__=="__main__":
    rng = Random(111)
    for n in range(2,13):
        for w in product("HP",repeat=n):
            test(''.join(w),n<=7)
    for i in range(400):
        # Alternating HPH clusters of both parities with occasional HH junctions.
        w = ''.join("HP"*rng.randrange(2,10)+rng.choice(("P","P","PH","PPP","H"))
                    for _ in range(rng.randrange(4,12)))
        test(w,i<50)
    for m in (25,27,32,48,64):
        for e in (0,1):
            for d in (0,1):
                A = {2*j for j in rng.sample(range(3*m),m)}
                B = {2*j+1 for j in (range(m+e) if d else rng.sample(range(3*m),m+e))}
                w = ''.join('H' if i in A or i in B else 'P' for i in range(6*m))
                value = inspect(w,candidate(w))
                assert 100000*value>=34813*(2*m+1+e)-160000
    print(counts,stats,flush=True)
    ratios()
