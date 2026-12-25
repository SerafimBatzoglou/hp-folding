"""S104. Stationary supports from strip offsets, bisection and score exclusions."""
from fractions import Fraction as Q
from itertools import product
from math import ceil
from replay_open_products import CREDIT, vectors, check
from replay_open_counts import JOINT, replay
from target_counts import JOINT as rows, threshold
from matched_edges import JOINT_RATES, ORDINARY


def verify_products():
    V = sorted(vectors())
    for factor,(g,j,b) in JOINT.items():
        p = {65:9,124:6,159:8,206:9,726:8,776:8,879:8}[factor]

        def value(v):
            return g*v[4]+j*v[5]+b*v[6]

        def total(left,right):
            return sum(CREDIT[x-3][y-3] for x,y in product(left,right))

        def prize(v,w):
            return p*total(v[0],w[1])+(20-p)*total(v[2],w[3])

        assert min(map(value,V))>=0
        U = list(filter(value,V))
        M = [[Q(factor*(prize(i,k)+prize(k,i)),40*value(i)*value(k))
              for i in U] for k in U]
        print("product",factor,len(M),check(M),flush=True)


def endpoints():
    for m in range(24,256):
        for e in range(3):
            s = ceil(Q(3*(2*m+e),8))
            d = 4*s-3*m
            assert threshold(m,s)<=ceil(Q(603*m,500))+[5,6,7,8,9,11,12][d]
            assert threshold(m,s)<=ceil(Q(1207*m,1000))+5+d
    for U in range(51,200003):
        m = (U-1)//2
        v = (34804*U-195336-1)//100000
        if 26*(v+1)<9*U or 100000*v<34622*U-105332 or v<19:
            continue
        if any(m>=a and 100000*(v+1)<=m*r for a,r in ORDINARY):
            continue
        assert any(m>=a and 100000*v<=m*r-1000*c for a,r,c in JOINT_RATES)
    for m in range(24023,100000):
        rate = max(r for start,r in ((24023,34800),(30719,34801),
                                      (42272,34802),(84543,34803)) if m>=start)
        upper = (rate*(2*m+2)-1)//100000
        assert any(m>=a and 100000*upper<=m*r-1000*c for a,r,c in JOINT_RATES)
    print("ordinary capacities",200002-50,flush=True)


if __name__=="__main__":
    verify_products()
    endpoints()
    for n,r,c in JOINT_RATES:
        print("ordinary",n,r,c,replay(n,r,c=c,joint=True),flush=True)
    for n,r,offsets in rows:
        vals = [replay(n,r,off=o,residue=d,joint=True) for d,o in enumerate(offsets)]
        print("surplus",n,r,vals,sum(vals),flush=True)
