"""S114. Integer stress test of the reduction and the two threshold inequalities."""
from random import Random
from collections import Counter


def permits(m,r,F):
    if 4*r>=m:
        return True
    if 5*r<m:
        return False
    return (16*r*r+4*r*max(0,m-2*r-F)>=m*m and
            48*r*r+3*m*r+2*(m-2*r)*max(0,m-3*r-2*F)>=3*m*m)


def test(N,L,a,b,p,q,F,hh):
    m = min(N,L)
    c = 10 if hh else 5
    r = min(p,q)-c
    if not permits(m,r,F) or 4*min(p,q)>=m+8*hh:
        return
    assert m>100 and a>=b and 2*a>=N and 2*b>=L
    C["accepted profiles"] += 1
    x = N-a
    k = 2*b-L
    # Worst allowed number of backbone edges and the smallest Z.
    u = min(N+L,L-q+2*x) if hh else 0
    Z = p*q+(0 if hh else m-p)
    double = max(0,N-2*x-F-2*q)
    single = max(0,N-3*x-2*F-3*q)
    marks = max(0,p-k)*double+min(p,k)*single
    lower = N*L+2*a*b-2*u+2*p*q+2*Z+marks-(2+hh)*(a+b)
    assert 2*lower>(3*m+4)*(a+b),(N,L,a,b,p,q,F,hh)
    assert b<=m
    if a>m>=b:
        C["one count large"] += 1
    if not hh:
        C["no HH"] += 1


C = Counter()
if __name__=="__main__":
    rng = Random(114)
    for m in range(101,1001):
        for F in range(1+m//2):
            # Apply the two simple corollaries with upward rounding.
            v = (7*m+5*F+34)//35
            assert permits(m,v,F)
            if 10*F<=3*m:
                a = m//5
                while 16*a*a+m*a<m*m:
                    a += 1
                assert permits(m,a,F)
            C["corollary comparisons"] += 1
    for j in range(150000):
        m = rng.randrange(101,10001)
        N,L = m,m+rng.choice((0,1,2,m//4,m//2,m))
        if rng.randrange(2):
            N,L = L,N
        F = rng.randrange(m//2+1)
        # Binary search the first r that is admitted.
        lo,hi = 0,(m+3)//4
        while hi-lo>1:
            d = (hi+lo)//2
            if permits(m,d,F):
                hi = d
            else:
                lo = d
        hh = bool(j%2)
        R = hi+(10 if hh else 5)
        p = q = R
        if hh and j%3:
            if j%3==1:
                p = rng.randrange(p,m+1)
            else:
                q = rng.randrange(q,m+1)
        x = rng.choice((max(0,(m-3*hi-2*F)//3),0,N//5,rng.randrange(N//2+1)))
        k = rng.choice((0,hi,hi-1,hi+1,rng.randrange(L+1)))
        a,b = N-x,(L+k+1)//2
        if a>=b:
            test(N,L,a,b,p,q,F,hh)
    print(C)
