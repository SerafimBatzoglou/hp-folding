"""S115. Stress the two corollaries and the unreduced product in integers."""
from collections import Counter
from random import Random

C = Counter()


def permits(m,r,J,K):
    # Six times the two truncated cluster counts.
    a,b = min(m,6*J),min(m,6*K)
    return 32*r*r>=m*m and 48*r*r+2*(a*m-(2*a-b)*r)>=3*m*m


def test(N,L,a,b,p,q,J,K,hh):
    m = min(N,L)
    R = min(p,q)
    if 4*R>=m+8*hh:
        return
    assert m>80 and permits(m,R-(10 if hh else 6),J,K)
    C["profiles"] += 1
    x = N-a
    # Allow the largest possible number of HH edges and smallest Z.
    u = min(N+L,L-q+2*x) if hh else 0
    Z = p*q+(0 if hh else m-p)
    bonus = (J-K)*max(0,N-3*x-2*q)+K*max(0,N-3*x-q)
    lower = N*L+2*a*b-2*u+2*p*q+2*Z+bonus-(2+hh)*(a+b)
    assert 2*lower>(3*m+4)*(a+b),(N,L,a,b,p,q,J,K,hh)
    C["no HH"] += not hh
    C["clamped X count"] += a>m
    C["below first threshold"] += 48*(R-(10 if hh else 6))**2<4*(R-(10 if hh else 6))*m+m*m


if __name__=="__main__":
    rng = Random(115)
    for m in range(1,10001):
        J,K = (m+5)//6,(m+9)//10
        for six in (False,True):
            lo,hi = 0,m
            while hi-lo>1:
                r = (lo+hi)//2
                if 32*r*r>=m*m if six else 48*r*r>=4*r*m+m*m:
                    hi = r
                else:
                    lo = r
            assert permits(m,hi,J,K if six else 0)
            C["corollary comparisons"] += 1
    for i in range(150000):
        m = rng.randrange(81,10001)
        N,L = m,m+rng.choice((0,1,2,m//4,m//2,m))
        if rng.randrange(2):
            N,L = L,N
        J = rng.choice(((m+5)//6,rng.randrange(1,m//5+1)))
        K = rng.choice((0,J,min((m+9)//10,J),rng.randrange(J+1)))
        lo,hi = 0,(m+3)//4
        while hi-lo>1:
            r = (lo+hi)//2
            if permits(m,r,J,K):
                hi = r
            else:
                lo = r
        hh = bool(i%2)
        p = q = hi+(10 if hh else 6)
        if p<J:
            continue
        if hh and i%3:
            if i%3==1:
                p = rng.randrange(p,m+1)
            else:
                q = rng.randrange(q,m+1)
        x = rng.choice((0,max(0,(m-2*q)//3),max(0,(m-q)//3),m//4,rng.randrange(N//2+1)))
        a = N-x
        if 2*a>=L:
            b = rng.choice(((L+1)//2,min(a,L),rng.randrange((L+1)//2,min(a,L)+1)))
            test(N,L,a,b,p,q,J,K,hh)
    print(C)
