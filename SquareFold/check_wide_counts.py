"""S116. Check the run threshold against the unreduced product using integer counts."""
from collections import Counter
from math import isqrt
from random import Random

C = Counter()


def threshold(m,hh):
    s = (isqrt(257*m*m)-m)//64
    s += 32*s*s+s*m<2*m*m
    assert 32*s*s+s*m>=2*m*m>32*(s-1)**2+(s-1)*m
    return s+(4 if hh else 2)


def test(N,L,a,b,p,q,hh):
    m = min(N,L)
    R = min(p,q)
    if 4*R>=m+8*hh:
        return
    assert m>132 and a>=b and R>=threshold(m,hh)
    C["profiles"] += 1
    x,k = N-a,2*b-L
    u = min(N+L,L-q+2*x) if hh else 0
    Z = p*q+(0 if hh else m-p)
    G = max(0,p-2*k)*max(0,N-4*x-3*q)
    lower = 2*(N*L+2*a*b-2*u+2*p*q+2*Z)+G-(2+hh)*(a+b)
    assert lower>(3*m+4)*(a+b),(N,L,a,b,p,q,hh)
    C["without HH"] += not hh
    C["X units above m"] += a>m
    C["R above m/4"] += 4*R>m
    C["positive product"] += G>0


if __name__=="__main__":
    # Probe the corners and both sides of every break in the two factors.
    for m in range(1,5001):
        for hh in (False,True):
            R = threshold(m,hh)
            for x in {0,m//2,m//4,max(0,(m-3*R)//4),max(0,(m-3*R)//4+1)}:
                a = m-x
                for b in {(m+1)//2,a,(2*m+R)//4,(2*m+R)//4+1}:
                    if m<=2*b<=2*a:
                        test(m,m,a,b,R,R,hh)
    print("balanced boundary",C)
    rng = Random(116)
    for i in range(150000):
        m = rng.randrange(133,10001)
        N,L = m,m+rng.choice((0,1,2,m//4,m//2,m))
        if rng.randrange(2):
            N,L = L,N
        hh = bool(i%2)
        p = q = threshold(m,hh)+rng.choice((0,0,1,2))
        if hh and i%3:
            if i%3==1:
                p = rng.randrange(p,m+1)
            else:
                q = rng.randrange(q,m+1)
        x = rng.choice((0,max(0,(m-3*q)//4),m//4,rng.randrange(N//2+1)))
        a = N-x
        if 2*a>=L:
            b = rng.choice(((L+1)//2,min(a,L),rng.randrange((L+1)//2,min(a,L)+1)))
            test(N,L,a,b,p,q,hh)
    print("combined",C)
