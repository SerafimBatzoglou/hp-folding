"""S92. Count guaranteed extra half contacts and check the improved finite ranges."""
from collections import Counter
from functools import lru_cache
from math import isqrt


def directed(q):
    best = 2*q*q
    for r in range((q+1)//2,q+1):
        for s in range((q+1)//2,r+1):
            v,w = 2*r-q,2*s-q
            l,m = q-r,q-s
            extra = max(0,l*m-2*min(l,m))
            for c in range(min(v,s)+1):
                for d in range(min(w,r-c,s-c)+1):
                    bad = c*min(w-d,s-c-d)+d*min(v-c,r-c-d)
                    base = max(0,r*s-r-s-min(r-c,s-d)-bad)
                    total = base+extra+c*(c-1)+d*(d-1)
                    best = min(best,total)
    assert best>=4*q-21
    return best


@lru_cache(None)
def split(p,u):
    def gain(q,w):
        r = max(0,q-u+p)
        s = max(w,(q+1)//2)
        return max(0,r*s-r-s-min(r,s),(7*q*q-48*q+15)//16,4*q-21)
    return min(gain(q,w)+gain(u-q,p-w) for q in range(u//2+1)
               for w in range(max(0,p+q-u),min(q,p)+1))


def test(m,n,t,counts):
    for N,L in ([(m,n),(n,m)] if m!=n else [(m,n)]):
        for a in range((N+1)//2,N+1):
            x = N-a
            for b in range((L+1)//2,min(L,a)+1):
                counts["inventories"] += 1
                J = N*L+2*a*b-(2*t+1)*(a+b)
                if J>21:
                    continue
                hi = (112+isqrt(112**2-448*J))//7
                hi = min(hi,N+2*(L-b),L+2*x)
                k = 2*b-L
                D = 2*a*(L+2*b)-4*b*b-2*a-4*a*t
                Q = 2*a*L-2*b*b+k*k-2*a*t
                lo = max(0,(D+3)//4,(Q+1)//2)
                for p in range(lo,min(L,hi)+1):
                    B = sum(max(0,j-x)*max(0,j-3) for j in [p//2,(p+1)//2])
                    for u in range(min(hi,p+2*x),max(p,(J+B+1)//2)-1,-1):
                        counts["incidence choices"] += 1
                        assert 2*J+split(p,u)>4*u,(m,n,t,N,L,a,b,p,u)


def finite():
    counts = Counter()
    for m in range(17,84):
        for n in (m,m+1):
            U = m+n+1
            t = (34601*U-(122500 if m<32 else 110000)-1)//100000
            if m>=42:
                t = max(t,(47*U-1)//140)
            if m>=81:
                t = max(t,(17*U-1)//50)
            test(m,n,t,counts)
        if 27<=m<67:
            test(m,(1227*m+999)//1000+7,(3*m+2)//4,counts)
    print(counts)


if __name__=="__main__":
    print("small q minima",[directed(q) for q in range(6,12)])
    finite()
