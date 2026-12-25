"""S94. Oriented HH incidences, small inventories and exact asymptotic checks."""
from collections import Counter
from itertools import product
from math import isqrt

LIMIT = 14


def parts(q):
    for f in range(q//2+1):
        for c in range(q-2*f+1):
            for i in range(q-2*f-c+1):
                yield f,c,i,q-2*f-c-i


def bound(q,X,Y,z,h,long=None):
    f,c,i,A = X
    g,d,j,B = Y
    r,s = q-f,q-g
    t,w = r-i,s-j
    e = q-f-i-g-j+z
    if e<c+d or not 0<=z<=min(f+i,g+j):
        return
    if not 0<=h<=min(f,g,g+j-z,f+i-z):
        return
    if g+j-z-h>A or f+i-z-h>B:
        return
    n,m = max(0,d-A),max(0,c-B)
    if long is not None:  # S99 uses actual long-entry fully marked counts.
        assert n<=long[0]<=f and m<=long[1]<=g
        n,m = long
    short = min(f+c-n,g+d-m,t+c-e,w+d-e)
    if h==f==g>0 and not (A or B or c or d):
        short = min(short,h-1)
    second = f*g+A*w+(f+c)*B+n*d+c*m
    keep = max(0,second-e-min(short,f-n,g-m))
    one = max(0,i-z)+max(0,j-z)
    two = max(0,z-min(f,g)+h)
    rest = i*(g+B)+j*(f+A)+i*j
    base = max(r*s-c*j-d*i-r-s,
               t*w-e-short+max(one+two,rest-r-s))
    return base+keep+2*z+one


def table(q,both=False):
    # Minimum for at most x marked X doubles and at least k marked Y units.
    tab = [[10**6]*(q+1) for _ in range(q+1)]
    C = list(parts(q))
    count = 0
    for v,X in enumerate(C):
        f,c,i,A = X
        for Y in C[:v+1]:
            g,d,j,B = Y
            for z in range(max(0,c+d+f+i+g+j-q),min(f+i,g+j)+1):
                for h in range(max(0,g+j-z-A,f+i-z-B),min(f,g,g+j-z,f+i-z)+1):
                    b = bound(q,X,Y,z,h)
                    assert b is not None and b>=4*q-11
                    count += 1
                    for a,k in ((f+c+i,q-g),(g+d+j,q-f)):
                        if both:  # S99 counts distinct marked units on both arms.
                            k = q-max(f,g)
                        tab[a][k] = min(tab[a][k],b)
    for a in range(q+1):
        for k in range(q,-1,-1):
            if a:
                tab[a][k] = min(tab[a][k],tab[a-1][k])
            if k<q:
                tab[a][k] = min(tab[a][k],tab[a][k+1])
            assert 0<=tab[a][k]<10**6
    return tab,count


def test(m,n,t,T,C,penalty=11):
    for N,L in {(m,n),(n,m)}:
        for a in range((N+1)//2,N+1):
            x = N-a
            for b in range((L+1)//2,min(L,a)+1):
                C["inventories"] += 1
                J = N*L+2*a*b-(2*t+1)*(a+b)
                if J>penalty:
                    continue
                assert a>b
                k,y = 2*b-L,L-b
                D = 2*a*(L+2*b)-4*b*b-2*a-4*a*t
                Q = 2*a*L-2*b*b+k*k-2*a*t
                hi = min(N+2*y,L+2*x,(96+isqrt(96**2-448*J))//7)
                for u in range(hi,-1,-1):
                    K = 2*u-J
                    p = max(0,(D+3)//4,(Q+1)//2,u-2*x)
                    if p>min(L,u) or K<sum(max(0,j-x)*max(0,j-3) for j in (p//2,(p+1)//2)):
                        continue
                    def gain(q,j):
                        basic = (7*q*q-32*q+15)//16
                        return basic if q>LIMIT else max(basic,T[q][min(q,x)][j])
                    if all(max(gain(q,0),gain(u-q,0))>K for q in range(u//2+1)):
                        continue
                    C["before flags"] += 1
                    def possible():
                        for i in range(min(u,a-b,b)+1):
                            if i*(i-3)>K:
                                break
                            for j in range(min(i,u-i)+1):
                                l,r = max(0,x-k-i),max(0,x-k-j)
                                v = max(0,k-i)*max(0,k-j)+i*j
                                if 2*(D-4*u-2*x+v)+min(4*l*r,y*l)<=0:
                                    return True
                        return False
                    if not possible():
                        continue
                    C["after flags"] += 1
                    for q in range(u//2+1):
                        for j in range(max(0,p+q-u),min(q,p)+1):
                            assert max(gain(q,j),gain(u-q,p-j))>K,(m,n,t,N,L,a,b,J,p,u,q,j)


def finite():
    C = Counter()
    T = []
    for q in range(LIMIT+1):
        tab,n = table(q)
        C["directed profiles"] += n
        T.append(tab)
    print("minima",[t[-1][0] for t in T])
    for m in range(17,288):
        for n in (m,m+1):
            U = m+n+1
            t = (34622*U-108101)//100000
            if m>=39:
                t = max(t,(47*U-1)//140)
            if 100000*t<34601*U-(122500 if m<32 else 110000):
                continue
            C["sizes"] += 1
            test(m,n,t,T,C)
    print("ordinary",C)
    C = Counter()
    for m in range(17,27):
        test(m,(1227*m+999)//1000+7,(3*m+2)//4,T,C)
    print("surplus",C)


if __name__=="__main__":
    finite()

    from check_prior_counts import proof
    for mode in range(3):
        print("boxes",mode,[sum(proof(mode,l,inner=True)) for l in (False,True)])
    for m,r,d in [(80,17,50),(158,343,1000),(429,345,1000),
                  (1658,3459,10000),(2369,346,1000),(26775,3462,10000)]:
        U = 2*m+1
        while U*(34622*d-100000*r)<108100*d:
            assert ((34622*U-108100+99999)//100000)*d>=U*r
            U += 1
