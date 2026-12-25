"""S94. Enumerate the HH edge classes first. Use exact scores and direct flag tests."""
from itertools import product
from fractions import Fraction
from math import ceil
from collections import Counter
from functools import lru_cache
from replay_prior_counts import proof

profiles = {}
count = Counter()


def collect(q,both=False,inspect=None):
    rows = {}
    for h in range(q//2+1):
        # h paired mixed incidences, z second-second, a and b unpaired mixed.
        for z in range(q-2*h+1):
            for a in range(q-2*h-z+1):
                for b in range(q-2*h-z-a+1):
                    e = q-2*h-z-a-b
                    tx,ty = e+a+h,e+b+h
                    for f in range(h,min(z+b+h,tx-a)+1):
                        for g in range(h,min(z+a+h,ty-b)+1):
                            ix,iy = z+b+h-f,z+a+h-g
                            rx,ry = tx+ix,ty+iy
                            mixed = max(0,ix-z)+max(0,iy-z)
                            forced = mixed+max(0,h+z-min(f,g))
                            for c in range(tx-f-a+1):
                                for d in range(min(e-c,ty-g-b)+1):
                                    count["profiles"] += 1
                                    A,B = tx-f-c,ty-g-d
                                    lf,lg = max(0,d-A),max(0,c-B)
                                    stop = min(a+h+c,b+h+d,c+f-lf,d+g-lg)
                                    if h and tx==ty==h:
                                        stop = h-1
                                    extra = tx*ty-c*(g-lg)-d*(f-lf)-c*d
                                    keep = max(0,extra-e-min(stop,f-lf,g-lg))
                                    other = ix*(ty-d)+iy*(tx-c)+ix*iy
                                    first_pairs = tx*ty-e-stop
                                    base = max(first_pairs+forced,first_pairs+other-rx-ry,
                                               tx*ty+other-rx-ry)
                                    value = base+keep+mixed+2*z
                                    assert value+11>=4*q
                                    if inspect is not None and value==4*q-11:
                                        inspect(q,tx,ty,f,g,c,d,A,B,a,b,h,e,mixed+2*z,
                                                forced,other,rx,ry)
                                    key = c+z+b+h,min(rx,ry) if both else ry
                                    rows[key] = min(rows.get(key,value),value)
    profiles[q] = rows
    return min(rows.values())


@lru_cache(None)
def capacity(q,x,K):
    # How many of these q edges could meet spaced centers?
    if 7*q*q>16*(K+2*q):
        return -1
    if q>14:
        return q
    return max((s for (a,s),v in profiles[q].items() if a<=x and v<=K),default=-1)


def flags(N,L,a,b,K,u,target):
    x,y = N-a,L-b
    k = b-y
    basic = 2*a*(3*b+y)-4*b*b-4*u-2*N
    for i in range(min(b,a-b,u)+1):
        if i*i>K+3*i:
            break
        for j in range(min(b,a-b,u-i)+1):
            if j*j>K+3*j:
                break
            r,s = max(0,x-k-i),max(0,x-k-j)
            term = i*j+max(0,k-i)*max(0,k-j)
            if 2*(basic+term)+min(y*r,y*s,4*r*s)<=8*a*(target-1):
                return True
    return False


def size(m,n,need,penalty=11):
    for i,j in product(range(m//2+1),range(n//2+1)):
        count["inventories"] += 1
        N,L,x,y = (m,n,i,j) if m-i>=n-j else (n,m,j,i)
        a,b = N-x,L-y
        base = 3*a*b+x*b+y*a+x*y
        limit = 2*(need-1)*(a+b)+a+b-base
        if limit < -penalty:
            continue
        assert a>b
        if a*(3*b+y-1)-2*(b*b+L)>2*a*(need-1):
            continue
        for u in range(min(N+2*y,L+2*x)+1):
            K = limit+2*u
            if K<0 or 7*u*u>64*(K+u):
                continue
            for p in range(max(0,u-2*x),min(L,u)+1):
                if 2*a*L-2*b*b+(b-y)**2-2*p>2*a*(need-1):
                    continue
                if a*(3*b+y-1)-2*(b*b+p)>2*a*(need-1):
                    continue
                if sum((v-x)*(v-3) for v in (p//2,p-p//2) if v>max(x,3))>K:
                    continue
                if not flags(N,L,a,b,K,u,need):
                    break
                count["residual"] += 1
                for q in range(u+1):
                    left,right = capacity(q,x,K),capacity(u-q,x,K)
                    assert min(left,right)<0 or left+right<p,(m,n,a,b,u,p,q)
                break  # All larger p have the same upper bound on their sum.


def main():
    print("minima",[collect(q) for q in range(15)])
    rate,loss = Fraction(17311,50000),Fraction(1081,1000)
    for U in range(35,577):
        m = (U-1)//2
        want = rate*U-loss
        if m>=39:
            want = max(want,Fraction(47*U,140))
        old = Fraction(34601*U,100000)-(Fraction(49,40) if m<32 else Fraction(11,10))
        if ceil(old)<ceil(want):
            count["sizes"] += 1
            size(m,U-m-1,ceil(want))
    print("ordinary",count)
    count.clear()
    for m in range(17,27):
        size(m,ceil(Fraction(1227*m,1000))+7,ceil(Fraction(3*(m+1),4)))
    print("surplus",count)
    for mode in range(3):
        print("boxes",mode,[proof(mode,b,inner=True) for b in (False,True)])
    for m,r in [(80,Fraction(17,50)),(158,Fraction(343,1000)),(429,Fraction(69,200)),
                (1658,Fraction(3459,10000)),(2369,Fraction(173,500)),(26775,Fraction(1731,5000))]:
        last = ceil(loss/(rate-r))
        for k in range(m,last//2+1):
            for U in [2*k+1,2*k+2]:
                assert ceil(rate*U-loss)>=U*r


if __name__=="__main__":
    main()
