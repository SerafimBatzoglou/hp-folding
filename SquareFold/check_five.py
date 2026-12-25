"""S106. Unit-first enumeration for the five unequal pairs left by S103."""
from collections import Counter
from functools import lru_cache
from itertools import product
from check_inner_counts import parts,bound,table
from marked_inserts import SIZES

stats = Counter()


@lru_cache(None)
def detailed(q,x,k):
    # Store the minimum G with given incidence capacity, long first counts
    # and upper bounds on marked units whose incoming gap can be occupied.
    rows = {}
    for X,Y in product(parts(q),repeat=2):
        f,c,i,A = X
        g,d,j,B = Y
        if f+c+i>x:
            continue
        for z in range(max(0,f+i+g+j+c+d-q),min(f+i,g+j)+1):
            lo = max(0,g+j-z-A,f+i-z-B,f+i-z-k)
            for h in range(lo,min(f,g,g+j-z,f+i-z)+1):
                for n in range(max(0,d-A),f+1):
                    for w in range(max(0,c-B),g+1):
                        val = bound(q,X,Y,z,h,(n,w))
                        key = q-max(f,g),A+n,B+w,A+n+i,B+w+j
                        rows[key] = min(rows.get(key,val),val)
                        stats["long profiles"] += 1
    return [(v,*key) for key,v in rows.items()]


@lru_cache(None)
def allowed(q,x,k,cap):
    return [r for r in detailed(q,x,k) if r[0]<=cap]


@lru_cache(None)
def final(K,X,Y,g,h,R,S,T,W,delta,one):
    stats["run tests"] += 1
    for i in range(1+int(one),X+1):
        for j in range(1,Y+1):
            z = 2*(i*j+min(X-i,Y-j))
            if z+2*i*j+delta>K:
                break  # 4ij plus twice the minimum increases with j.
            stats["run pairs"] += 1
            assert max(g-min(i,S)*min(j,R),h-min(i,W)*min(j,T))+z>K,(
                K,X,Y,g,h,R,S,T,W,delta,one,i,j)


def compare(N,L,x,y,t,u,q,p,J):
    k = L-2*y
    K = 2*u-J
    delta = max(0,N+L-x-y-(N-2*x)*k)
    upper = (3*K-delta)//2-3*(min(N,L)-u)
    stats["refined cases"] += 1
    for g,v,a,b,R,S in allowed(q,x,k,upper):
        for h,w,c,d,T,W in allowed(u-q,x,k,upper):
            if v+w<p or (a+c-u)%2 or (b+d-u)%2:
                continue
            X,Y = N-(u+b+d)//2,L-(u+a+c)//2
            if 6*min(X,Y)+2*max(g,h)+delta>3*K:
                continue
            need = (t+2)//2
            final(K,X,Y,g,h,R,S,T,W,delta,min(X-x,y)>=need)


def flags(a,b,x,y,k,u,D,K):
    for i in range(min(u,a-b,b)+1):
        if i*(i-3)>K:
            break
        for j in range(min(i,u-i)+1):
            l,r = max(0,x-k-i),max(0,x-k-j)
            v = max(0,k-i)*max(0,k-j)+i*j
            if 2*(D-4*u-2*x+v)+min(4*l*r,y*l)<=0:
                return True
    return False


def check():
    tabs = []
    for q in range(18):
        A,c = table(q,both=True)
        tabs.append(A)
        stats["coarse profiles"] += c
    for m,n in sorted(SIZES):
        t = (2*m+2)//3
        for N,L in ((m,n),(n,m)):
            for a in range((N+1)//2,N+1):
                for b in range((L+1)//2,min(a,L)+1):
                    stats["inventories"] += 1
                    J = N*L+2*a*b-(2*t+1)*(a+b)
                    if J>10:
                        continue
                    assert a>b
                    x,y,k = N-a,L-b,2*b-L
                    D = 2*a*(L+2*b)-4*b*b-2*a-4*a*t
                    Q = 2*a*L-2*b*b+k*k-2*a*t
                    delta = max(0,a+b-(N-2*x)*k)
                    for u in range(min(N+2*y,L+2*x)+1):
                        K = 2*u-J
                        p = max(0,(D+3)//4,(Q+1)//2,u-2*x)
                        if p>min(L,u) or 7*u*u>64*(K+u):
                            continue
                        if K<sum(max(0,z-x)*max(0,z-3) for z in (p//2,(p+1)//2)):
                            continue
                        if not flags(a,b,x,y,k,u,D,K):
                            continue
                        cap = min(K,(3*K-delta)//2-3*max(0,m-u))
                        if cap<2*u-10:
                            continue

                        def gain(q,j):
                            base = (7*q*q-32*q+15)//16
                            return base if q>=18 else max(base,tabs[q][min(q,x)][j])

                        for q in range(u//2+1):
                            if all(max(gain(q,j),gain(u-q,p-j))>cap
                                   for j in range(max(0,p+q-u),min(q,p)+1)):
                                continue
                            assert u<m and u-q<=12
                            compare(N,L,x,y,t,u,q,p,J)
        print(m,n,dict(stats),flush=True)


if __name__=="__main__":
    check()
