"""S108. Whole X units against two outside arcs, with the spare Y double credit."""
from collections import Counter
from functools import lru_cache
from itertools import product
from check_inner_counts import table,parts,bound
from check_five import flags
from check_concentration import zmin,run_max

stats = Counter()


@lru_cache(None)
def profiles(q,x,k,y):
    cost = {}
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
                        Y0=max(0,y-(q-g))
                        val += max(0,n*Y0-n-Y0)
                        key = q-max(f,g),A+n,B+w
                        cost[key] = min(cost.get(key,val),val)
                        stats["long profiles"] += 1
    keep = []
    for v,i,j in product(range(q,-1,-1),repeat=3):
        prior = min(cost.get(key,10**6) for key in [(v+1,i,j),(v,i+1,j),(v,i,j+1)])
        g = cost.get((v,i,j),10**6)
        if prior>g:
            keep.append((g,v,i,j))
        else:
            cost[v,i,j] = prior
    stats["reduced profiles"] += len(keep)
    return sorted(keep)


def refine(N,L,a,b,t,u,p,q,K,delta):
    x,y,k = N-a,L-b,2*b-L
    h = t//2+1
    e = (t+x)//2 if y>=h else N
    f = L
    if a>=2*h+3:
        f = min(f,4*(h-1)-2*y+k)
    if a>=2*((t+k+4)//2):
        f = min(f,2*t-L)
    if a>=2*((2*t+k+7)//4) and t+1>=3*x:
        f = min(f,2*t-L-x+1)
    hi = min(K,(3*K-delta)//2-3*zmin(N-u,L-u,e,f))
    if hi<2*u-10:
        return
    stats["refined"] += 1
    for g,v,i,j in profiles(q,x,k,y):
        if g>hi:
            break
        for r,w,c,d in profiles(u-q,x,k,y):
            if r>hi:
                break
            if v+w<p:
                continue
            E,F = N-(u+j+d)//2,L-(u+i+c)//2
            # A fixed omitted X site meets at most one edge per reading.
            loss = max(q-v,u-q-w)
            cap = (t+x-loss)//2 if 2*y>t else N
            z = zmin(E,F,cap,f)
            need = max(g,r,2*u-10)
            if 3*K<6*z+2*need+delta:
                continue
            stats["final tests"] += 1
            assert run_max(K,delta,E,F,cap,f)<need,(N,L,x,y,t,u,q,p,K,E,F,cap,f,z,need)


def check():
    tabs = []
    for q in range(23):
        A,c = table(q,both=True)
        tabs.append(A)
        stats["coarse profiles"] += c
    for U in (65,66,68):
        m,n = (U-1)//2,U//2
        t = (17*U-1)//50
        for N,L in sorted({(m,n),(n,m)}):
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
                            return base if q>=len(tabs) else max(base,tabs[q][min(q,x)][j])

                        for q in range(u//2+1):
                            if all(max(gain(q,j),gain(u-q,p-j))>cap
                                   for j in range(max(0,p+q-u),min(q,p)+1)):
                                continue
                            assert u<m and u-q<=14
                            refine(N,L,a,b,t,u,p,q,K,delta)
        print(U,t+1,dict(stats),flush=True)


if __name__=="__main__":
    check()
