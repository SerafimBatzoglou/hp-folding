"""S107. Run-length limits, product minima and a comparison for every capacity."""
from collections import Counter
from functools import lru_cache
from itertools import product
from check_inner_counts import table
from check_five import detailed,flags

stats = Counter()


@lru_cache(None)
def profiles(q,x,k):
    # Ignore the restrictions on the second credit lost in S106.
    cost = {}
    for g,v,i,j,_,_ in detailed(q,x,k):
        key = v,i,j
        cost[key] = min(cost.get(key,g),g)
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


def zmin(E,F,e,f):
    # No restriction on the numbers of runs.
    if min(e,f)<=0:
        return 10**6
    a,r = divmod(E,e)
    b,s = divmod(F,f)
    return a*b*min(e,f)+a*min(e,s)+b*min(r,f)+min(r,s)


@lru_cache(None)
def rows(n,m):
    out = []
    for i in range(1,n+1):
        if i*m<n:
            continue
        if m==1:
            out.append((i,[1]*i))
        else:
            q,r = divmod(n-i,m-1)
            out.append((i,[m]*q+([1+r] if r else [])+[1]*(i-q-int(r>0))))
    return out


@lru_cache(None)
def run_max(K,delta,E,F,e,f):
    stats["run tests"] += 1
    best = -1
    for i,x in rows(E,e):
        for j,y in rows(F,f):
            if 4*i*j+delta>K:
                break
            z = sum(min(r,s) for r in x for s in y)
            if 2*z+2*i*j+delta<=K:
                best = max(best,K-2*z+i*j)
    return best


def refine(N,L,a,b,t,u,p,q,K,delta,*,blocks=False):
    x,y,k = N-a,L-b,2*b-L
    h = t//2+1
    e = (t+x)//2 if y>=h else N
    f = L
    if a>=2*h+3:
        f = min(f,4*(h-1)-2*y+k)
    if a>=2*((t+k+4)//2):
        f = min(f,2*t-L)
    if blocks and a>=2*((2*t+k+7)//4) and t+1>=3*x:
        f = min(f,2*t-L-x+1)  # S108 whole-unit lemma.
    hi = min(K,(3*K-delta)//2-3*zmin(N-u,L-u,e,f))
    if hi<2*u-10:
        return
    stats["refined"] += 1
    if blocks:
        # S113. A common relaxation of the directional profiles.
        assert x<=9 and k<=10
        x,k = 9,10
    for g,v,i,j in profiles(q,x,k):
        if g>hi:
            break
        for r,w,c,d in profiles(u-q,x,k):
            if r>hi:
                break
            if v+w<p:
                continue
            E,F = N-(u+j+d)//2,L-(u+i+c)//2
            z = zmin(E,F,e,f)
            need = max(g,r,2*u-10)
            if 3*K<6*z+2*need+delta:
                continue
            assert run_max(K,delta,E,F,e,f)<need,(N,L,x,y,t,u,q,p,K,E,F,e,f,z,need)


def closed(m,x,y,t):
    for r,s in product((x,x+1),(y,y+1)):
        i,j = sorted((r,s))
        if j>m//2:
            continue
        a,b = m-i,m-j
        low = min(2*max(0,v-i)*max(0,v-3)-4*(v+i) for v in range(a+1))
        if m*m+2*a*b+low<=(2*t-1)*(a+b):
            return False
    return True


def check(targets=None):
    assert all(68*((35*v+103)//104)>=23*v for v in range(69))
    assert [v for v in range(51,69)
            if 50*max(19,(35*v+103)//104)<17*v]==[56,59,62,65,68]
    tabs = []
    for q in range(23):
        A,c = table(q,both=True)
        tabs.append(A)
        stats["coarse profiles"] += c
    for U in (range(69,157) if targets is None else sorted(targets)):
        m,n = (U-1)//2,U//2
        t = (17*U-1)//50 if targets is None else targets[U]-1
        if t<max((9*U-1)//26,(34622*U-105332+99999)//100000):
            continue
        if targets is None and U in (71,77,83,103):
            assert 50*t>=17*(U-1) and t==(9*U-1)//26
        for N,L in sorted({(m,n),(n,m)}):
            for a in range((N+1)//2,N+1):
                for b in range((L+1)//2,min(a,L)+1):
                    stats["inventories"] += 1
                    J = N*L+2*a*b-(2*t+1)*(a+b)
                    if J>10:
                        continue
                    assert a>b
                    x,y,k = N-a,L-b,2*b-L
                    if targets is None and U in (71,77,83,103) and closed(m,x,y,t):
                        stats["cyclic"] += 1
                        continue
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
                            assert u<m and u-q<=17
                            assert U in ((74,80,86,106) if targets is None else (91,94,97,100))
                            refine(N,L,a,b,t,u,p,q,K,delta,blocks=targets is not None)
        print(U,t+1,dict(stats),flush=True)


if __name__=="__main__":
    check()
