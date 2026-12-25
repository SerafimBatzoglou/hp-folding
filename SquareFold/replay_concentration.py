"""S107. Independent edge-first enumeration and level-count minimization."""
from collections import Counter
from functools import lru_cache
from itertools import product
from replay_inner_counts import collect, profiles, flags, count
from replay_five import directions, C as old

C = Counter()


@lru_cache(None)
def capacity(q,x,limit):
    if 7*q*q-32*q>16*limit:
        return -1
    if q>22:
        return q
    return max((cap for (d,cap),g in profiles[q].items()
                if d<=x and g<=limit),default=-1)


@lru_cache(None)
def opening(m,x,y,need):
    # Padded clusters gain at most one edge per color. Allow any HH count.
    for r,s in product((0,1),repeat=2):
        i,j = min(x+r,y+s),max(x+r,y+s)
        if 2*j>m:
            continue
        a,b = m-i,m-j
        for u in range(m+2*i+1):
            p = max(0,u-2*i)
            bonus = sum((v-i)*(v-3) for v in (p//2,p-p//2) if v>max(i,3))
            numerator = m*m+2*a*b-(a+b)-2*u+bonus
            if numerator<=2*(a+b)*(need-2):
                return False
    return True


@lru_cache(None)
def front(q,x,k,v):
    # Require v incidences, then scan in order of increasing cost.
    data = sorted({(g,-i,-j) for g,w,i,j,_,_ in directions(q,x,k) if w>=v})
    out = []
    ymax = [-1]*(q+1)
    for g,ni,nj in data:
        if ymax[-ni] < -nj:
            out.append((g,-ni,-nj))
            for r in range(1-ni):
                ymax[r] = max(ymax[r],-nj)
    return out


@lru_cache(None)
def levels(total,cap,runs=0):
    # At level j record the number of parts at least j.
    if not runs:
        n,r = divmod(total,cap)
        return tuple(n+(j<=r) for j in range(1,cap+1))
    if cap==1:
        return (runs,)
    n,r = divmod(total-runs,cap-1)
    return (runs,)+tuple(n+(j<=r) for j in range(1,cap))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


@lru_cache(None)
def test(E,F,e,f,room,delta,bonus):
    C["run tests"] += 1
    for p in range(1,E+1):
        if p*e<E:
            continue
        for r in range(1,F+1):
            if r*f<F:
                continue
            C["run pairs"] += 1
            twice = 2*dot(levels(E,e,p),levels(F,f,r))
            assert max(twice+2*p*r+delta,twice-p*r+bonus)>room,(
                E,F,e,f,p,r,room,delta,bonus)


def refine(N,L,a,b,u,need,p,q,limit,room,delta,*,blocks=False):
    x,y = N-a,L-b
    k = b-y
    e = max(i for i in range(N+1)
            if 2*y<need or 2*i-x<need)
    f = L
    if a>=2*((need+1)//2)+3:
        f = min(f,k+2*(2*((need-1)//2)-y))
    if a>=2*((need+k+3)//2):
        f = min(f,2*(need-1)-L)
    if blocks and 4*(a//2)>=2*need+k+2 and 3*x<=need:
        f = min(f,2*need-1-L-x)
    if min(e,f)<1:
        return
    limit = min(limit,(3*room-delta)//2-3*dot(levels(N-u,e),levels(L-u,f)))
    if limit<max(0,2*u-10):
        return
    C["detailed"] += 1
    if blocks:
        assert max(x,k)<=10
        x = k = 10
    for v in range(max(0,p-(u-q)),min(p,q)+1):
        left,right = front(q,x,k,v),front(u-q,x,k,p-v)
        for g,i,j in left:
            if g>limit:
                break
            for h,r,s in right:
                if h>limit:
                    break
                E = (2*N-u-j-s+1)//2
                F = (2*L-u-i-r+1)//2
                bonus = max(2*u-10,g,h)
                if 6*dot(levels(E,e),levels(F,f))+2*bonus+delta<=3*room:
                    test(E,F,e,f,room,delta,bonus)


def replay(targets=None):
    for q in range(23):
        collect(q,both=True)
    print('edge profiles',count["profiles"],flush=True)
    for v in range(69):
        assert 68*((35*v+103)//104)>=23*v
    for U in (range(69,157) if targets is None else sorted(targets,reverse=True)):
        m,n = (U-1)//2,U//2
        need = (17*U+49)//50 if targets is None else targets[U]
        if 26*need<9*U or 100000*(need-1)<34622*U-105332:
            continue
        for ix,iy in product(range(m//2+1),range(n//2+1)):
            C["inventories"] += 1
            N,L,x,y = (m,n,ix,iy) if m-ix>=n-iy else (n,m,iy,ix)
            a,b = N-x,L-y
            base = 3*a*b+x*b+y*a+x*y
            margin = (2*need-1)*(a+b)-base
            delta = max(0,a+b-(a-x)*(b-y))
            if margin < -10:
                continue
            assert a>b
            if targets is None and U in (71,77,83,103):
                assert m==n and 50*(need-1)>=17*(U-1) and 26*need>=9*U
                assert 26*(need-1)<9*U or 100000*(need-2)<34622*U-105332
                if opening(m,x,y,need):
                    C["cyclic"] += 1
                    continue
            for u in range(min(N+2*y,L+2*x)+1):
                room = margin+2*u
                if 7*u*u>64*(room+u):
                    continue
                limit = min(room,(3*room-delta-6*max(0,m-u))//2)
                if limit<max(0,2*u-10):
                    continue
                for p in range(max(0,u-2*x),min(L,u)+1):
                    if 2*a*L-2*b*b+(b-y)**2-2*p>2*a*(need-1):
                        continue
                    if a*(3*b+y-1)-2*(b*b+p)>2*a*(need-1):
                        continue
                    if sum((v-x)*(v-3) for v in (p//2,p-p//2) if v>max(x,3))>room:
                        continue
                    if not flags(N,L,a,b,room,u,need):
                        break
                    for q in range(u+1):
                        left,right = capacity(q,x,limit),capacity(u-q,x,limit)
                        if min(left,right)<0 or left+right<p:
                            continue
                        assert u<m and max(q,u-q)<=17
                        assert U in ((74,80,86,106) if targets is None else (91,94,97,100))
                        refine(N,L,a,b,u,need,p,q,limit,room,delta,blocks=targets is not None)
                    break
        print(U,dict(C),dict(old),flush=True)


if __name__=="__main__":
    replay()
