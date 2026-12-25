"""S109. Edge-first replay with interval relaxation and direct two-run tests."""
from collections import Counter
from functools import lru_cache
from itertools import product
from replay_inner_counts import collect, profiles, flags, count
from replay_concentration import levels,dot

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
def directions(q,x,k,y):
    best = {}
    # h pairs of opposite mixed edges, z second-second, a,b unpaired
    # mixed (first on X,Y respectively), e first-first.
    for h in range(q//2+1):
        for z in range(q-2*h+1):
            for b in range(min(k,q-2*h-z)+1):
                for a in range(q-2*h-z-b+1):
                    e = q-2*h-z-b-a
                    tx,ty = e+a+h,e+b+h
                    for f in range(h,min(tx-a,z+b+h)+1):
                        for g in range(h,min(ty-b,z+a+h)+1):
                            ix,iy = q-tx-f,q-ty-g
                            rx,ry = q-f,q-g
                            mixed = max(0,ix-z)+max(0,iy-z)
                            forced = mixed+max(0,h+z-min(f,g))
                            other0 = tx*ty
                            for c in range(min(x-ix-f,tx-f-a,e)+1):
                                for d in range(min(e-c,ty-g-b)+1):
                                    A,B = tx-f-c,ty-g-d
                                    other = ix*(ty-d)+iy*(tx-c)+ix*iy
                                    # Choose short fully marked counts instead of long.
                                    for l in range(min(f,tx-c-d)+1):
                                        for r in range(min(g,ty-d-c)+1):
                                            C["short profiles"] += 1
                                            stops = min(a+h+c,b+h+d,c+l,d+r)
                                            if h and tx==ty==h:
                                                stops = min(stops,h-1)
                                            after = other0-e-stops
                                            first = max(after+forced,other0+other-rx-ry)
                                            second = other0-c*r-d*l-c*d-e-min(stops,l,r)
                                            val = first+max(0,second)+mixed+2*z
                                            singles = max(a,rx-x)*iy+max(b,ry-y)*ix
                                            extra = other0-c*r-d*l-c*d+singles
                                            full = other0+other+extra+2*z
                                            val = max(val,full-2*(rx+ry))
                                            # Bound openings by the sum of the two set sizes.
                                            spare = max(0,y-ry)
                                            val += max(0,(f-l)*(spare-1)-spare)
                                            key = (max(f,g),tx-c-l,ty-d-r)
                                            best[key] = min(best.get(key,val),val)
    out = []
    # Scan in increasing cost at fixed number of missed incidences.
    for miss in range(q//2+1):
        ymax = [-1]*(q+1)
        for g,i,j in sorted((val,-i,-j) for (r,i,j),val in best.items() if r==miss):
            if ymax[-i] < -j:
                out.append((g,miss,-i,-j))
                for k0 in range(1-i):
                    ymax[k0] = max(ymax[k0],-j)
    return sorted(out)


@lru_cache(None)
def upper(y,h,r):
    # Try each length of a second group and identify any forbidden match.
    limits = []
    for left in range(y+1):
        for right in range(y+1-left):
            cap = 1000
            for s in range(h+1):
                if max(min(s,left+right),min(s+r,max(left,right)),
                       min(r,left)+min(s,right),min(s,left)+min(r,right))>=h:
                    cap = s-1
                    break
            limits.append((left,y+1-right,cap))
    dist = [0]+[1000]*(y+1)
    for _ in range(y+2):
        for i,j,c in reversed(limits):
            dist[j] = min(dist[j],dist[i]+c)
        for i in range(y+1):
            dist[i] = min(dist[i],dist[i+1])
    return r+dist[-1]


@lru_cache(None)
def two(y,h):
    # Two isolated-center groups and their complementary counts of Y doubles.
    best = 0
    for l,r in product(range(h),repeat=2):
        for u in range(y+1):
            if max(min(l,u)+min(r,y-u),min(l,y-u)+min(r,u),
                   min(l+r,max(u,y-u)))<h:
                best = max(best,l+r)
    return best


@lru_cache(None)
def test(E,F,e,f,room,delta,bonus,miss,y,h,special=False,run_cap=None,geometry=None,compact=False):
    C["run tests"] += 1
    top = 2*e
    if y>=h:
        e = min(e,miss+max([0]+[r for r in range(h) if upper(y,h,r)+miss>=E]))
        top = two(y,h)+miss
    # S139. For each represented run pair min(e_i,f_j)>=1.
    # Thus 4*p*q+delta<=room and q*f>=F, before using shape.
    tight=compact or geometry and geometry[-1] and geometry[0]==geometry[1]==43
    lo=(F+f-1)//f if tight else 1
    high=min(E,(room-delta)//(4*lo)) if tight else E
    for p in range(1,high+1):
        if run_cap is not None and p>run_cap:
            continue
        for z in range(1,min(e,E-p+1)+1):
            cap = min(z,top-z)
            if E-z>(p-1)*cap:
                continue
            if p>1 and cap<1:
                continue
            X = list(levels(E-z,cap,p-1)) if p>1 else []
            X.extend([0]*(z-len(X)))
            X = [v+1 for v in X]
            hi=min(F,(room-delta)//(4*p)) if tight else F
            for q in range(lo,hi+1):
                if tight:
                    lower=2*min(E-p,F-q)
                    if 4*p*q+lower+delta>room:
                        break
                    if p*q+lower+bonus>room:
                        continue
                if special and (E-miss==18 and p-miss>8 or E-miss==19 and q<min(5,F)):
                    continue
                if q*f<F:
                    continue
                if geometry:
                    N,L,a,b,demote,crowded=geometry
                    if p>q+L-F or q>p+N-E:
                        continue
                    if F>2*(b-max(0,p-q)) or E>2*(a-max(0,q-p)):
                        continue
                    if h==11 and sorted((N,L))==[28,30]:
                        # S142. Try both eleven-pair thresholds and S132.
                        start=max(E-miss,a-(L-F))
                        def possible(x,w,t):
                            if b<w:
                                return False
                            for added in range(max(0,x-start)+1):
                                if start+added<x or 4*t-max(0,w-y+added)<42:
                                    continue
                                if added==0 or 2*(a-b)+F-q>=2*x-1:
                                    return True
                            return False
                        if ((a>=26 and possible(12,14,11)) or
                            (a>=23 and possible(13,14,11)) or
                            (a>=24 and possible(13,16,12))):
                            C["retention tests"]+=1
                            continue
                    if demote and F-q>2*(12+b-a):
                        continue
                    if crowded and N==L==43:
                        # S139. Count how many of the represented sites we must
                        # keep after removing all but two singletons.
                        keep=F-max(0,L-2*y-2)
                        if y>=19 and a>32 and E>=22+miss and (
                                p<9 or q<3 and keep>18 or q<4 and keep>22):
                            C["mixed gaps"]+=1
                            continue
                        if y==18 and a>34 and E>=24+miss and q<3 and keep>16:
                            C["mixed gaps"]+=1
                            continue
                        if (y==21 and a>32 and E>=21+miss and q<3 and
                            F>19 and 2*(a-b)+F-q>42):
                            C["demoted"]+=1
                            continue
                    elif crowded and y in (19,20,21):
                        # If at most q slots cover F sites, how many
                        # double tokens must be in those slots?
                        extra=F-(L-2*y)
                        if E>=miss+64-2*y and a>=39+(y==19):
                            if (y>19 and p<=8 or q<=2 and extra>2*(8+(y!=20))
                                or y==21 and q<=3 and extra>22):
                                C["concentrated doubles"]+=1
                                continue
                C["run pairs"] += 1
                twice = 2*dot(X,levels(F,f,q))
                assert max(twice+2*p*q+delta,twice-p*q+bonus)>room,(
                    E,F,e,f,p,q,z,room,delta,bonus)


def ring_suffices(m,x,y,u,need,available):
    # S134. Count possible unpadded units directly and try every edge split.
    edges=u+1
    for a,b in product((m-x-1,m-x),(m-y-1,m-y)):
        if min(a,b)*2<m:
            continue
        doubles=m-max(a,b)
        centers=max(0,edges-2*doubles)
        if centers>m:
            continue
        def price(v):
            return (v-doubles)*(v-3) if v>max(doubles,3) else 0
        total=m*m+2*a*b-2*edges
        loss=min(a+b,(2*a-m)*(2*b-m))
        extra=min(price(v)+price(centers-v) for v in range(centers+1))
        if total-loss+extra>2*(need-2)*(a+b):
            continue
        remaining=2*(need-2)*(a+b)-total+a+b
        for q in range(edges+1):
            if min(available(q,doubles,remaining),available(edges-q,doubles,remaining))>=0:
                return False
    return True


def open_enough(m,x,y,u,need):
    edge = u+1
    for a,b in product((m-x-1,m-x),(m-y-1,m-y)):
        if min(a,b)*2<m:
            continue
        i = m-max(a,b)
        p = max(0,edge-2*i)
        def value(v):
            return (v-i)*(v-3) if v>max(i,3) else 0
        g = min(value(v)+value(p-v) for v in range(p+1))
        num = m*m+2*a*b-a-b-2*edge+g
        if 1-((-num)//(2*(a+b)))<need:
            return False
    return True


@lru_cache(None)
def small_cap(doubles,opposite,need):
    # S128. Try the numbers of singles and doubles in the specified run.
    best=0
    for d in range(doubles+1):
        cutoff=22 if need==32 else 21 if need==31 else 18
        for s in range(cutoff):
            if d+s>=cutoff:
                continue
            singles=max(0,d+s-opposite)
            paired=max(0,d-singles)
            price=4*(s+d)-singles+2*paired+(d-paired)
            if price//2<need:
                best=max(best,2*d+s)
    return best


@lru_cache(None)
def split_exists(a,x,k,need):
    # For a block of width w try the minimum number of opposing doubles
    # assuming the outside contains at least need-d sites and w units.
    def enough(w,d):
        opposite=0
        while 2*opposite+k+2<need-d:
            opposite+=1
        return 3*w+d+min(w,opposite)>=2*need
    width=next((w for w in range(1,a+1) if enough(w,0)),a)
    if 2*width<=a:
        return True
    short=a-width
    if not short:
        return False
    for left in range(min(short,x)+1):
        for right in range(min(short,x-left)+1):
            if x-left-right<=a-2*short and not enough(short,left) and not enough(short,right):
                return False
    return True


@lru_cache(65536)
def minimum_sum(E,F,e,f):
    return dot(levels(E,e),levels(F,f))


def refine(N,L,a,b,u,need,p,q,limit,room,delta,*,lookup=directions,advanced=False,capacity_at=None):
    x,y = N-a,L-b
    k = b-y
    e = max(i for i in range(N+1)
            if 2*y<need or 2*i-x<need)
    f = L
    if a>=2*((need+1)//2)+3:
        f = min(f,k+2*(2*((need-1)//2)-y))
    if a>=2*((need+k+3)//2):
        f = min(f,2*(need-1)-L)
    size = (2*need+k+5)//4
    if x<=need//3:
        if a>=2*size:
            f = min(f,2*need-2-L-x+int(a+1<=2*size+x))
        elif a>size:
            # Test whether one of the two short end blocks must suffice.
            short = a-size
            if not any(4*short+max(l,r)<2*need+k+2
                       for l,r in product(range(x+1),repeat=2)
                       if 0<=x-l-r<=a-2*short):
                f = min(f,2*need-1-L-x)
    if advanced and x<=need//3 and split_exists(a,x,k,need):
        f=min(f,2*need-1-L-x)
    first = advanced and need==23 and min(N,L)>=31 and max(N,L)<=33
    active = (sorted((N,L))==[37,38] and need==27 or
              36<=min(N,L)<=max(N,L)<=37 and need==26)
    blocked = (need==25 and min(N,L)>=34 and max(N,L)<=36 and N+L<=71 or
               need==24 and 33<=min(N,L)<=max(N,L)<=34)
    crowded=advanced and (need==32 and sorted((N,L))==[44,45] or need==31 and N==L==43)
    if crowded:
        assert b>=22
        f=min(f,small_cap(y,x,need))
        e=min(e,small_cap(x,y,need))
    if active or blocked or first:
        assert min(a,b)>=(16 if first else 17 if blocked else 18)
        e=min(e,small_cap(x,y,need))
        f=min(f,small_cap(y,x,need))
    if u>=min(N,L):
        assert min(e,f)>0
        C["empty initial"]+=1
    if min(e,f)<1:
        return
    if u<min(N,L):
        limit = min(limit,(3*room-delta)//2-3*dot(levels(N-u,e),levels(L-u,f)))
    if limit<max(0,2*u-10):
        return
    # S137. The two directional capacities must still sum to at least p.
    if capacity_at is not None:
        lo=capacity_at(q,x,limit)
        hi=capacity_at(u-q,x,limit)
        if lo<0 or hi<0 or lo+hi<p:
            return
    C["detailed"] += 1
    # The alternating-test allowance depends on the inventory only.
    alternating=None
    if advanced:
        pairs=13 if first else (need+1)//2
        kept=b
        while kept>0 and 4*pairs-max(0,kept-y)<2*need:
            kept-=1
        if kept>=pairs:
            alternating=pairs-1+b-kept
    for g,i,c,d in lookup(q,x,k,y):
        if g>limit:
            break
        for h,j,r,s in lookup(u-q,x,k,y):
            if h>limit:
                break
            if i+j>u-p:
                continue
            cap = e
            if 2*y>=need:
                cap = min(cap,(need-1+x-i)//2,(need-1+x-j)//2)
            E = (2*N-u-d-s+1)//2
            F = (2*L-u-c-r+1)//2
            run_cap=geometry=None
            off=x-max(i,j)
            if advanced:
                if p+F>L:
                    continue
                while off>=0 and 2*(x-off)+L-F<u:
                    off-=1
                if off<0:
                    continue
                if 2*y>=need:
                    cap=min(cap,(need-1+off)//2)
                floor=max(E-off,a-L+F)
                # S141. At least 15 free X and at most two singleton Y.
                if (need==21 and sorted((N,L)) in ([28,31],[29,29],[29,30])
                        and floor>14 and a>25 and b>=15 and 15-y<=2):
                    C["fifteen free"] += 1
                    continue
                if need==22 and N==L==30 and floor>=13 and a>=24 and b>=16:
                    if 48-max(0,16-y)>=2*need:
                        C["ring centers"] += 1
                        continue
                if first:
                    # First entry counts free centers, the others count
                    # partners, desired pairs, and total centers required.
                    if any(floor>=v and b>=w and a>=centers and 4*z-max(0,w-y)>=2*need
                           for v,w,z,centers in ((13,16,12,24),(14,15,12,28),(15,15,12,26),
                                                 (15,17,13,27),(16,17,13,24),
                                                 (21,18,14,0),(20,19,14,0),(19,20,14,0))):
                        C["matched circles"] += 1
                        continue
                    cap=min(cap,small_cap(off,y,need))
                demote=first and a>=24 and y>=15 and E-off>=12
                if crowded:
                    cap=min(cap,small_cap(off,y,need))
                geometry=N,L,a,b,demote,crowded
                if alternating is not None:
                    run_cap=off+alternating
            if active or blocked:
                if off<0:
                    continue
                cap=min(cap,small_cap(off,y,need))
                if blocked and y+52-2*need>=13:
                    run_cap = off+12+max(0,k+2*need-52)
                if blocked and need==24 and E-off>=14 and y>=15 and N-x>=28:
                    C["twelve pairs"] += 1
                    continue
                if blocked and E-off>=15 and N-x>=(29 if need==25 else 27) and 52-max(0,17-y)>=2*need:
                    C["blocked centers"] += 1
                    continue
                if any(E-off>=X and b>=Y and 56-max(0,Y-y)>=2*need
                       for X,Y in ((21,18),(20,19))):
                    C["large circles"] += 1
                    continue
            assert min(E,F)>0
            bonus = max(2*u-10,g,h)
            if 6*minimum_sum(E,F,cap,f)+2*bonus+delta<=3*room:
                special=active and y+k==19 and 1<=k<=2
                test(E,F,cap,f,room,delta,bonus,off,y,(need+1)//2,special,run_cap,geometry,
                     compact=capacity_at is not None and N+L>=115)


def replay(*,requests=None,lookup=directions,coarse=None,retighten=False,direct=False):
    available=capacity if coarse is None else coarse
    if coarse is None:
        for q in range(23):
            collect(q,both=True)
        print('edge profiles',count["profiles"],flush=True)
    old = [(27,29,20),(28,28,20),(30,31,22),(31,31,22),(29,29,21),(29,30,21)]
    for m,n,need in (old if requests is None else requests):
        U = 2*m+1+int(m!=n)
        for ix,iy in product(range(m//2+1),range(n//2+1)):
            C["inventories"] += 1
            N,L,x,y = (m,n,ix,iy) if m-ix>=n-iy else (n,m,iy,ix)
            a,b = N-x,L-y
            base = 3*a*b+x*b+y*a+x*y
            margin = (2*need-1)*(a+b)-base
            delta = max(0,a+b-(a-x)*(b-y))
            if margin < -10:
                continue
            lo,hi=0,min(N+2*y,L+2*x)
            if direct:
                # The fixed centers use at most L incident edges.
                lo=max(0,(a*(3*b+y-2*need+1)-2*b*b+1)//2)
                if lo>L:
                    continue
                # Test the concave bound at its nearest feasible maximizer.
                z=min(hi,max(32,lo))
                if 7*z*z>96*(margin-2*m)+448*z:
                    continue
            for u in range(lo,hi+1):
                if U==61 and need==22 and coarse is not None and ring_suffices(m,x,y,u,need,available):
                    C["ring"] += 1
                    continue
                if (U==67 or U==59 and not retighten) and open_enough(m,x,y,u,need):
                    C["cyclic"] += 1
                    continue
                room = margin+2*u
                if 7*u*u>64*(room+u):
                    continue
                limit = min(room,(3*room-delta-6*max(0,m-u))//2)
                if limit<max(0,2*u-10):
                    continue
                for p in range(max(0,u-2*x),min(L,u)+1):
                    if a>b and 2*a*L-2*b*b+(b-y)**2-2*p>2*a*(need-1):
                        continue
                    if a>b and a*(3*b+y-1)-2*(b*b+p)>2*a*(need-1):
                        continue
                    if sum((v-x)*(v-3) for v in (p//2,p-p//2) if v>max(x,3))>room:
                        continue
                    if a>b and not flags(N,L,a,b,room,u,need):
                        break
                    for q in range(u+1):
                        left,right = available(q,x,limit),available(u-q,x,limit)
                        if min(left,right)<0 or left+right<p:
                            continue
                        assert (a>b or coarse is not None and U==64) and (u<m or (m,n)==(28,30)) and (requests is not None or max(q,u-q)<=14)
                        refine(N,L,a,b,u,need,p,q,limit,room,delta,lookup=lookup,advanced=coarse is not None,
                               capacity_at=available if retighten else None)
                    break
        print(U,dict(C),flush=True)


if __name__=="__main__":
    replay()
