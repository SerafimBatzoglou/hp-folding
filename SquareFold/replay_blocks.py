"""S108. Edge-first replay with a separate envelope per missed incidence count."""
from collections import Counter
from functools import lru_cache
from itertools import product
from replay_inner_counts import collect, profiles, flags, count
from replay_concentration import levels,dot,test,C as old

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


def refine(N,L,a,b,u,need,p,q,limit,room,delta):
    x,y = N-a,L-b
    k = b-y
    e = max(i for i in range(N+1)
            if 2*y<need or 2*i-x<need)
    f = L
    if a>=2*((need+1)//2)+3:
        f = min(f,k+2*(2*((need-1)//2)-y))
    if a>=2*((need+k+3)//2):
        f = min(f,2*(need-1)-L)
    if 4*(a//2)>=2*need+k+2 and x<=need//3:
        f = min(f,2*need-1-L-x)
    if min(e,f)<1:
        return
    limit = min(limit,(3*room-delta)//2-3*dot(levels(N-u,e),levels(L-u,f)))
    if limit<max(0,2*u-10):
        return
    C["detailed"] += 1
    for g,i,c,d in directions(q,x,k,y):
        if g>limit:
            break
        for h,j,r,s in directions(u-q,x,k,y):
            if h>limit:
                break
            if i+j>u-p:
                continue
            cap = e
            if 2*y>=need:
                cap = min(cap,(need-1+x-i)//2,(need-1+x-j)//2)
            E = (2*N-u-d-s+1)//2
            F = (2*L-u-c-r+1)//2
            bonus = max(2*u-10,g,h)
            if 6*dot(levels(E,cap),levels(F,f))+2*bonus+delta<=3*room:
                test(E,F,cap,f,room,delta,bonus)


def replay():
    for q in range(23):
        collect(q,both=True)
    print('edge profiles',count["profiles"],flush=True)
    for m,n,need in [(33,34,24),(32,33,23),(32,32,23)]:
        U = m+n+1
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
                        assert u<m and max(q,u-q)<=14
                        refine(N,L,a,b,u,need,p,q,limit,room,delta)
                    break
        print(U,dict(C),dict(old),flush=True)


if __name__=="__main__":
    replay()
