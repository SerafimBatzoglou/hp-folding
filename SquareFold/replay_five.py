"""S106. Edge-first replay with separate directional capacities and run counts."""
from collections import Counter
from functools import lru_cache
from itertools import product
from replay_inner_counts import collect, profiles, flags, count

C = Counter()


@lru_cache(None)
def capacity(q,x,limit):
    if 7*q*q-32*q>16*limit:
        return -1
    if q>17:
        return q
    return max((cap for (d,cap),g in profiles[q].items()
                if d<=x and g<=limit),default=-1)


@lru_cache(None)
def directions(q,x,k):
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
                                            key = (min(rx,ry),tx-c-l,ty-d-r,rx-c-l,ry-d-r)
                                            best[key] = min(best.get(key,val),val)
    return tuple((v,*key) for key,v in best.items())


@lru_cache(None)
def run_test(E,F,delta,room,lo,g,a,b,h,c,d):
    C["run tests"] += 1
    for p in range(lo,E+1):
        for q in range(1,F+1):
            # Put the excess of each list into a single large run.
            twice = 2*((p-1)*q+q-1+min(E+1-p,F+1-q))
            if twice+2*p*q+delta>room:
                continue
            C["run pairs"] += 1
            if g+twice>room+min(p,b)*min(q,a):
                continue
            assert h+twice>room+min(p,d)*min(q,c),(E,F,p,q,g,h,room)


def refine(N,L,a,b,u,need,p,q,limit,room,delta):
    C["detailed tests"] += 1
    x,y = N-a,L-b
    left,right = ([row for row in directions(r,x,b-y) if row[0]<=limit]
                  for r in (q,u-q))
    for (g,s,j,l,c,d),(h,t,i,m,e,f) in product(left,right):
        if s+t<p:
            continue
        # Each parity has u incidences. Long entries on the other
        # parity count the vertices of degree one in this graph.
        if (u-l-m)%2 or (u-i-j)%2:
            continue
        E = N-l-m-(u-l-m)//2
        F = L-j-i-(u-i-j)//2
        if 3*room<2*max(g,h)+delta+6*min(E,F):
            continue
        lo = 1+int(2*min(E-x,y)>=need)
        run_test(E,F,delta,room,lo,g,c,d,h,e,f)


def replay():
    for q in range(18):
        collect(q,both=True)
    print('edge profiles',count["profiles"],flush=True)
    for m,n in [(38,39),(35,36),(32,33),(29,31),(29,30)]:
        need = (35*(2*m+2)+103)//104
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
                        assert u<m and max(q,u-q)<=12
                        refine(N,L,a,b,u,need,p,q,limit,room,delta)
                    break  # All later tests only get stronger when p increases.
        print(m,n,dict(C),flush=True)


if __name__=="__main__":
    replay()
