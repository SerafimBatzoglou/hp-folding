"""S109. Isolated centers grouped by intervening Y doubles."""
from collections import Counter
from math import isqrt
from functools import lru_cache
from itertools import product
from check_inner_counts import table,parts,bound
from check_five import flags
from check_concentration import zmin,rows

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
                        R,S=q-f,q-g
                        t,m=R-i,S-j
                        second=f*g+A*m+(f+c)*B+n*d+c*w
                        count=max(A-(x-f-c-i),g+j-z-h)
                        other=max(B-(y-g-d-j),f+i-z-h)
                        new=R*S-c*j-d*i+second+count*j+other*i-2*(R+S)+2*z
                        val = max(val,new)+max(0,n*Y0-n-Y0)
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


@lru_cache(None)
def slots(y,h,r):
    # Prefix bounds on isolated centers outside a designated run with r centers.
    # At most h-1 centers may be matched to doubles.
    best = [0]+[10**6]*(y+1)
    for j in range(y+1):
        for i in range(j+1):
            low,high = sorted((i,y-j))
            cap = 10**6
            if i+y-j>=h:
                cap = h-1
            if high>=h:
                cap = h-1-r
            for a,b in ((low,high),(high,low)):
                if min(r,a)+b>=h:
                    cap = min(cap,h-1-min(r,a))
            best[j+1] = min(best[j+1],best[i]+cap)
    return best[-1]+r


@lru_cache(None)
def run_limit(K,delta,E,F,e,f,y,h,miss,small=False,excess=None,shape=None):
    # miss bounds the isolated sites off the spaced set.
    stats["run tests"] += 1
    top = 2*e
    if y>=h:
        e = min(e,miss+max([0]+[r for r in range(h) if slots(y,h,r)>=E-miss]))
        m = h-1
        top = miss+max(m,2*(2*m-y),2*m-(y+1)//2)
    high = -1
    for r in range(1,min(E,e)+1):
        for i,rest in (rows(E-r,min(r,top-r)) if E>r else [(0,[])]):
            if excess is not None and i+1>12+excess+miss:
                continue
            if small and E-miss==18 and 1+i>8+miss:
                continue
            for j,Y in rows(F,f):
                if small and E-miss==19 and j<min(F,5):
                    continue
                if shape:
                    # S132. Count units between represented runs.
                    N,L,a,b,retain,crowded = shape
                    P = i+1
                    if P-j>min(L-F,b-(F+1)//2) or j-P>min(N-E,a-(E+1)//2):
                        continue
                    if h==11 and (N,L) in ((28,30),(30,28)):
                        # S142. Free centers by deleting first sites of doubles.
                        T=max(E-miss,a-L+F)
                        D=a-b+(F-j+1)//2
                        if any(a>=all_x and b>=units and max(T,D)>=free
                               and y>=doubles+max(0,free-T)
                               for free,all_x,units,doubles in
                               ((13,23,14,12),(12,26,14,12),(13,24,16,10))):
                            stats["retention tests"]+=1
                            continue
                    if retain and a-b+(F-j+1)//2>=13:
                        continue
                    if crowded and N==L==43:
                        # S139. Allow two singletons, using S132 retention if necessary.
                        D=(F-max(0,b-y-2)+1)//2
                        if ((y>=19 and a>=33 and E-miss>=22 and
                             (P<=8 or j<=2 and D>=10 or j<=3 and D>=12)) or
                            (y==18 and a>=35 and E-miss>=24 and j<=2 and D>=9) or
                            (y==21 and a>=33 and E-miss>=21 and F>=20 and
                             j<=2 and a-b+(F-j+1)//2>=22)):
                            stats["singletons"]+=1
                            continue
                    elif crowded:
                        # At least D doubles occupy at most j gaps between
                        # any E-miss chosen isolated centers from the P runs.
                        D=(F-(b-y)+1)//2
                        if (y==19 and a>=40 and E-miss>=26 and j<=2 and D>=10 or
                            y==20 and a>=39 and E-miss>=24 and (P<=8 or j<=2 and D>=9) or
                            y==21 and a>=39 and E-miss>=22 and
                            (P<=8 or j<=2 and D>=10 or j<=3 and D>=12)):
                            stats["concentrated doubles"]+=1
                            continue
                pairs = (1+i)*j
                if 4*pairs+delta>K:
                    break
                z = sum(min(l,w) for l in [r]+rest for w in Y)
                if 2*z+2*pairs+delta<=K:
                    high = max(high,K-2*z+pairs)
    return high


def ring_opens(m,x,y,t,u,tabs):
    # S134. Recompute both partitions after closing the two H ends.
    edges = u+1
    for r0,s0 in product((x,x+1),(y,y+1)):
        r,s = sorted((r0,s0))
        if 2*s>m or edges>m+2*r:
            continue
        a,b = m-r,m-s
        K = (2*t-1)*(a+b)-m*m-2*a*b+2*edges
        p = max(0,edges-2*r)
        delta = max(0,a+b-(m-2*r)*(m-2*s))
        if K<delta+sum(max(0,j-r)*max(0,j-3) for j in (p//2,(p+1)//2)):
            continue

        def credit(q):
            base = (7*q*q-32*q+15)//16
            return base if q>=len(tabs) else max(base,tabs[q][min(q,r)][0])

        if any(max(credit(q),credit(edges-q))<=K for q in range(edges//2+1)):
            return False
    return True


def opens(m,x,y,t,u):
    u += 1
    for r,s in product((x,x+1),(y,y+1)):
        i,j = sorted((r,s))
        if 2*j>m:
            continue
        p = max(0,u-2*i)
        H = sum(max(0,v-i)*max(0,v-3) for v in (p//2,(p+1)//2))
        if m*m+2*(m-i)*(m-j)-2*u+H<=(2*t-1)*(2*m-i-j):
            return False
    return True


@lru_cache(None)
def one_run(sites,doubles,partners,need):
    # S128–132. At 25 contacts even 17 matches suffice.
    allowed = 0
    for r in range(sites+1):
        for d in range(min(r//2,doubles)+1):
            n = r-d
            if n>=(22 if need in (31,32) else 18):
                continue
            p = min(n,partners)
            if 3*n+p+d+max(0,d+p-n)<2*need:
                allowed = r
    return allowed


def refine(N,L,a,b,t,u,p,q,K,delta,*,lookup=profiles,advanced=False,budget_test=None):
    x,y,k = N-a,L-b,2*b-L
    h = t//2+1
    e = (t+x)//2 if y>=h else N
    f = L
    if a>=2*h+3:
        f = min(f,4*(h-1)-2*y+k)
    if a>=2*((t+k+4)//2):
        f = min(f,2*t-L)
    H = (2*t+k+7)//4
    diff = 2*H-a
    if t+1>=3*x and (diff<=0 or (a>H and (x-diff+1)//2>=2*t+k+4-4*(a-H))):
        f = min(f,2*t-L-x+int(a-2*H+1<=x))
    short = advanced and t==22 and N+L in (63,64,65)
    if advanced and t+1>=3*x:
        # S132. When a block has B units and d doubles, 6B+d suffices
        # at 3(t+1)+k+1 by preferentially matching outside doubles.
        target = 3*(t+1)+k+1
        length = (target+5)//6
        c = a-length
        if c>=length or (c>0 and 6*c+max(0,(x+c-length+1)//2)>=target):
            f = min(f,2*t-L-x+1)
    small = (N+L==75 and t==26) or (N+L in (72,73,74) and t==25)
    twelve = N+L in (66,67,68) and t==23
    blocked = short or twelve or (N+L in (69,70,71) and t==24)
    if small or blocked:
        assert a>=b>=18-int(blocked)-int(short)
        e = min(e,one_run(N,x,y,t+1))
        f = min(f,one_run(L,y,x,t+1))
    crowded = advanced and (N+L==89 and t==31 or N==L==43 and t==30)
    if crowded:
        assert a>=b>=22
        e = min(e,one_run(N,x,y,t+1))
        f = min(f,one_run(L,y,x,t+1))
    if u>=min(N,L):
        assert min(e,f)>0
        stats["empty initial"]+=1
    hi = min(K,(3*K-delta)//2-3*zmin(max(0,N-u),max(0,L-u),e,f))
    if hi<2*u-10:
        return
    # S137. Reapply the incidence cap after bounding the run sizes.
    if budget_test is not None and not budget_test(hi):
        return
    stats["refined"] += 1
    for g,v,i,j in lookup(q,x,k,y):
        if g>hi:
            break
        for r,w,c,d in lookup(u-q,x,k,y):
            if r>hi:
                break
            if v+w<p:
                continue
            E,F = N-(u+j+d)//2,L-(u+i+c)//2
            # A fixed omitted X site meets at most one edge per reading.
            loss = max(q-v,u-q-w)
            if advanced:
                if p>L-F:
                    continue
                loss=max(loss,(u-L+F+1)//2)
                if loss>x:
                    continue
            cap = (t+x-loss)//2 if 2*y>t else N
            if crowded:
                cap = min(cap,one_run(N,x-loss,y,t+1))
            if small or blocked:
                if loss>x:
                    continue
                cap = min(cap,one_run(N,x-loss,y,t+1))
                T = E-x+loss
                if short:
                    T=max(T,a-L+F)
                    if (T>=13 and y>=14 and a>=24) or (T>=15 and a>=26 and y>=13):
                        stats["sixteen or fifteen units"] += 1
                        continue
                    if T>=19 and b>=20 and y>=10:
                        continue
                    if T>=16 and b>=17 and y>=11 and a>=24:
                        continue
                if (twelve or short) and T>=14 and a>=28 and y>=(13 if short else 15):
                    stats["twelve pairs"] += 1
                    continue
                if (short and T>=15 and a>=27 and y>=11 and b>=17 or
                    blocked and not short and T>=15 and a>=29-2*twelve and y>=15-2*twelve):
                    stats["blocked centers"] += 1
                    continue
                singles = 10 if short else ((8 if twelve else 6) if blocked else 2)
                if (T>=21 and b>=18 and y>=18-singles) or (T>=20 and b>=19 and y>=19-singles):
                    stats["large circles"] += 1
                    continue
            if advanced and N+L==60 and t==21:
                # S132 section 3. Now four of the sixteen may be singletons.
                if max(E-x+loss,a-L+F)>=13 and a>=24 and b>=16 and y>=12:
                    stats["sixteen units at 61"] += 1
                    continue
            # S141. The 15-free row of S132, with two singleton partners.
            if (advanced and t==20 and N+L in (58,59) and a>=26 and b>=15
                    and y>=13 and max(E-x+loss,a-L+F)>=15):
                stats["fifteen free"] += 1
                continue
            assert min(E,F)>0
            z = zmin(E,F,cap,f)
            need = max(g,r,2*u-10)
            if 3*K<6*z+2*need+delta:
                continue
            stats["final tests"] += 1
            excess = b-min(b,y+2+2*twelve) if blocked and y>=11-2*twelve else None
            special = small and b==19 and 17<=y<=18
            shape=None
            if advanced:
                if short:
                    excess=max(0,k-6) if y>=7 else None
                elif y+2*(2*h-t-1)>=h:
                    # run_limit writes the upper bound as 12+excess+miss
                    excess=h-13+max(0,k-2*(2*h-t-1))
                retain=short and a>=24 and y>=15 and E-x+loss>=12
                shape=(N,L,a,b,retain,crowded)
            assert run_limit(K,delta,E,F,cap,f,y,h,x-loss,special,excess,shape)<need,(N,L,x,y,t,u,q,p,K,E,F,cap,f,z,need)


def check(*,targets=None,lookup=profiles,coarse=None,retighten=False,selected=None,direct=False):
    tabs = [] if coarse is None else coarse
    for q in range(23 if coarse is None else 0):
        A,c = table(q,both=True)
        tabs.append(A)
        stats["coarse profiles"] += c
    for U in ((56,57,63,60,59,62) if targets is None else sorted(targets)):
        m,n = (U-1)//2,29 if U==56 else U//2
        if selected and U in selected:
            n = selected[U]
            assert m<n and 2*m+2==U
        t = (17*U-1)//50 if targets is None else targets[U]-1
        for N,L in sorted({(m,n),(n,m)}):
            for a in range((N+1)//2,N+1):
                for b in range((L+1)//2,min(a,L)+1):
                    stats["inventories"] += 1
                    J = N*L+2*a*b-(2*t+1)*(a+b)
                    if J>10:
                        continue
                    x,y,k = N-a,L-b,2*b-L
                    D = 2*a*(L+2*b)-4*b*b-2*a-4*a*t
                    Q = 2*a*L-2*b*b+k*k-2*a*t
                    delta = max(0,a+b-(N-2*x)*k)
                    lo,hi = 0,min(N+2*y,L+2*x)
                    if direct:
                        # 7 u^2 - 448 u + 96(J + 2m) <= 0, and 4u >= D.
                        r = 224**2-7*96*(J+2*m)
                        if r<0:
                            continue
                        lo = max(lo,(224-isqrt(r)+6)//7,(D+3)//4)
                        hi = min(hi,(224+isqrt(r))//7)
                    for u in range(lo,hi+1):
                        K = 2*u-J
                        if U==61 and t==21 and coarse is not None and ring_opens(m,x,y,t,u,tabs):
                            stats["ring"] += 1
                            continue
                        if (U==67 or U==59 and not retighten) and opens(m,x,y,t,u):
                            stats["cyclic"] += 1
                            continue
                        p = max(0,(D+3)//4,(Q+1)//2,u-2*x) if a>b else max(0,u-2*x)
                        if p>min(L,u) or 7*u*u>64*(K+u):
                            continue
                        if K<sum(max(0,z-x)*max(0,z-3) for z in (p//2,(p+1)//2)):
                            continue
                        if a>b and not flags(a,b,x,y,k,u,D,K):
                            continue
                        cap = min(K,(3*K-delta)//2-3*max(0,m-u))
                        if cap<2*u-10:
                            continue

                        def gain(q,j):
                            base = (7*q*q-32*q+15)//16
                            return base if q>=len(tabs) else max(base,tabs[q][min(q,x)][j])

                        for q in range(u//2+1):
                            def fits(budget):
                                return any(max(gain(q,j),gain(u-q,p-j))<=budget
                                           for j in range(max(0,p+q-u),min(q,p)+1))
                            if not fits(cap):
                                continue
                            assert (a>b or coarse is not None and U==64) and (u<m or (m,n)==(28,30)) and (targets is not None or u-q<=14),(U,N,L,x,y,q,u)
                            refine(N,L,a,b,t,u,p,q,K,delta,lookup=lookup,advanced=coarse is not None,
                                   budget_test=fits if retighten else None)
        print(U,t+1,dict(stats),flush=True)


if __name__=="__main__":
    check()
