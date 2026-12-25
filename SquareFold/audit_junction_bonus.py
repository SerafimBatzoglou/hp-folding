"""S126. Independent run counts, mark recursion, and literal lattice walks."""
from bisect import bisect_right
from functools import cache
from itertools import groupby, product
from random import Random
from audit_coupled_marks import inspect, stats
from audit_reset_gap import sources
from audit_spaced_gap import C, numbers, physical
from inserts import plans as base
from junction_bonus import plans, candidate
from wide_gap import joint


def flanked(w):
    H = [i for i,c in enumerate(w) if c=="H"]
    isolated = {i for i in H if i-1 not in H and i+1 not in H}
    k = next(i for i,x in enumerate(H) if (x-H[i-1])%2)
    runs = [list(g) for _,g in groupby(H[k:]+H[:k],lambda x:x%2)]
    out = [0,0]
    for i,r in enumerate(runs):
        if len(r)==1 and r[0] in isolated and all(isolated.intersection(t)
                for t in (runs[i-1],runs[(i+1)%len(runs)])):
            out[r[0]%2] += 1
    return out


def edges(w,p):
    H = {i for i,c in enumerate(w) if c=="H"}
    ends = []
    for i in sorted(H,reverse=True):
        if i%2==p and (not ends or ends[-1]-i>2):
            ends.append(i)
    ends.reverse()
    occupied = {bisect_right(ends,i)%len(ends) for i in H
                if i%2!=p and i-1 not in H and i+1 not in H}
    return sum((i+1)%len(ends) not in occupied for i in occupied)


def count(w,L,p):
    n = len(w)+4+len(w)%2
    # Read the parity and sizes directly. Search all odd offsets.
    s = ["R" if x[0]%2!=p else str(len(x))+str(len(y)) for x,y in L]
    fans = sum(s[i-2:i+1]==["R","11","R"] for i in range(3,len(L)))
    def hook(i):
        y = L[i-1][1][-1]
        return any((y-z)%n<len(w) and w[(y-z)%n]=="H"
                   for z in range(3,(y-L[i][1][0])%n-2,2))
    T,U = set(),set()
    yes = False
    for i in range(len(L)):
        if s[i]=="R":
            yes = False
        elif s[i][-1]=="1":
            yes = True
        elif i and s[i-1]!="R" and s[i]=="12" and i+1<len(L) and hook(i):
            if s[i+1]=="12" and (i+2==len(L) or s[i+2]!="R" and
                                  (L[i+2][0][0]-L[i+1][0][0])%n>=4):
                T.add(i)
            if s[i+1]=="11" and yes and hook(i+1):
                U.add(i)
    @cache
    def opt(i,ready):
        if i==len(L):
            return 0
        best = opt(i+1,s[i]!="R" and (ready or s[i][-1]=="1"))
        if i in T or i in U and ready:
            best = max(best,1+opt(i+2,i in U))
        return best
    total = opt(0,False)
    opt.cache_clear()
    return fans,len(T),len(U),total


def check(w,full=False):
    if any("H" not in w[i::2] for i in (0,1)):
        return
    C["words"] += 1
    counts,F = numbers(w),flanked(w)
    u = sum(w[i:i+2]=="HH" for i in range(len(w)))
    for side in (0,1):
        N,a,_,P = counts[side]
        L,b,_,Q = counts[1-side]
        x,y,k,p,q = N-a,L-b,2*b-L,len(P),len(Q)
        h,j = a+b,2+int(u>0)
        d,e = (sum(t>1 for t in runs) for runs in (P,Q))
        f,g,E = F[side],F[1-side],edges(w,side)
        assert f>=q-d-2*u and g>=p-e-2*u and e>=q-u-k
        assert E<=q-f and g<=k
        p0,b0,T,U = sources(w,side)
        assert (p0,b0)==(p,b) and T+U>=p-k
        A = max(0,N-4*x-q-2*E)
        B = max(0,N-3*x-q-E)
        best = old = fan = t = r = bonus = 0
        for (v,price,ls),(v0,pr0,ls0) in zip(plans(w,side),base(w,side),strict=True):
            assert ls==ls0
            count_f,tc,uc,added = count(w,ls,side)
            assert price==pr0+count_f+added and v==v0+price//2-pr0//2
            assert 2*added>=tc and added>=uc
            best,old = max(best,v),max(old,v0)
            fan += count_f
            t += tc
            r += uc
            bonus += added
            C["cuts"] += 1
            C["combined"] += count_f>0 and added>0
            C["junctions"] += count_f
            C["paired"] += added
            if price>pr0 and (full or C["cuts"]%37==0):
                physical(w,ls,price,joint(w),short=True)
                C["combined drawn"] += count_f>0 and added>0
        R = min(p,q)
        assert fan>=f*g-4*min(f,g),(w,side,fan,f,g)
        assert t>=T*A-j*h and r>=U*B-E*y-(j+1)*h,(w,side,t,r,T,U,A,B,E)
        Z = sum(min(v,z) for v in P for z in Q)
        assert Z>=p*q+d*e
        assert (2*max(2,best)+1)*h>=N*L+2*a*b-2*u+2*p*q+2*Z+fan+bonus
        C["best improved"] += best>old
        C["positive U"] += U*B>E*y+(j+1)*h
        C["positive T"] += T*A>j*h
        C["positive junction"] += f*g>4*R


def stress():
    rng = Random(126)
    for t in range(160):
        data = []
        for i in range(rng.randrange(4,11)):
            data.append("H"+"".join("P"*rng.choice((1,3,3,3,5))+"H"
                                     for _ in range(rng.choice((0,0,0,1,2,4,8)))))
            data.append("P"*rng.choice((0,2,4,4,8)))
            data.append("P".join("H"*rng.choice((1,1,1,2,2,3,4))))
            data.append("P"*rng.choice((0,2,4,4,6,10)))
        check("".join(data),t<12)
    for t in range(4,21):
        for v in ("HPP","HPPPP","HPPPPHPPPPHPPPPHPPPPHPHPPPPHPPPP",
                  "HPPPHPPPHPPPHPPPPHPPPPHPPPHPPPHPPPHPPPPHPHPPPP",
                  "HPPPHPPPHPPPHPPPPHPHPHPHPPPP"):
            check(v*t)


def boundary():
    for m,u in [(350,0),(350,1),(350,2),(352,0)]:
        for ext in (0,1):
            # Exact radical comparison, including the sign before squaring.
            shift = 16*(7+2*(u>0)+2*u)
            r = next(i for i in range(m) if 32*i+m-shift>=0 and
                     (32*i+m-shift)**2>=65*m*m)
            lengths = [3]*(r-1)+[m-3*(r-1)]
            chunks = []
            for i,c in enumerate(lengths):
                a = 2 if i==1 and u>1 else 1 if i else m+ext-r+1-(u>1)
                chunks.append("PPPP" if i!=1 or u<2 else "")
                chunks.append("PPP".join("H"*a))
                chunks.append("" if i==0 and u else "PPPP")
                chunks.append("P".join("H"*c))
            w = "".join(chunks)
            counts = numbers(w)
            assert sorted(row[0] for row in counts)==[m,m+ext]
            assert all(len(row[3])==r for row in counts)
            assert sum(w[i:i+2]=="HH" for i in range(len(w)))==u
            assert "HPPH" not in w and r<(18*m+76)//77+(4 if u else 2)
            if ext:
                w = w[::-1]
            val = inspect(w,candidate(w))
            assert 8*val>=3*(2*m+1+ext)
            print(m,u,ext,r,val,flush=True)


if __name__=="__main__":
    for n in range(2,12):
        for word in product("HP",repeat=n):
            check("".join(word),True)
    stress()
    print(C,stats,flush=True)
    for key in ("combined drawn","best improved","positive U","positive T","positive junction"):
        assert C[key]>0,key
    boundary()
