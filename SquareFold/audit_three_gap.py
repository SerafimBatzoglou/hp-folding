"""S112. Physical moves, actual contacts and independent run counts."""
from collections import Counter
from itertools import product,groupby
from random import Random
from audit_coupled_marks import stats,inspect
from audit_restore import grouping
from inserts import plans as original
from swing import schedule
from bilateral import draw
from three_gap import plans,moves,candidate,routes

counts = Counter()


def near(p,q):
    return abs(p[0]-q[0])+abs(p[1]-q[1])==1


def local():
    for d,e in product([*range(4,40,2),88,204],[*range(6,42,2),90,200]):
        for f,kind in ((0,"three/flat"),(0,"three/up"),(4,"three/up")):
            x,y = routes(f,d,e,2,kind)
            x = [(0,0)]+x
            y = [(0,1) if f else (1,0)]+y
            assert len(x)==1+d and len(y)==e+3
            pts = x+y
            assert len(set(pts))==len(pts)
            assert all(near(p,q) for arm in (x,y) for p,q in zip(arm,arm[1:]))
            for i,j in x[1:]+y[1:]:
                assert j>int(f==4) or (f==4 and i<0 and j>=0)
            if kind=="three/flat":
                assert y[-1]==(x[-1][0]+1,x[-1][1])
                assert max(j for i,j in pts)==y[-1][1]
            else:
                a,b = x[-1]
                assert y[-1]==(a,b+1)
                assert all(j<=b+1 and (j<b or i>=a) for i,j in pts)
            assert sum(near(p,q) for p in (y[3],x[-1]) for q in (y[0],y[e],y[-1]))>=3
            counts["local"] += 1


def inspect_plan(w,weight,ls):
    n = len(w)+4+len(w)%2
    v,steps = schedule(ls,n,required=weight-1,positioned=moves(w))
    path = draw(w,steps)
    actual = inspect(w,path)
    prev = None
    claimed = set()
    def add(i,j):
        k = min(i,j),max(i,j)
        assert k not in claimed and w[i]==w[j]=="H" and near(path[i],path[j])
        claimed.add(k)
    for s,x,y,z,kind,g in steps:
        if prev:
            i,j = prev if s==1 else prev[::-1]
            if kind in ("three/up","three/flat"):
                h = (j-3*s)%n
                counts[kind] += 1
                if kind=="three/flat":
                    add(h,y)
                    add(h,z)
                elif near(path[x],path[y]):
                    add(h,y)
                    add(x,y)
                else:
                    add(h,j)
                    add(h,y)
            elif kind in ("right","share"):
                add(x,j)
            elif kind=="left":
                add(i,y)
            elif kind=="square":
                add(i,x)
                add(j,y)
        if kind in ("three/up","three/flat"):
            add(x,z)
        else:
            add(j if kind=="side" else x,y)
            if y!=z:
                add(x,z)
        prev = (x,z) if s==1 else (z,x)
    cost = int((ls[0][0][0]-ls[0][1][0])%n==1)+int((ls[-1][1][-1]-ls[-1][0][-1])%n==1)
    assert v==len(claimed)
    assert actual>=sum(j>i+1 for i,j in claimed)>=v-cost


def test(w,draws=False):
    h = [i for i,c in enumerate(w) if c=="H"]
    if not h or all(i%2==h[0]%2 for i in h):
        return
    t = next(j for j,i in enumerate(h) if i%2!=h[j-1]%2)
    runs = [list(g) for p,g in groupby(h[t:]+h[:t],lambda i:i%2)]
    isolated = {i for i in h if i-1 not in h and i+1 not in h}
    counts["words"] += 1
    n = len(w)+4+len(w)%2
    for p in (0,1):
        X,Y = ([i for i in h if i%2==a] for a in (p,1-p))
        x,y = grouping(X),grouping(Y[::-1])
        q = sum(bool(isolated.intersection(g)) and g[0]%2!=p for g in runs)
        s = sum(g[-1] in isolated and g[-1]%2==p and g[-1]+3 in isolated for g in runs)
        a,b = len(x),len(y)
        f = max(0,3*a-2*len(X)-2*q)
        g = max(0,s-2*b+len(Y))
        lb = max(0,f*g-(a+b)*(2 if "HH" in w else 1))
        new = list(plans(w,p))
        old = list(original(w,p))
        assert len(new)==len(old)
        fresh = 0
        for (v,u,l),(v0,u0,l0) in zip(new,old):
            assert v>=v0 and u>=u0 and l0==l
            fresh += u-u0
            counts["lists"] += 1
            if u>u0 and (draws or counts["lists"]%5==0):
                inspect_plan(w,u,l)
        assert fresh>=lb,(w,p,f,g,fresh,lb)
        counts["nontrivial bounds"] += lb>0
        counts["bonuses"] += fresh
        counts["strict improvements"] += max([0]+[v for v,_,_ in new])>max([0]+[v for v,_,_ in old])


def boundary():
    total = 0
    for m in (192,256):
        for c in (2,4):
            for j,wider in ((225,False),(233,True)):
                R = (j*m+999)//1000+c
                S = c+m-16*(R-c)**2//m
                assert 0<S<=R and R<m//4+(2 if c==4 else 0)
                assert 16*(R-c)**2+m*(S-c)>=m*m>16*(R-c)**2+m*(S-c-1)
                X,Y = m+int(wider),m
                def spread(T,i):
                    return (i+1)*T//R-i*T//R
                bits = []
                for i in range(R):
                    if i:
                        bits.append("" if c==4 and i==1 else "PPPP")
                    bits.append("PPP".join("H"*spread(X,i)))
                    bits.append("PP" if i<S else "PPPP")
                    bits.append("P".join("H"*spread(Y,i)))
                w = "".join(bits)
                if wider:
                    w = w[::-1]
                assert ("HH" in w)==(c==4)
                assert sorted(w[i::2].count("H") for i in (0,1))==[Y,X]
                assert sum(w.startswith("HPPH",i) for i in range(len(w)))==S
                indices = [i for i,u in enumerate(w) if u=="H"]
                H = set(indices)
                iso = {i for i in H if i-1 not in H and i+1 not in H}
                cut = next(i for i,h in enumerate(indices) if (h-indices[i-1])%2)
                ring = indices[cut:]+indices[:cut]
                eligible = [0,0]
                for p,run in groupby(ring,lambda i:i%2):
                    eligible[p] += bool(iso.intersection(run))
                assert min(eligible)==R
                assert max(sum(i%2==p and i+3 in iso for i in iso) for p in (0,1))==S
                v = inspect(w,candidate(w))
                assert 8*v>=3*(2*m+2)
                total += v
                print("boundary",m,c,R,S,v,flush=True)
    assert total>0


if __name__=="__main__":
    local()
    for k in range(2,14):
        for w in product("HP",repeat=k):
            test("".join(w),True)
    rng = Random(112)
    for i in range(320):
        w = "H"+"".join("P"*rng.choice((0,1,1,2,2,3,3,3,4,15))+"H"
                        for _ in range(rng.randrange(8,40)))
        test(w,i<50)
    for j in range(2,27):
        w = ("HPPPHPPPHPPHPHPP"*j)[:-2]
        test(w)
        if j<=10:
            inspect(w,candidate(w))
    assert counts["nontrivial bounds"] and counts["three/up"] and counts["three/flat"]
    print(counts,stats,flush=True)
    boundary()
    print("including boundaries",stats)
