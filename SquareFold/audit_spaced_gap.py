"""S114. Exhaust short words, audit literal paths and check the product independently."""
from collections import Counter
from itertools import groupby, product
from random import Random
from audit_coupled_marks import inspect, stats
from audit_three_gap import near
from bilateral import draw, mask
from swing import schedule
from inserts import plans as base
from three_gap import plans as prior
from spaced_gap import plans, bonuses, routes, offsets, moves, candidate

C = Counter()


def local():
    for d,z,w in product((6,8,10,12,22,100),(3,5,7,9,11,17,101),(3,5,7,9,13,19,99)):
        e = z+w
        for f,form in product(range(5),("flat","up","single")):
            if f==4 and form=="flat":
                continue
            r = 0 if form=="single" else 2
            x,y = routes(f,d,e,r,f"span/{form}/{z}")
            x = [(0,0)]+x
            y = [(0,1) if f==4 else (1,0)]+y
            assert len(x)==d+1 and len(y)==e+r+1
            assert len(set(x+y))==len(x)+len(y)
            assert all(near(i,j) for a in (x,y) for i,j in zip(a,a[1:]))
            for a,b in x[1:]+y[1:]:
                assert b>int(f==4) or (f==4 and b>=0 and a<0) or (f&2 and b==0 and a>=2)
            a,b = x[-1]
            assert all(j<=b+int(form=="up") for i,j in x+y)
            if form=="up":
                assert y[-1]==(a,b+1)
            else:
                assert y[-1]==(a+1,b)
            if form!="flat":
                assert all(i>=a for i,j in x+y if j>=b)
            if not r and f in (2,3):
                assert all(i<=a+1 for i,j in x+y if j==b)
            assert near(x[-1],y[-1])
            if form=="flat":
                assert near(y[z],y[e]) and near(y[z],y[-1])
            elif r:
                assert near(y[z],y[e]) and near(x[-1],y[e])
            else:
                assert near(y[z],y[0] if f in (2,3) else y[e])
            C["local paths"] += 1


def physical(w,ls,price,joint=None,*,short=False):
    n = len(w)+4+len(w)%2
    value,steps = schedule(ls,n,required=price-1,positioned=moves(w,short=short),joint=joint)
    walk = draw(w,steps)
    actual = inspect(w,walk)
    claimed = set()
    last = None

    def edge(i,j):
        key = min(i,j),max(i,j)
        assert key not in claimed and w[i]==w[j]=="H" and near(walk[i],walk[j])
        claimed.add(key)

    for s,x,y,t,kind,out in steps:
        if last:
            i,j = last if s==1 else last[::-1]
            if kind.startswith(("joint/","wide/")):
                label,form,gap,z,*extra = kind.split("/")
                spacing = int(extra[0]) if extra else 2
                if label=="wide":
                    C["wide vertical" if state==4 else "wide "+form] += 1
                    C["z above gap" if int(z)>spacing else "gap above z"] += 1
                assert s==1
                a,h,b,c = (x-int(gap))%n,(j-int(z))%n,(y+spacing+2)%n,(y+spacing)%n
                edge(h,b)
                edge(x,t)
                if state==4:
                    edge(a,j)
                    edge(h,c)
                    edge(x,y)
                    C["vertical joint"] += 1
                elif form=="flat":
                    edge(h,c)
                    edge(a,y)
                    edge(a,t)
                    C["flat joint"] += 1
                else:
                    edge(a,b)
                    edge(a,c)
                    edge(x,y)
                    C["rising joint"] += 1
            elif kind.startswith("span/"):
                _,form,z = kind.split("/")
                h = (j-s*int(z))%n
                if short and (s*(x-i))%n==4:
                    C["four "+form] += 1
                C[form+" moves"] += 1
                C["offset above three"] += int(z)>3
                if form=="flat":
                    edge(h,y)
                    edge(h,t)
                elif form=="up":
                    edge(x,y)
                    edge(h,y)
                else:
                    edge(h,j if mask(state,s) in (2,3) else y)
            elif kind.startswith("three/"):
                h = (j-3*s)%n
                edge(h,y)
                if kind=="three/flat":
                    edge(h,t)
                elif mask(state,s)==4:
                    edge(h,j)
                else:
                    edge(x,y)
            elif kind in ("right","share"):
                edge(x,j)
            elif kind=="left":
                edge(i,y)
            elif kind=="square":
                edge(i,x)
                edge(j,y)
        if kind.startswith(("span/","three/")):
            edge(x,t)
        elif not kind.startswith(("joint/","wide/")):
            edge(j if kind=="side" else x,y)
            if y!=t:
                edge(x,t)
        last = (x,t) if s==1 else (t,x)
        state = mask(out,s)
    cost = int((ls[0][0][0]-ls[0][1][0])%n==1)+int((ls[-1][1][-1]-ls[-1][0][-1])%n==1)
    assert len(claimed)==value
    assert actual>=sum(j-i>1 for i,j in claimed)>=value-cost


def numbers(w):
    h = [i for i,c in enumerate(w) if c=="H"]
    H = set(h)
    isolated = {i for i in h if i-1 not in H and i+1 not in H}
    k = next(i for i,v in enumerate(h) if (v-h[i-1])%2)
    counts = [[],[]]
    for p,g in groupby(h[k:]+h[:k],lambda i:i%2):
        j = len(isolated.intersection(g))
        if j:
            counts[p].append(j)
    def row(p):
        sites = [i for i in h if i%2==p]
        centers = []
        for i in sites:
            if not centers or i-centers[-1]>2:
                centers.append(i)
        F = sum(j-i==4 for i,j in zip(sites,sites[1:]))
        return len(sites),len(centers),F,counts[p]
    return row(0),row(1)


def check(w,full=False):
    if any("H" not in w[i::2] for i in (0,1)):
        return
    C["words"] += 1
    n = len(w)+4+len(w)%2
    for s in (-1,1):
        tab = offsets(w,s)
        for i in range(n):
            z = next((t for t in range(3,n+1,2) if (i-s*t)%n<len(w) and w[(i-s*t)%n]=="H"),n+1)
            assert tab[i]==z
    loc = offsets(w,1)
    num = numbers(w)
    for side in (0,1):
        N,a,F,P = num[side]
        L,b,_,Q = num[1-side]
        x,k,p,q = N-a,2*b-L,len(P),len(Q)
        u = sum(w[i:i+2]=="HH" for i in range(len(w)))
        A = max(0,N-2*x-F-2*q)
        B = max(0,N-3*x-2*F-3*q)
        G = max(0,p-k)*A+min(p,k)*B
        lb = G-(a+b)*(2+int(u>0))
        total = current = earlier = 0
        new = plans(w,side)
        for record,old,orig in zip(new,prior(w,side),base(w,side),strict=True):
            v,price,ls = record
            assert ls==old[2]==orig[2] and price>=old[1]>=orig[1]
            entries = list(bonuses(w,n,side,ls,loc))
            assert len(entries)==price-orig[1]
            total += len(entries)
            for i,kind in entries:
                C[kind+" marks"] += 1
                if kind!="three":
                    C["X double"] += len(ls[i][0])==2
            current,earlier = max(current,v),max(earlier,old[0])
            C["lists"] += 1
            if price>old[1] and (full or C["lists"]%29==0):
                physical(w,ls,price)
        C["best improved"] += current>earlier
        C["nontrivial product"] += lb>0
        Z = sum(min(i,j) for i in P for j in Q)
        assert total>=lb,(w,side,total,lb)
        assert (2*max(2,current)+1)*(a+b)>=N*L+2*a*b-2*u+2*p*q+2*Z+max(0,lb)

def boundary():
    # No HPPH transitions. The X clusters include sparse short pairs,
    # and the Y clusters alternate between even and odd lengths.
    for m,extra,hh,F in product((300,420),(0,1),(False,True),(0,14)):
        c = 10 if hh else 5
        r = m//5+F//7+c
        assert r<m/4+2*hh
        blocks = []
        fours = 0
        for i in range(r):
            if i:
                blocks.append("" if hh and i==1 else "PPPP")
            def size(n):
                return (i+1)*n//r-i*n//r
            blocks.append("H")
            for j in range(size(m+extra)-1):
                if j==1 and i%3==0:
                    blocks.append("PH")
                elif fours<F:
                    blocks.append("PPPH")
                    fours += 1
                else:
                    blocks.append("PPPPPH")
            blocks.append("PPPP"+"P".join("H"*size(m)))
        w = "".join(blocks)
        if extra:
            w = w[::-1]
        n = sorted(numbers(w),key=lambda r:r[1],reverse=True)
        assert n[0][2]==F and min(len(g[3]) for g in n)==r
        assert min(g[0] for g in n)==m and ("HH" in w)==hh
        assert "HPPH" not in w
        v = inspect(w,candidate(w))
        assert 8*v>=3*(2*m+1+extra)
        C["boundary"] += 1
        print("boundary",m,extra,hh,F,r,v,flush=True)


if __name__=="__main__":
    local()
    for length in range(2,13):
        for bits in product("HP",repeat=length):
            check("".join(bits),True)
    rng = Random(114)
    for i in range(275):
        w = "H"+"".join("P"*rng.choice((0,1,1,1,3,4,5,5,6,7,9,22))+"H"
                        for _ in range(rng.randrange(10,40)))
        check(w,i<30)
    for k in range(4,22):
        w = ("HPPPPPHPPPPPHPPPPPHPPPPHPHPHPPPP"*k)[:-4]
        check(w)
    print(C,stats,flush=True)
    for key in ("single marks","long marks","X double","nontrivial product",
                "single moves","up moves","flat moves","offset above three"):
        assert C[key]>0,key
    boundary()
    print(C,stats)
