"""S115. Trace all new contacts and independently count sources."""
from collections import Counter
from itertools import product, groupby
from random import Random
from audit_spaced_gap import C, physical, numbers
from audit_coupled_marks import inspect, stats
from audit_three_gap import near
from joint_gap import routes, joint, bonuses, plans, candidate
from spaced_gap import plans as previous, offsets, bonuses as older
from inserts import plans as base


def single_match():
    """Minimum new gaps from a vertical start. Even allow both horizontal orders."""
    def dist(a,b):
        return abs(a.real-b.real)+abs(a.imag-b.imag)

    def paths(p,used,n,target=None):
        if not n:
            yield ()
            return
        for q in (p+1,p-1,p+1j,p-1j):
            if q in used or q.imag<0 or (q.imag<=1 and q.real>=0):
                continue
            if target is not None and dist(q,target)>n:
                continue
            for suffix in paths(q,used|{q},n-1,target):
                yield (q,)+suffix

    hist = Counter()
    for x in paths(0,{0,1j},4):
        a = x[-1]
        for y in paths(1j,{0,1j,*x},10,a):
            b = y[-1]
            used = {0,1j,*x,*y}
            if max(p.imag for p in used)>max(a.imag,b.imag):
                continue
            if a.real==b.real:
                sign = 1 if a.imag<b.imag else -1
                if any((p.real-a.real)*sign<0 and p.imag>=min(a.imag,b.imag) for p in used):
                    continue
            v = sum(dist(i,j)==1 for i in (0,a,y[4]) for j in (1j,y[7],b))-1
            hist[v] += 1
    print("one-match gains",sorted(hist.items()))
    assert hist=={1:12,2:2}


def local():
    for d,c,z,w in product((4,6,8,10,22,100),(4,6,8,18,92),
                           (5,7,9,17,101),(3,5,7,13,99)):
        e = z+w
        for f,form in product(range(5),("flat","up")):
            if f==4 and form=="flat":
                continue
            x,y = routes(f,d+c,e+4,2,f"joint/{form}/{c}/{z}")
            x = [(0,0)]+x
            y = [(0,1) if f==4 else (1,0)]+y
            assert len(x)==d+c+1 and len(y)==e+7
            assert len(set(x+y))==len(x)+len(y)
            assert all(near(i,j) for a in (x,y) for i,j in zip(a,a[1:]))
            for i,j in x[1:]+y[1:]:
                assert j>int(f==4) or (f==4 and j>=0 and i<0)
            a,b = x[-1]
            if form=="up":
                assert y[-1]==(a,b+1)
                assert all(i>=a for i,j in x+y if j>=b)
            else:
                assert y[-1]==(a+1,b)
            assert all(j<=y[-1][1] for i,j in x+y)
            # Use the two arm lengths to remove all covalent pairs,
            # and count the entire induced graph on the nine H sites.
            u = [(t,x[t]) for t in (0,d,d+c)]
            v = [(-10-t,y[t]) for t in (0,z,e,e+2,e+4,e+6)]
            assert sum(near(i,j) and t-s>1 for s,i in u+v for t,j in u+v)>=6
            C["local paths"] += 1


def dense(w,side):
    # Read the Y sites forward. An even cluster ends before the
    # isolated X. The opening of that cluster backwards is a double.
    n = len(w)+4+len(w)%2
    h = [i for i,v in enumerate(w) if v=="H"]
    sites = [i for i in h if i%2!=side]
    H = set(h)
    isolated = [i for i in h if i%2==side and i-1 not in H and i+1 not in H]
    j = 0
    for _,data in groupby(enumerate(sites),lambda t:t[1]-2*t[0]):
        chunk = [i for k,i in data]
        j += len(chunk)
        if len(chunk)%2 or len(chunk)<4:
            continue
        a,b = chunk[-1],sites[j%len(sites)]
        if any((i-a)%n<(b-a)%n for i in isolated):
            yield len(chunk)


def check(w,full=False):
    if any("H" not in w[i::2] for i in (0,1)):
        return
    C["words"] += 1
    n = len(w)+4+len(w)%2
    loc = offsets(w,1)
    num = numbers(w)
    for side in (0,1):
        N,a,F,P = num[side]
        L,b,_,Q = num[1-side]
        x,p,q = N-a,len(P),len(Q)
        u = sum(w[i:i+2]=="HH" for i in range(len(w)))
        groups = list(dense(w,side))
        assert len(groups)<=p
        G = sum(max(0,N-3*x-(2 if v==4 else 1)*q) for v in groups)
        lb = G-(a+b)*(2+int(u>0))
        total = current = earlier = 0
        rows = zip(plans(w,side),previous(w,side),base(w,side),strict=True)
        for (v,price,ls),old,orig in rows:
            assert ls==old[2]==orig[2] and price>=old[1]>=orig[1]
            added = set(bonuses(ls,side,loc))
            prior = dict(older(w,n,side,ls,loc))
            for i in added:
                assert i not in prior and i+1 not in prior and i+1 not in added
            assert len(added)==price-old[1]
            C["joint marks"] += len(added)
            C["mixed lists"] += int(bool(added and prior))
            total += price-orig[1]
            current,earlier = max(current,v),max(earlier,old[0])
            C["lists"] += 1
            if added and (full or C["lists"]%23==0):
                physical(w,ls,price,joint(w))
        C["best improved"] += current>earlier
        C["nontrivial product"] += lb>0
        Z = sum(min(i,j) for i in P for j in Q)
        assert total>=lb,(w,side,total,lb)
        assert (2*max(2,current)+1)*(a+b)>=N*L+2*a*b-2*u+2*p*q+2*Z+max(0,lb)


def boundary():
    # Make all but one X run a singleton so the residual Z is tight.
    for m,extra,hh,back,six in product((240,300),(0,1),(False,True),(False,True),(False,True)):
        s = next(i for i in range(m) if 48*i*i>=4*i*m+m*m)
        if six:
            s = next(i for i in range(m) if 32*i*i>=m*m)
        r = s+(10 if hh else 6)
        assert 4*r<m+8*hh and 4*r<=m<=6*r
        chunks = []
        for i in range(r):
            if i:
                chunks.append("" if hh and i==1 else "PPPP")
            if six:
                y = 2+2*(i<m//6)+2*(i<m//10)
                if not i:
                    y += m-2*(r+m//6+m//10)
            else:
                y = 4+2*(i<m//2-2*r)
            chunks.append("P".join("H"*y))
            chunks.append("PPPP")
            chunks.append("PPP".join(["H"]*(1+(m+extra-r)*(i==0))))
        w = "".join(chunks)
        rows = numbers(w)
        assert min(len(row[3]) for row in rows)==r
        lengths = list(dense(w,1))
        assert len(lengths)==(m//6 if six else r)
        if six:
            assert sum(l>=6 for l in lengths)==m//10
        assert rows[1][2]==m+extra-r
        assert "HPPH" not in w and ("HH" in w)==hh
        if back:
            w = w[::-1]
        v = inspect(w,candidate(w))
        assert 8*v>=3*(2*m+1+extra)
        C["boundary"] += 1
        print("boundary",m,extra,hh,back,six,r,v,flush=True)


if __name__=="__main__":
    single_match()
    local()
    for length in range(2,12):
        for bits in product("HP",repeat=length):
            check("".join(bits),True)
    rng = Random(115)
    for i in range(160):
        chunks = []
        for _ in range(rng.randrange(3,9)):
            chunks.append("H"+"".join("P"*rng.choice((1,3,3,3,5))+"H"
                                      for j in range(rng.randrange(2,6))))
            chunks.append("P"*rng.choice((0,2,4,4,6,8)))
            chunks.append("P".join("H"*rng.choice((2,3,4,4,5,6,8))))
            chunks.append("P"*rng.choice((0,2,4,4,6,12)))
        check("".join(chunks),i<10)
    for k in range(4,22):
        check(("HPPPHPPPHPPPHPPPPHPHPHPHPPPP"*k)[:-4])
    print(C,stats,flush=True)
    for key in ("joint marks","mixed lists","best improved","nontrivial product",
                "rising joint","vertical joint","flat joint"):
        assert C[key]>0,key
    boundary()
    print(C,stats)
