"""S117. Reconstruct Y pairs and sources, trace the edges of physical walks."""
from itertools import product
from random import Random
from audit_coupled_marks import inspect, stats
from audit_spaced_gap import C, numbers, physical
from audit_three_gap import near
from inserts import plans as base
from reset_gap import marks, plans, candidate
from spaced_gap import offsets, routes
from wide_gap import eligible, plans as prior, joint


def local():
    for f,z,w in product(range(4),(3,5,7,11,19,101),(3,5,7,13,21,99)):
        e = z+w
        for form,r in (("single",0),("up",2)):
            x,y = routes(f,4,e,r,f"span/{form}/{z}")
            x,y = [(0,0)]+x,[(1,0)]+y
            assert len(x)==5 and len(y)==e+r+1
            assert len(set(x+y))==len(x)+len(y)
            assert all(near(i,j) for a in (x,y) for i,j in zip(a,a[1:]))
            assert all(j>0 or f&2 and i>1 and j==0 for i,j in x[1:]+y[1:])
            assert x[-1]==(0,4) and y[-1]==((0,5) if r else (1,4))
            assert all(j<=y[-1][1] and (j<4 or i>=0) for i,j in x+y)
            if r:
                assert near(x[-1],y[e]) and near(y[z],y[e])
            else:
                if f&2:
                    assert all(i<=1 for i,j in x+y if j==4)
                assert near(y[z],y[0] if f&2 else y[e])
            C["local"] += 1


def sources(w,side):
    # Pair greedily forward, then reverse the list to put singles first.
    n = len(w)+len(w)%2+4
    ys = []
    h = {i for i,c in enumerate(w) if c=="H"}
    for i in range(1-side,len(w),2):
        if i not in h:
            continue
        if ys and len(ys[-1])==1 and i-ys[-1][0]==2:
            ys[-1].append(i)
        else:
            ys.append([i])
    ys.reverse()
    isolated = [i for i in h if i%2==side and i-1 not in h and i+1 not in h]
    b = len(ys)
    D = [len(y)==2 for y in ys]
    good = [any((y[0]-i)%n<((y[0]-ys[(j+1)%b][-1])%n or n) for i in isolated)
            for j,y in enumerate(ys)]
    T = sum(good[i-2] and D[i-1] and D[i] for i in range(b)) if b>1 else 0
    U = sum(good[i-2] and good[i-1] and D[i-1] and not D[i] for i in range(b)) if b>1 else 0
    if b==1:
        T = int(D[0] and good[0])
    return sum(good),b,T,U


def check(w,full=False):
    if any("H" not in w[i::2] for i in (0,1)):
        return
    C["words"] += 1
    n = len(w)+4+len(w)%2
    loc = offsets(w,1)
    num = numbers(w)
    for side in (0,1):
        N,a,_,P = num[side]
        L,b,_,Q = num[1-side]
        x,k,p,q = N-a,2*b-L,len(P),len(Q)
        u = sum(w[i:i+2]=="HH" for i in range(len(w)))
        h,j = a+b,2+int(u>0)
        p0,b0,T,U = sources(w,side)
        assert (p0,b0)==(p,b) and T>=p-2*k and U>=p-T-k,(w,side,N,L,p,b,k,p0,b0,T,U)
        A = T*max(0,N-4*x-3*q)-h*j
        B = U*max(0,N-3*x-2*q)-T*q-h*(j+1)
        total = possible = mixed = current = earlier = 0
        rows = zip(plans(w,side),prior(w,side),base(w,side),strict=True)
        for (v,price,ls),old,orig in rows:
            assert ls==old[2]==orig[2] and price>=old[1]>=orig[1]
            actual = set(marks(ls,side,loc))
            assert price==max(old[1],orig[1]+len(actual))
            possible += sum(1 for _ in eligible(ls,side,loc))
            mixed += len(actual)
            total += price-orig[1]
            for i in actual:
                assert i>0 and i+1<len(ls) and i+1 not in actual
                r = max([t for t in range(i) if ls[t][0][0]%2!=side],default=-1)
                assert any(len(ls[t][1])==1 for t in range(r+1,i))
                assert [(len(a),len(b)) for a,b in ls[i:i+2]]==[(1,2),(1,1)]
                for t in (i,i+1):
                    a0,b0 = ls[t-1]
                    a1,b1 = ls[t]
                    assert a1[0]%2==side and (a1[0]-a0[-1])%n>=4
                    assert any((b0[-1]-z)%n<len(w) and w[(b0[-1]-z)%n]=="H"
                               for z in range(3,(b0[-1]-b1[0])%n-2,2))
                C["reversal follows"] += i+2<len(ls) and ls[i+2][0][0]%2!=side
                C["four twice"] += all((ls[t][0][0]-ls[t-1][0][-1])%n==4 for t in (i,i+1))
            current,earlier = max(current,v),max(earlier,old[0])
            C["lists"] += 1
            C["double-single marks"] += len(actual)
            C["better prices"] += price>old[1]
            if actual and (full or C["lists"]%31==0):
                # Check S117 without access to the two-match routes.
                physical(w,ls,orig[1]+len(actual),short=True)
                if price>old[1]:
                    physical(w,ls,price,joint(w),short=True)
        C["best improved"] += current>earlier
        C["positive second bound"] += B>0
        Z = sum(min(i,j) for i in P for j in Q)
        assert 2*total>=possible>=A and total>=mixed>=B,(w,side,total,possible,mixed,A,B)
        assert (4*max(2,current)+2)*h>=2*(N*L+2*a*b-2*u+2*p*q+2*Z)+max(0,A,2*B)


def boundary():
    for hh,extra in product((False,True),(0,1)):
        m = 350
        r = (18*m+76)//77+(4 if hh else 2)
        assert r in (84,86)
        lengths = [1,2]*(r//2)
        if sum(lengths)%2:
            lengths[0] = 2
        lengths[-1] += m-sum(lengths)
        pieces = []
        for i,y in enumerate(lengths):
            if i:
                pieces.append("PPPP")
            pieces.append("P".join("H"*y))
            pieces.append("" if hh and i==r-1 else "PPPP")
            pieces.append("H" if i<r-1 else "HPH"+"PPPH"*(m+extra-r-1))
        w = "".join(pieces)
        rows = numbers(w)
        assert min(v[0] for v in rows)==m and min(len(v[3]) for v in rows)==r
        assert ("HH" in w)==hh and "HPPH" not in w
        assert rows[1][1]>rows[0][1] and rows[1][2]>m//2
        if extra:
            w = w[::-1]
        v = inspect(w,candidate(w))
        assert 8*v>=3*(2*m+1+extra)
        C["boundary"] += 1
        print("boundary",m,hh,extra,r,v,flush=True)


if __name__=="__main__":
    local()
    for n in range(2,12):
        for word in product("HP",repeat=n):
            check("".join(word),True)
    rng = Random(117)
    for t in range(160):
        data = []
        for i in range(rng.randrange(4,11)):
            data.append("H"+"".join("P"*rng.choice((1,3,3,3,5))+"H"
                                     for _ in range(rng.randrange(6))))
            data.append("P"*rng.choice((0,2,4,4,8)))
            data.append("P".join("H"*rng.choice((1,1,2,2,3,4))))
            data.append("P"*rng.choice((0,2,4,4,6,10)))
        check("".join(data),t<15)
    for t in range(4,22):
        check(("HPPPHPPPHPPPHPPPPHPPPPHPPPHPPPHPPPHPPPPHPHPPPP"*t)[:-4])
    print(C,stats,flush=True)
    for key in ("reversal follows","four twice","best improved","positive second bound",
                "four up","four single"):
        assert C[key]>0,key
    boundary()
    print(C,stats)
