"""S116. Path and product audit for widely separated Y doubles."""
from itertools import product
from random import Random
from audit_spaced_gap import C, physical, numbers
from audit_coupled_marks import inspect, stats
from audit_three_gap import near
from wide_gap import routes, joint, bonuses, plans, candidate, eligible
from joint_gap import plans as previous
from spaced_gap import offsets
from inserts import plans as base


def local():
    for d,c,z,w,g in product((4,6,8,10,22,100),(4,6,8,18,92),
                           (5,7,9,17,101),(3,5,7,13,99),(4,6,8,10,16,18,98,100,102,104)):
        e = z+w
        for f,form in product(range(5),("flat","up")):
            if f==4 and form=="flat":
                continue
            x,y = routes(f,d+c,e+2+g,2,f"wide/{form}/{c}/{z}/{g}")
            x = [(0,0)]+x
            y = [(0,1) if f==4 else (1,0)]+y
            assert len(x)==d+c+1 and len(y)==e+g+5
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
            v = [(-10-t,y[t]) for t in (0,z,e,e+2,e+g+2,e+g+4)]
            assert sum(near(i,j) and t-s>1 for s,i in u+v for t,j in u+v)>=6
            assert near(y[z],y[e])
            if f==4:
                assert near(x[d],y[0]) and near(y[z],y[e+2]) and near(x[-1],y[-3])
            elif form=="up":
                assert near(x[d],y[e]) and near(x[d],y[e+2]) and near(x[-1],y[-3])
            else:
                assert near(y[z],y[e+2]) and near(x[d],y[-3]) and near(x[d],y[-1])
            C["local paths"] += 1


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
        x,k,p,q = N-a,2*b-L,len(P),len(Q)
        u = sum(w[i:i+2]=="HH" for i in range(len(w)))
        G = max(0,p-2*k)*max(0,N-4*x-3*q)
        lb = G-(a+b)*(2+int(u>0))
        total = possible = current = earlier = 0
        rows = zip(plans(w,side),previous(w,side),base(w,side),strict=True)
        for (v,price,ls),old,orig in rows:
            assert ls==old[2]==orig[2] and price>=old[1]>=orig[1]
            A = list(eligible(ls,side,loc))
            M = bonuses(w,ls,side,loc)
            assert len(M)==price-orig[1] and 2*len(M)>=len(A)
            for i in A:
                assert i in M or i+1 in M or M.get(i-1)=="wide" or M.get(i+2)=="single"
            possible += len(A)
            total += len(M)
            current,earlier = max(current,v),max(earlier,old[0])
            C["lists"] += 1
            C["wide marks"] += price-old[1]
            C["overlaps"] += sum(i+1==j for i,j in zip(A,A[1:]))
            C["mixed"] += "wide" in M.values() and len(set(M.values()))>=2
            for i,t in M.items():
                if t!="wide":
                    continue
                assert i in A and i+1 not in M and M.get(i+2)!="single"
                a0,b0 = ls[i-1]
                a1,b1 = ls[i]
                a2,b2 = ls[i+1]
                assert (a1[0]-a0[-1])%n==4 and (b1[-1]-b2[0])%n>=4
                assert 5<=loc[b0[-1]]<=(b0[-1]-b1[0])%n-3
            if price>old[1] and (full or C["lists"]%23==0):
                physical(w,ls,price,joint(w))
        C["best improved"] += current>earlier
        C["nontrivial product"] += lb>0
        Z = sum(min(i,j) for i in P for j in Q)
        assert 2*total>=possible>=lb,(w,side,total,possible,lb)
        assert (4*max(2,current)+2)*(a+b)>=2*(N*L+2*a*b-2*u+2*p*q+2*Z)+max(0,lb)


def boundary():
    for m,hh,extra in product((300,360),(False,True),(0,1)):
        s = next(i for i in range(m) if 32*i*i+i*m>=2*m*m)
        r = s+(4 if hh else 2)
        assert 4*r<m+8*hh
        data = []
        for i in range(r):
            if i:
                data.append("PPPP")
            # One X run is long. Every other one is a singleton.
            if i:
                data.append("H")
            else:
                data.append("HPH"+"PPPH"*(m+extra-r-1))
            y = 4+2*(i<m//2-2*r)
            data.append("" if hh and not i else "PPPP")
            if i%5==0:
                data.append("P".join("H"*(y-1))+"PPPH")
            else:
                data.append(("P"*(3+2*(i%4))).join(["HPH"]*(y//2)))
        w = "".join(data)
        counts = numbers(w)
        assert min(len(row[3]) for row in counts)==r
        assert min(row[0] for row in counts)==m and ("HH" in w)==hh
        assert counts[0][2]>m//2 and "HPPH" not in w
        assert counts[0][1]>counts[1][1]
        if extra:
            w = w[::-1]
        v = inspect(w,candidate(w))
        assert 8*v>=3*(2*m+1+extra)
        C["boundary"] += 1
        print("boundary",m,hh,extra,r,v,flush=True)


if __name__=="__main__":
    local()
    for length in range(2,12):
        for bits in product("HP",repeat=length):
            check("".join(bits),True)
    rng = Random(116)
    for i in range(150):
        chunks = []
        for _ in range(rng.randrange(3,9)):
            chunks.append("H"+"".join("P"*rng.choice((1,3,3,3,5))+"H"
                                      for j in range(rng.randrange(1,7))))
            chunks.append("P"*rng.choice((0,2,4,4,6,8)))
            sep = "P"*rng.choice((1,3,3,5,7,11,23))
            chunks.append(sep.join(["HPH"]*rng.randrange(1,4)))
            chunks.append("P"*rng.choice((0,2,4,4,6,12)))
        check("".join(chunks),i<12)
    for k in range(4,22):
        check(("HPPPHPPPHPPPHPPPPHPHPPPHPHPPPP"*k)[:-4])
        check(("HPPPHPPPHPPPHPPPPHPHPPPP"*k)[:-4])
    for k in range(3,10):
        check(("HPPPHPPPHPPPHPPPHPPPHPPPHPPPPHPHPPPPPPPPPHPHPPPP"*k)[:-4])
    print(C,stats,flush=True)
    for key in ("wide marks","mixed","best improved","nontrivial product",
                "wide up","wide vertical","wide flat","gap above z","z above gap","overlaps"):
        assert C[key]>0,key
    boundary()
    print(C,stats)
