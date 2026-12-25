"""S90. Test the two saved rank credits, cyclic cuts, end losses and actual contacts."""
from collections import Counter
from itertools import product
from random import Random
import flag_pairs as fp
from audit_coupled_marks import inspect, stats
from audit_restore import grouping, replay

counts = Counter()


def run_pair_tests(limit):
    # Any singleton or double at every rank. Flags are arbitrary at both ends.
    runs = [(seq,flag) for i in range(1,limit+1) for seq in product((1,2),repeat=i)
            for flag in (False,True)]
    for V,f in runs:
        for U,g in runs:
            rebate = loss = recovery = 0
            v,u = len(V),len(U)
            for priority in (0,1):
                for i,x in enumerate(V,1):
                    for j,y in enumerate(U,1):
                        # Against a baseline deduction of four, this is the
                        # saving on the partner discarded at the smaller rank.
                        rebate += (x if i<j or i==j and not priority else y)==1
                if f:
                    for j,y in enumerate(U,1):
                        loss += y==1 and (j-1<v or j-1==v and priority==1)
                if g:
                    for i,x in enumerate(V,1):
                        loss += x==1 and (i-1<u or i-1==u and priority==0)
                supply_V = v<u or v==u and not priority
                recovery += int(f if supply_V else g)*(1+int(g if supply_V else f))
            reserve = (V.count(1)-int(f and V[-1]==1))*(U.count(1)-int(g and U[-1]==1))+int(f and g)
            assert rebate+recovery>=loss+2*reserve,(V,U,f,g)
            counts["run pairs"] += 1
            counts["need recovery"] += rebate<loss


def checked(x,y,sign):
    base = replay(x,y,sign)
    row = fp.row(x,y,sign)
    j = next(i for i,s in enumerate(row) if s[:3]==base[0][:3])
    for i,(u,v,r,_) in enumerate(base):
        c,other,_,_ = base[(i+1)%len(base)]
        assert row[(i+j)%len(row)]==(u,v,r,bool(v and not other and c[-1]==v[-1]+sign))
    return row


def order(plan):
    seq = [i for x,y in plan for i in x]+[i for x,y in reversed(plan) for i in reversed(y)]
    if seq:
        assert len(set(seq))==len(seq)
        assert sum(i>j for i,j in zip(seq,seq[1:]+seq[:1]))==1


def directed(w,n,p,part,show):
    val,h,plan = fp.ends(part,n)
    order(plan)
    for i,(x,y,paid) in enumerate(part[:len(plan)]):
        left = x[0]%2==p
        a,b = (x,y) if left else (y,x)
        assert (x[0]-y[0])%2==1
        assert len(x)==1 or x[1]-x[0]==2
        assert len(y)==1 or y[0]-y[1]==2
        assert len(a)<=len(b) and paid<=1+len(a)+len(b)
        if not i:
            continue
        l,r = plan[i-1]
        d,e = (x[0]-l[-1])%n,(r[-1]-y[0])%n
        if not left:
            d,e = e,d
        if d%2:
            assert e%2 and e>=3
            if len(b)==1:
                assert paid<=(2 if d==1 else 1 if e==3 else 3)
        else:
            assert d>=6-2*len(a) and e>=6-2*len(b)
    if show and plan:
        assert inspect(w,fp.fold(w,h,plan))>=val
    counts["overlaps"] += len(plan)<len(part)
    return val,sum(t for _,_,t in part)-h+2*fp.costs(plan,n)


def symmetric(w,x,y,row,n,u,draw):
    X,Y = fp.flags(row)
    assert len(X)==len(Y)==sum(t[3] for t in row)
    assert X<={s[0] for s in grouping(x)}
    assert Y<={s[0] for s in grouping(y[::-1])}
    assert all(z+2 not in y and z+1 in x for z in Y)
    total = gain = 0
    seen = set()
    for val,h,plan in fp.symmetric(x,y,row,n):
        order(plan)
        price = 0
        for i,(s,t) in enumerate(plan):
            assert (s,t) not in seen
            seen.add((s,t))
            price += 2+len(s)*len(t)
            if i and s[0] in X and t[0] in Y:
                l,r = plan[i-1]
                assert s[-1]-1 in y and t[0]+1 in x
                assert (r[-1]-t[0])%n>=4
                assert len(s)==2 or (s[0]-l[-1])%n>=4
                price += 1
                gain += 1
        assert h==price
        total += val
        counts["cuts"] += 1
        if draw:
            assert inspect(w,fp.marked_fold(w,h,plan))>=val
    a,b = len(row),sum(bool(v) for _,v,_,_ in row)
    assert gain>=len(X)*max(len(X)-3,0)
    assert 2*total>=len(x)*len(y)+2*a*b-a-b-2*u+gain
    counts["marked gains"] += gain


def check(w,x,y,draw):
    a,b = len(grouping(x)),len(grouping(y))
    if a<b or not b:
        return
    counts["selections"] += 1
    n = len(w)+4+len(w)%2
    u = sum(abs(i-j)==1 for i in x for j in y)
    d,k = len(x)-a,2*b-len(y)
    basic = 2*a*(len(y)+2*b)-4*b*b
    if a==b:
        best = 0
        for val,h,plan in fp.directed(x,y,[],[],n):
            order(plan)
            if draw:
                assert inspect(w,fp.fold(w,h,plan))>=val
            best = max(best,val)
        assert 4*a*best>=basic+max(0,d-k)**2+k*k-4*u-2*d-2*a
        return
    A,B = [checked(x,y,sign) for sign in (1,-1)]
    f,g = [sum(t[3] for t in row) for row in (A,B)]
    assert max(f,g)<=min(a-b,b)
    r = min(d,b)-k
    extra = max(0,r-f)*max(0,r-g)+max(0,k-f)*max(0,k-g)+f*g
    best = lost = raw = 0
    for tie in (0,1):
        for shift in range(a):
            pairs = fp.alignment(A,B,shift,tie)
            common = sum(u[2]+v[2]>0 for u,v in zip(A,B[shift:]+B[:shift]))
            counts["alignments"] += 1
            counts["insertions"] += len(pairs)-common
            counts["restored"] += sum(wt==5 for l,r,wt in pairs)
            raw += sum(wt for l,r,wt in pairs)
            for part in fp.split(pairs,n):
                val,cost = directed(w,n,x[0]%2,part,draw)
                best = max(best,val)
                lost += cost
    assert raw>=2*(basic+extra) and lost<=2*(4*u+2*d)
    assert 4*a*best>=basic+extra-4*u-2*d-2*a
    symmetric(w,x,y,A,n,u,draw)
    def rev(z):
        return tuple(len(w)-1-i for i in z)
    back = [(rev(s),rev(t),r,h) for s,t,r,h in B]
    symmetric(w[::-1],list(rev(x[::-1])),list(rev(y[::-1])),back,n,u,draw)


def boundaries():
    for m in [17,18,255,256,511,512,513]:
        M = fp.threshold(m)
        w = "HH"*m+"HP"*(M-m)
        assert 4*inspect(w,fp.candidate(w))>=3*(m+1)
    for m in (512,513):
        for e in (0,1):
            w = "HPPP"*m+"PH"*(m+e)
            assert 500*inspect(w,fp.candidate(w))>=173*(2*m+e+1)-1050


def main():
    run_pair_tests(7)
    for size in range(4,12):
        for letters in product("HP",repeat=size):
            w = ''.join(letters)
            x,y = [[i for i in range(j,size,2) if w[i]=="H"] for j in (0,1)]
            check(w,x,y,True)
            check(w,y,x,True)
    rng = Random(9019)
    for t in range(400):
        n = rng.randrange(10,131)
        w = ''.join(rng.choice("HHHHP") for _ in range(n))
        x,y = [[i for i in range(j,n,2) if w[i]=="H" and rng.random()<.88] for j in (0,1)]
        check(w,x,y,t%71==0)
        check(w,y,x,t%71==0)
        inspect(w,fp.candidate(w))
    for s in ("HHHHHP","HHPHHHHPP","HHHPPPHH","HPHHHHHHPP","HHPPHHHHHPPHPH"):
        w = s*15
        x,y = [[i for i in range(j,len(w),2) if w[i]=="H"] for j in (0,1)]
        check(w,x,y,False)
        check(w,y,x,False)
        inspect(w,fp.candidate(w))
    print(counts)
    print(stats)
    boundaries()
    print("11 boundary examples passed")


if __name__=="__main__":
    main()
