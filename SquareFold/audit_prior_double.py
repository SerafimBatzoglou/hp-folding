"""S93. Recompute payments from physical positions and check both product comparisons."""
from collections import Counter
from itertools import product
from random import Random
from audit_coupled_marks import inspect,stats
from audit_flag_pairs import checked,order
from audit_restore import grouping
from prior_double import alignment,split,ends,fold
from matched_edges import candidate,plans as symmetric

counts = Counter()


def part_cost(w,n,p,part,physical):
    val,h,plan = ends(part,n)
    order(plan)
    prior = left = False
    for i,(x,y,paid) in enumerate(part[:len(plan)]):
        same = left==(x[0]%2==p)
        left = x[0]%2==p
        a,b = (x,y) if left else (y,x)
        assert (x[0]-y[0])%2==1
        assert len(x)==1 or x[1]-x[0]==2
        assert len(y)==1 or y[0]-y[1]==2
        if not i:
            assert paid<=2+len(a)*len(b)
        else:
            l,r = plan[i-1]
            d,e = (x[0]-l[-1])%n,(r[-1]-y[0])%n
            if not left:
                d,e = e,d
            if same:
                assert d%2==e%2==0 and d>=6-2*len(a) and e>=6-2*len(b)
                assert not (len(a)>len(b) and not prior)
                assert paid<=2+len(a)*len(b)-int(len(a)==len(b)==2 and not prior)
            else:
                assert d%2==e%2==1 and e>=3
                if len(b)==1:
                    assert len(a)==1 and paid<=(2 if d==1 else 1 if e==3 else 3)
                else:
                    assert paid<=3+len(a)
        if paid==6 or len(a)>len(b):
            counts["full double" if paid==6 else "double against one"] += 1
            if i:
                assert prior and same
        prior = len(b)==2
    if physical and plan:
        assert inspect(w,fold(w,h,plan))>=val
    counts["lists"] += 1
    return val,sum(t for _,_,t in part)-h+2*(h//2-val)


def check(w,x,y,physical=False):
    a,b = len(grouping(x)),len(grouping(y))
    if not a>b>0:
        return
    X,Y,k = len(x)-a,len(y)-b,2*b-len(y)
    u = sum(abs(i-j)==1 for i in x for j in y)
    n = len(w)+4+len(w)%2
    rows = [checked(x,y,step) for step in (1,-1)]
    count = []
    gains = []
    direct = []
    for index,A in enumerate(rows):
        flag = [A[(i+1)%a][0] for i,z in enumerate(A) if z[3]]
        f = len(flag)
        count.append(f)
        t = sum(len(g)==1 for g in flag)
        regular = [i for i,z in enumerate(A) if len(z[0])==2 and z[2]>=2]
        early = sum(len(g)==2 and r<=1 and (r or not A[i-1][3])
                    for i,(g,_,r,_) in enumerate(A))
        assert early+len(regular)>=X-f
        scores = [int(len(A[i][1])==2)+int(len(A[i-1][1])==2) for i in regular]
        assert sum(scores)>=2*(len(regular)-k)
        direct.append((early,scores))
        h,j = (x,y) if not index else ([len(w)-1-i for i in reversed(x)],
                                        [len(w)-1-i for i in reversed(y)])
        q = sum(i+1 in j for i in h)
        assert q>=f-t
        rewards = cuts = 0
        for v,c,pairs in symmetric(h,j,n):
            cuts += v
            rewards += c-sum(2+len(g)*len(l) for g,l in pairs)
        assert 2*cuts>=len(x)*len(y)+2*a*b-a-b-2*u+rewards
        assert rewards>=f*min(2*f,X+2*t)-8*f
        gains.append(rewards)
        counts["flags"] += f
    for f in count:
        assert 16*(sum(gains)+11*f)>=max(23*f*f,min(32*f*f,16*X*f+7*f*f))
    raw = paid = lost = best = 0
    for tie in (0,1):
        for shift in range(a):
            pairs = alignment(*rows,shift,tie)
            raw += sum(c for _,_,c in pairs)
            for g,h,c in pairs:
                s,j = (g,h) if g[0]%2==x[0]%2 else (h,g)
                if len(s)==2:
                    paid += c-2-len(j)
            for part in split(pairs,n):
                val,cost = part_cost(w,n,x[0]%2,part,physical)
                best = max(best,val)
                lost += cost
            counts["shifts with priority"] += 1
    (l,S),(r,T) = direct
    assert paid>=Y*(l+r)+sum(S)*sum(T)
    f,g = count
    p,q = max(0,X-k-f),max(0,X-k-g)
    delta = min(4*p*q,Y*p,Y*q)
    assert paid>=delta
    bound = 2*a*(len(y)+2*b)-4*b*b+max(0,k-f)*max(0,k-g)+f*g
    assert raw>=2*bound+paid and lost<=2*(4*u+2*X)
    assert 8*a*best>=2*(bound-4*u-2*X-2*a)+delta
    counts["ordered selections"] += 1


def compare_certificates():
    # Test every coefficient as a polynomial on a grid of eight distinct values
    # in each variable. Include a second homogenization scale.
    from check_prior_counts import values,LIMIT
    from replay_prior_counts import evaluate
    tasks = 0
    for M in (100000*9*2**22,100000*9*2**33):
        for mode,branch,hi in product(range(4),(False,True),range(3)):
            for i,j in product(range(8),range(1,9)):
                k,z = i*M//16,j*M//(8*LIMIT[mode])
                A,B,*direct = values(M,k,z,mode,branch,hi)
                a,d,v,p,n,s,t,joint,g,b = evaluate(M,k,z,mode,branch,hi)
                assert a==A and d==M*B
                replay = (v,(p-n)//2,(s-t)//2,(p+n)//2,joint-p-s,g,-b)
                # Both clear positive factors by different normalizations.
                assert direct[-2]>0 and g>0 and len(direct)==len(replay)
                assert all(h*g==r*direct[-2] for h,r in zip(direct,replay))
                tasks += 1
    print(tasks,"coefficient comparisons")


def main():
    compare_certificates()
    for size in range(4,12):
        for letters in product("HP",repeat=size):
            w = ''.join(letters)
            x,y = [[i for i in range(j,size,2) if w[i]=="H"] for j in (0,1)]
            check(w,x,y,True)
            check(w,y,x,True)
    rng = Random(9301)
    for t in range(500):
        n = rng.randrange(12,150)
        w = ''.join(rng.choice("HHHPP" if t%2 else "HHHHHP") for _ in range(n))
        x,y = [[i for i in range(j,n,2) if w[i]=="H" and rng.random()<.91] for j in (0,1)]
        check(w,x,y,t%59==0)
        check(w,y,x,t%59==0)
    for s in ("HHHHHP","HHPHHHHPP","HHHPPPHH","HPHHHHHHPP","HHPPHHHHHPPHPH",
              "HPPPHHHPPPHHHPPPHH","HPPPHPPPHPPPHHHPHHHHPH"):
        w = s*18
        x,y = [[i for i in range(j,len(w),2) if w[i]=="H"] for j in (0,1)]
        check(w,x,y)
        check(w,y,x)
    print(counts)
    for m in (287,288,511,512,513):
        for n in (m,m+1,(1223*m+999)//1000+9):
            w = "HPPP"*(2*n//3)+"HP"*(n-2*n//3)+"PH"*m
            v = inspect(w,candidate(w))
            if m>=512 and n>m+1:
                assert 4*v>=3*(m+1)
            else:
                assert 100000*v>=34622*(2*m+1+(n>m))-122500
    print("15 boundary walks included",stats)


if __name__=="__main__":
    main()
