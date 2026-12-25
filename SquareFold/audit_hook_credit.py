"""Check S74 against literal arc pairs, sheet coordinates and the solver."""

from collections import Counter
from itertools import product
from random import Random

from boundary_marks import cut_bounds
from check_tiles import check
from check_joined import recount
from hook_credit import draw, detours
from marked import plan
from sparse import realize, ceiling


def geometry(c):
    for d,e in product(range(4,22,2),repeat=2):
        for a,b in product([0]+list(range(3,d-2,2)),[0]+list(range(3,e-2,2))):
            h = int(bool(a))+2*int(bool(b))
            if not h:
                continue
            for f in range(4):
                for g,value,code in detours(h,f):
                    z = draw(d,e,code,a,b)
                    check(z,f)
                    assert len(z.left)==d and len(z.right)==e and z.free==g
                    pay = 0
                    for arm,start,i in ((z.left,(0,0),a),(z.right,(1,0),b)):
                        if i:
                            x,y = arm[i-1]
                            pay += sum(abs(x-r)+abs(y-s)==1 for r,s in (start,arm[-1]))
                    if h==3:
                        x,y = z.left[a-1]
                        r,s = z.right[b-1]
                        pay += abs(x-r)+abs(y-s)==1
                    assert pay>=value
                    c["paths"] += 1


def describe(circle,group,s,cap):
    n = len(circle)
    info = {}
    for i,j in zip(group,group[1:]+group[:1]):
        arc = [circle[(i+s*t)%n] for t in range(1,s*(j-i)%n or n)]
        short = len(arc)==1
        mark = 0 if short else int(arc[0]=="H")+int(arc[-1]=="H")
        hook = "H" in arc[2:-2:2]
        info[i] = short,mark,hook,short and arc[0]=="H"
    z = 0
    flow = {}
    for i in group*5:
        short = info[i][0]
        flow[i] = z==cap and not short
        z = max(0,min(cap,z+1-2*short))
    return {i:(*q,flow[i]) for i,q in info.items()}


def raw(a,b,cap):
    s,p,h,t,x = a
    u,q,k,v,y = b
    price = p+q+int(t and v)
    if cap!=1 and {p,q}=={0,2} and not (s or u):
        price -= 1
    if h and k:
        price = 5
    elif not (s or u) and (h or k):
        price = max(1,price)
    return price-((x or y) if cap==1 else (x!=y))


def examine(w,c):
    hs = [i for i,z in enumerate(w) if z=="H"]
    x,y = sorted(([i for i in hs if i%2==p] for p in (0,1)),
                 key=len,reverse=True)
    y.reverse()
    a,m,h = len(x),len(y),len(hs)
    if not m:
        return
    circle = w+"P"*(2+len(w)%2)
    old = cut_bounds(w)
    new = cut_bounds(w,hooks=True)
    val,z,moves = plan(w,hooks=True)
    previous = plan(w)[0]
    assert val>=previous
    if z:
        edges = recount(w,realize(len(w),z,moves))
        assert len(edges)>=val
    hook_moves = sum(s.kind=="hook" for s in moves)
    c["hook moves"] += hook_moves
    c["improved optimizer"] += val>previous
    c["walks"] += 1
    c["better bounds"] += max(o[3] for o in new)>max(o[3] for o in old)
    goal = (3*ceiling(w)+7)//8
    c["extra passes"] += max(o[3] for o in new)>=goal>max(o[3] for o in old)
    for cap in (1,2,0):
        left,right = describe(circle,x,1,cap),describe(circle,y,-1,cap)
        total = sum(raw(i,j,cap) for i in left.values() for j in right.values())
        missing = use = score = 0
        for shift in range(h):
            a0 = hs[shift:]+hs[:shift]
            pairs = list(zip((i for i in a0[:m] if i in left),
                             (k for k in reversed(a0[m:]) if k in right)))
            if not pairs:
                continue
            use += 1
            cost = [raw(left[i],right[k],cap) for i,k in pairs]
            missing += cost[-1]
            price = 3*len(cost)-1-2*sum(abs(i-k)==1 for i,k in pairs)+sum(cost[:-1])
            assert price<=2*val,(w,price,val,cap,pairs)
            score += price
            c["cut checks"] += 1
        if cap:
            assert old[cap-1][3]<=new[cap-1][3]
        assert new[cap-1][3]<=val
        assert new[cap-1]==(total,missing,use,(score+2*h-1)//(2*h))
        if cap==0 and m>=2:
            l,r = (sum(not z[0] for z in left.values()),sum(z[2] for z in left.values()))
            k,s = (sum(not z[0] for z in right.values()),sum(z[2] for z in right.values()))
            t = min(r,s)
            u = sum(w[i:i+2]=="HH" for i in range(len(w)))
            assert u<=2*(m-t)
            # Recompute the last-rung terms without any marks.
            tail = 0
            for shift in range(h):
                arc = hs[shift:]+hs[:shift]
                end = [v for v in arc[:m] if v in left]
                if not end:
                    continue
                i = left[end[-1]]
                j = right[next(v for v in arc[m:] if v in right)]
                tail += 5 if i[2] and j[2] else int(i[2] or j[2]) if not i[0] and not j[0] else -int(i[0]!=j[0])
            assert tail<=h+8*t
            lower = 3*a*m-2*h-2*u+3*r*s+r*k+s*l-8*t-l*m-k*a+2*l*k
            assert score>=lower
            c["arbitrary bounds"] += 1
            if m>=17 and t>=3 and (4*t+m-12)**2>=5*m*m:
                assert lower>2*h*(goal-1)
                c["general density"] += 1
        if cap!=1 and "HH" not in w and m>=2:
            def data(row):
                return (sum(not s for s,p,h,t,z in row.values()),
                        sum(h for s,p,h,t,z in row.values()),
                        sum(z for s,p,h,t,z in row.values()))
            l,r,p = data(left)
            k,s,q = data(right)
            assert r==s and total==3*r*r+r*(l+k)-m*p-a*q+2*p*q
            assert missing<=8*r+l+k
            lower = 3*a*m-h+total-8*r-l-k
            assert 2*h*val>=lower
            c["run bounds"] += 1
            if cap==0 and r>=2:
                assert missing==8*r+2*(l+k)-h and use==h
                assert p==l and q==k
                value = 3*a*m+3*r*r-8*r+(r-2)*(l+k)-p*m-a*q+2*p*q
                assert score==value
                if m>=17 and 8*r+2*m-13>=0 and (8*r+2*m-13)**2>=20*m*m:
                    assert value>2*h*(goal-1)
                    c["density"] += 1


def thresholds(c):
    # Integer test of all corners without using a floating-point threshold.
    from math import isqrt
    worst = {}
    for m in range(6,50001):
        for general in (False,True):
            if m<17 and not general:
                continue
            k = 24 if general else 13
            lo = (isqrt(20*m*m)+k-2*m)//8+1
            assert (8*lo+2*m-k)**2>20*m*m>(8*lo+2*m-k-8)**2
            for a in (m,m+1,m*2,30*m):
                h = a+m
                goal = (3*(2*m+1+(a>m))+7)//8
                for r in (lo,m):
                    for x,y in product((r,a),(r,m)):
                        n = 3*a*m+3*r*r+r*(x+y)-m*x-a*y+2*x*y
                        n -= 2*h+4*(m-r)+8*r if general else 8*r+2*(x+y)
                        slack = n-2*h*(goal-1)
                        assert slack>0,(m,a,r,x,y,general)
                        if m<60 and a<=m+1 and lo==r:
                            key = general,a-m
                            worst[key] = min(worst.get(key,(10**9,0)),(slack,m))
                        c["arbitrary corner tests" if general else "corner tests"] += 1
    print("small corner minima",worst,flush=True)


def main():
    c = Counter()
    thresholds(c)
    geometry(c)
    for n in range(1,13):
        for word in product("HP",repeat=n):
            examine("".join(word),c)
    print(c,flush=True)
    rng = Random(7401)
    for _ in range(150):
        p = rng.uniform(.19,.9)
        examine("".join("H" if rng.random()<p else "P" for _ in range(rng.randrange(30,125))),c)
    for j in range(48):
        # Both colors have many singleton runs in the H list, plus
        # a large concentration of arbitrary spacings and covalent edges.
        m = rng.randrange(24,61)
        r = m//2+4
        data = [1]*(2*r)
        data[0] += m-r
        data[r//2*2+1] += m-r
        w = "H"
        for k,count in enumerate(data):
            if k:
                w += ("H" if k in (2,3,6,9) else "PPH")
            for _ in range(count-1):
                w += rng.choice(("PH","PPPH"))
        examine(w,c)
    for j in range(180):
        m = rng.randrange(17,51)
        r = rng.randrange(4,m*2//3)
        words = []
        for t in (m,m+rng.randrange(6)):
            sizes = [1]*r
            for _ in range(t-r):
                sizes[rng.randrange(r if j%2 else max(1,r//2))] += 1
            rng.shuffle(sizes)
            words.append(["H"+"".join(rng.choice(("PH","PPPH")) for _ in range(x-1))
                          for x in sizes])
        word = "PP".join(t for pair in zip(*words) for t in pair)
        examine(word,c)
    print(c)


if __name__=="__main__":
    main()
