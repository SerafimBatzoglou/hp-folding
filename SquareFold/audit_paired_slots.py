"""S97. Recover the token order, compare directed and symmetric bounds, draw folds."""
from itertools import product
from collections import Counter
from random import Random
from audit_coupled_marks import inspect,stats
from audit_flag_pairs import order
from audit_restore import grouping
from audit_matched_edges import classify
from matched_edges import bonus
from three_sponsors import prepare,build
from paired_slots import align,trim,split,ends
from switch_ends import fold

counts = Counter()


def check_groups(tokens,active,data):
    slots,sets = data
    assert sorted(active)==sorted(g for s in sets for g in s)
    rank = {v:r for v,y,r in slots}
    opened = {g[0] for g in sets}
    for h,i,j in sets:
        assert rank[h,1]>=max(rank[x,0] for x in (i,j))
    tape = []
    for x,y in tokens:
        if x:
            tape.append((x,0))
            if x in opened:
                tape.append((x,1))
        else:
            tape.append(y)
    p = tape.index(slots[0][0])
    tape = tape[p:]+tape[:p]
    cur = 0
    a,b = [],[]
    for v,y,r in slots:
        if r<=1:
            assert not a and not b
        while not a or y and not b:
            item = tape[cur]
            cur += 1
            (a if item in rank else b).append(item)
            assert len(a)>=len(b)
        assert a.pop(0)==v
        if y:
            assert b.pop(0)==y
        else:
            assert not a and not b
    assert not a and not b and cur==len(tape)
    counts["rows"] += 1
    counts["splits"] += len(opened)


def check_list(w,n,p,part,draw):
    feed = trim(part)
    val,h,plan = ends(feed,n)
    order(plan)
    prior = False
    for i,(x,y,price) in enumerate(feed[:len(plan)]):
        left = x[0]%2==p
        a,b = (x,y) if left else (y,x)
        assert (x[0]-y[0])%2 and len(a) in (1,2) and len(b) in (1,2,4)
        sign = 1 if left else -1
        assert len(a)==1 or a[1]-a[0]==2*sign
        gaps = [sign*(u-v)%n for u,v in zip(b,b[1:])]
        assert all(g>=2 and g%2==0 for g in gaps)
        many = len(b)==4 or len(b)==2 and gaps[0]>2
        if many:
            assert i and len(a)==2 and price==2+len(b)
            if len(b)==4:
                assert gaps[0]==gaps[-1]==2
            counts["two doubles" if len(b)==4 else "two singles"] += 1
        cap = 3+(len(b)-1)*len(a)
        if i:
            l,r = plan[i-1]
            d,e = (x[0]-l[-1])%n,(r[-1]-y[0])%n
            if not left:
                d,e = e,d
            if d%2:
                assert e%2 and e>=3
                if len(b)==1 and e==3:
                    assert prior
                    counts["tight switches"] += 1
                cap -= int(d==len(a)==len(b)==1)
            else:
                assert e%2==0 and d>=6-2*len(a)
                assert e>=(4 if len(b)==1 or many and len(b)==2 else 2)
        else:
            assert not many
            if len(a)==2:
                cap += 1
        assert price<=cap
        prior = len(a)==2 and not many and price<=1+2*len(b)
    if draw and plan:
        assert inspect(w,fold(w,h,plan))>=val
    counts["lists"] += 1
    return val,sum(t for _,_,t in part)-h+2*(h//2-val)


def check(w,x,y,draw):
    a,b = len(grouping(x)),len(grouping(y))
    if not a>b>0:
        return
    visits = prepare(x,y,3)
    t = len(visits[0][1])
    X,L = len(x)-a,len(y)
    k,Y = 2*b-L,L-b
    A = a+t
    n = len(w)+4+len(w)%2
    u = sum(abs(i-j)==1 for i in x for j in y)
    B = gamma = gross = 0
    qlist = []
    for d,data in zip((1,-1),visits):
        S,T = grouping(x[::d]),grouping(y[::d])
        tokens = sorted([(g,()) for g in S]+[((),g) for g in T],
                        key=lambda v:d*(v[0] or v[1])[-1])
        free = [g for g in S if len(g)==2 and all(abs(p-g[-1])!=1 for p in y)]
        check_groups(tokens,free[:3*t],data)
        gamma = max(gamma,X-len(free))
        bad = sum(g[-1]-d in y and g[-1]+d not in y for g in S)
        B += bad
        marks = {i for i in x if i-d in y}
        qlist.append(len(marks))
        l = classify(S,marks,d)
        r = classify(grouping(y[::-d]),{i-d for i in marks},-d)
        bonus_sum = sum(bonus(i,j) for i in l.values() for j in r.values())
        assert bonus_sum>=bad*min(2*bad,X)
        gross += bonus_sum
    assert B<=sum(qlist)==u and gamma<=max(qlist)
    assert X-gamma>=3*t>X-gamma-3
    assert gross>=min(Y,gamma)**2
    rows = [row for row,_ in visits]
    assert all(len(row)==A for row in rows)
    for tie in (0,1):
        total = lost = best = 0
        for shift in range(A):
            matches = align(*rows,shift,tie,set(y))
            total += sum(c for i,j,c in matches)
            for part in split(matches,n):
                val,cost = check_list(w,n,x[0]%2,part,draw)
                best = max(best,val)
                lost += cost
            counts["shifts"] += 1
        bound = 2*A*(L+2*b)-4*b*b+k*k-(4*t+B)*k
        assert total>=bound and lost<=8*u+2*A
        assert 4*A*best>=bound-4*A-8*u
    counts["selections"] += 1
    counts["expanded selections"] += bool(t)


def examples():
    from three_sponsors import plans as old
    from paired_slots import plans
    from matched_edges import candidate
    rng = Random(961981)
    wins = 0
    for sequence in range(350):
        w = ""
        for _ in range(rng.randrange(24,56)):
            typ = rng.randrange(7)
            if len(w)%2!=int(typ>3):
                w += "P"
            w += ("HPH" if typ>=2 else "H")+rng.choice(["PPP"]*4+[""])
        x,y = sorted(([i for i in range(p,len(w),2) if w[i]=="H"] for p in (0,1)),
                     key=lambda h:-len(grouping(h)))
        if len(grouping(x))<=len(grouping(y)) or "HH" not in w or not prepare(x,y,3)[0][1]:
            continue
        n = len(w)+4+len(w)%2
        if sequence<80:
            check(w,x,y,sequence%5==0)
        previous = max(v for v,h,p in old(x,y,n))
        v,h,p = max(plans(x,y,n),key=lambda q:q[0])
        if v>previous:
            assert inspect(w,fold(w,h,p))>=v
            wins += 1
    print("strict improvements over S96 directed score",wins)
    assert wins
    rng = Random(96001)
    for m in [768,1024]:
        n = 10*m
        x = sorted(rng.sample(range(0,n,2),m))
        y = []
        while len(y)<m:
            z = rng.randrange(1,n-2,2)
            if z not in y and z+2 not in y:
                y.extend([z,z+2])
        y.sort()
        sites = set(x+y)
        w = "".join("H" if i in sites else "P" for i in range(n))
        v = inspect(w,candidate(w))
        assert 100000*v>=69300*m-85000
        if m>=1024:
            assert 100000*v>=69312*m-130000
        print("large selection",m,len(prepare(x,y,3)[0][1]),v)


def main():
    for n in range(5,13):
        for mask in product("HYX",repeat=n):
            if mask.count("Y")*2>=n or mask.count("H")%3 or "H" not in mask:
                continue
            tokens = [((),(j,)) if c=="Y" else ((j,j+1) if c=="H" else (j,),())
                      for j,c in enumerate(mask)]
            active = {g for g,_ in tokens if len(g)==2}
            check_groups(tokens,active,build(tokens,active,3))
    print(counts,flush=True)
    for n in range(3,13):
        for mask in product("HP",repeat=n):
            s = "".join(mask)
            x,y = [[i for i in range(p,n,2) if s[i]=="H"] for p in (0,1)]
            check(s,x,y,n<=7)
            check(s,y,x,n<=7)
    print(counts,flush=True)
    rng = Random(969510)
    for j in range(950):
        n = rng.randrange(20,170)
        masks = rng.choice([("HHHP","HHP"),("HHHHP","HPP"),("HHHP","HHHHP")])
        s = "".join(rng.choice(masks[i%2]) for i in range(n))
        x,y = [[i for i in range(p,n,2) if s[i]=="H"] for p in (0,1)]
        if len(grouping(x))<len(grouping(y)):
            x,y = y,x
        check(s,x,y,j%24==0)


if __name__=="__main__":
    main()
    examples()
    print(counts,stats)
