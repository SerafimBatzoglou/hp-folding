"""S98. Recover the token order, compare directed and symmetric bounds, draw folds."""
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
    for h,i in sets:
        assert rank[h,1]>=rank[i,0]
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


def check_list(w,n,p,part,draw,*,extended=False):
    feed = trim(part)
    val,h,plan = ends(feed,n)
    order(plan)
    prior = last_y_double = ready = False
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
            if price==6 and not many:
                assert len(a)==len(b)==2
                assert e>=5 if d%2 else last_y_double
                counts["switch upgrades" if d%2 else "ordinary upgrades"] += 1
                cap += 1
            if d%2:
                assert e%2
                if e==1:
                    assert extended and ready and (len(b)==4 or len(b)==2 and not many)
                    counts["adjacent entries"] += 1
                    counts["both adjacent"] += d==1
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
        last_y_double = len(b)==4 or len(b)==2 and not many
        prior = len(a)==2 and not many and price<=1+2*len(b)
        ready = prior and price<=2+len(b)
    if draw and plan:
        assert inspect(w,fold(w,h,plan))>=val
    counts["lists"] += 1
    return val,sum(t for _,_,t in part)-h+2*(h//2-val)


def check(w,x,y,draw,*,extended=False):
    a,b = len(grouping(x)),len(grouping(y))
    if not a>b>0:
        return
    visits = prepare(x,y,2,extended=extended)
    t = len(visits[0][1])
    X,L = len(x)-a,len(y)
    k,Y = 2*b-L,L-b
    A = a+t
    n = len(w)+4+len(w)%2
    u = sum(abs(i-j)==1 for i in x for j in y)
    B = gamma = gross = both = 0
    qlist = []
    for d,data in zip((1,-1),visits):
        S,T = grouping(x[::d]),grouping(y[::d])
        tokens = sorted([(g,()) for g in S]+[((),g) for g in T],
                        key=lambda v:d*(v[0] or v[1])[-1])
        free = [g for g in S if len(g)==2 and all(abs(p-g[-1])!=1 for p in y)]
        if extended:
            blocked = {g[0] for g in T if len(g)==1}
            free = [g for g in S if len(g)==2 and g[-1]-d not in y and g[-1]+d not in blocked]
        check_groups(tokens,free[:2*t],data)
        gamma = max(gamma,X-len(free))
        bad = sum(g[-1]-d in y and g[-1]+d not in y for g in S)
        B += bad
        both += sum(g[-1]-d in y and g[-1]+d in y for g in S)
        marks = {i for i in x if i-d in y}
        qlist.append(len(marks))
        l = classify(S,marks,d)
        r = classify(grouping(y[::-d]),{i-d for i in marks},-d)
        bonus_sum = sum(bonus(i,j) for i in l.values() for j in r.values())
        assert bonus_sum>=bad*min(2*bad,X)
        gross += bonus_sum
    assert B<=sum(qlist)==u and gamma<=max(qlist)
    assert X-gamma>=2*t>X-gamma-2
    assert gross>=min(Y,gamma)**2
    rows = [row for row,_ in visits]
    assert all(len(row)==A for row in rows)
    for tie in (0,1):
        total = lost = best = 0
        for shift in range(A):
            matches = align(*rows,shift,tie,set(y),premium=True,n=n,extended=extended)
            total += sum(c for i,j,c in matches)
            for part in split(matches,n):
                val,cost = check_list(w,n,x[0]%2,part,draw,extended=extended)
                best = max(best,val)
                lost += cost
            counts["shifts"] += 1
        assert both<=u-B
        bound = 2*A*(L+2*b)-4*b*b+k*k-(5*t+B)*k-(both if extended else u-B)*t
        if total<bound:
            raise AssertionError((w,x,y,tie,total,bound))
        assert total>=bound and lost<=8*u+2*A
        assert 4*A*best>=bound-4*A-8*u
    counts["selections"] += 1
    counts["expanded selections"] += bool(t)


def examples():
    from paired_slots import plans as old
    from paired_slots import plans
    rng = Random(981981)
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
        if len(grouping(x))<=len(grouping(y)) or "HH" not in w or not prepare(x,y,2)[0][1]:
            continue
        n = len(w)+4+len(w)%2
        if sequence<80:
            check(w,x,y,sequence%5==0)
        previous = max(v for v,h,p in old(x,y,n))
        v,h,p = max(plans(x,y,n,premium=True),key=lambda q:q[0])
        if v>previous:
            assert inspect(w,fold(w,h,p))>=v
            wins += 1
    print("strict improvements over S97 directed score",wins)
    assert wins


def main():
    for n in range(4,12):
        for mask in product("HYX",repeat=n):
            if mask.count("Y")*2>=n or mask.count("H")%2 or "H" not in mask:
                continue
            tokens = [((),(j,)) if c=="Y" else ((j,j+1) if c=="H" else (j,),())
                      for j,c in enumerate(mask)]
            active = {g for g,_ in tokens if len(g)==2}
            check_groups(tokens,active,build(tokens,active,2))
    print(counts,flush=True)
    for n in range(3,13):
        for mask in product("HP",repeat=n):
            s = "".join(mask)
            x,y = [[i for i in range(p,n,2) if s[i]=="H"] for p in (0,1)]
            check(s,x,y,n<=7)
            check(s,y,x,n<=7)
    print(counts,flush=True)
    rng = Random(989510)
    for j in range(850):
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
