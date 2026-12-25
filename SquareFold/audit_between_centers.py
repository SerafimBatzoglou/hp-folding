"""Literal two-copy replay, circular interval optima and physical S71 walks."""

from collections import Counter
from itertools import product
from random import Random

from audit_discount import evaluate
from between_centers import certificate, terms
from check_balance import optimal
from check_joined import recount
from check_recover import cyclic
from discount import fold, search
from priced import maximum
from ranks import statistics
from recover import pattern, rows
from surplus import credit, plan


def ordinary(w, p, q):
    """Two-copy base pairs without S61 end recoveries. Ties favor p."""
    n = len(p)
    a,b = [pattern(w,row) for row in (p,q)]
    start = next(i for i,v in enumerate(a) if not v)
    pairs = []
    i = start
    while i<start+n:
        j = i%n
        if not (a[j] and b[j]):
            if a[j]!=b[j]:
                pairs.append((p[j][-1],q[j][-1]))
            i += 1
            continue
        reverse = a[j-1]
        supplier, consumer = (q,p) if reverse else (p,q)
        old = i
        centers, partners = [], []
        while a[i%n] and b[i%n]:
            centers.extend(supplier[i%n][:-1])
            partners.append(consumer[i%n][-1])
            i += 1
        assert len(centers)>=i-old
        pairs.extend((y,x) if reverse else (x,y) for x,y in zip(centers,partners))
    return pairs


def fill(w, pairs, sign, both, ordinary_x):
    # Scan consecutive original pairs directly, without ranks or slots.
    n = len(w)
    new = []
    for prev, curr in zip(pairs[-1:]+pairs[:-1],pairs):
        for flip in range(1+both):
            if w[curr[flip]]!="X" or w[prev[flip]]!="X":
                continue
            d = sign*(1-2*flip)
            k = (prev[flip]+d)%n
            partners = []
            while k!=curr[flip]:
                if w[k]!="X":
                    partners.append(k)
                k = (k+d)%n
            centers = []
            k = (curr[1-flip]+d)%n
            while w[k]=="X" and k in ordinary_x[1-flip] and len(centers)<len(partners):
                centers.append(k)
                k = (k+d)%n
            chosen = set(sorted(partners,key=lambda x:w[x]=="S",reverse=True)[:len(centers)])
            for x,y in zip(reversed(centers),[j for j in partners if j in chosen]):
                new.append((x,y) if flip else (y,x))
        new.append(curr)
    assert cyclic([x for x,y in new],sign)
    assert cyclic([y for x,y in new],-sign)
    assert all((w[x]=="X")!=(w[y]=="X") for x,y in new)
    return new


def weight(w,pairs):
    return sum(3+("S" in (w[x],w[y])) for x,y in pairs)


def test(w, stats):
    a = w.count("X")
    b = len(w)-a
    if not a>b>0:
        return
    result = terms(w)
    c,m = credit(w), statistics(w)[1]
    assert (result["rank"],result["ends"]) == (m,c)
    first, second = result["rows"]
    assert max(first["heavy"],second["heavy"])>=w.count("S")
    base = result["base"]+m
    assert result["before_cost"]>=base+2*c+w.count("S")
    vs,us = rows(w)
    f = optimal(w.replace("S","Y").replace("L","Y"))
    h = maximum(w)[0]
    assert 2*a*f>=result["cardinality"]
    assert 2*a*h>=result["unadjusted"]
    for sign,v,u,row,other in ((1,vs,us,first,second),(-1,us,vs,second,first)):
        assert row["gain"]+other["strict_gain"]>=3*row["level"]*other["level"]
        for both in (False, True):
            total = count = inserted = charge = 0
            for j in range(a):
                t = u[j:]+u[:j]
                before,events = (ordinary(w,v,t),[]) if both else plan(w,v,t)
                allowed = [{i for slot,opp in zip(x,y) if w[opp[-1]]!="X" for i in slot}
                           for x,y in ((v,t),(t,v))]
                after = fill(w,before,sign,both,allowed)
                # Check ordinary payments directly on physical slots. Include
                # all last-slot recoveries in the allowance even if unused.
                exceptional = 0
                for side,free in enumerate(allowed):
                    used = {pair[side] for pair in after if w[pair[side]]=="X"}
                    exceptional += len(used-free)
                assert exceptional <= len(events), (w,j,sign,both,before,after,v,t)
                score = weight(w,after)
                assert len(after)<=2*f and score<=2*h
                total += score
                count += len(after)
                charge += score-weight(w,before)
                inserted += len(after)-len(before)
                stats["shift plans"] += 1
            gap = row["gaps"]+both*other["strict_count"]
            extra = row["gain"]+both*other["strict_gain"]
            assert inserted>=gap and charge>=extra
            assert count>=2*a*b-b*b+(not both)*c+gap
            assert total>=base+(not both)*(3*c+row["heavy"])+extra
            stats["insertions drawn on copies"] += inserted
            stats["insertions required"] += gap
    def up(x):
        return (x+2*a-1)//(2*a)
    stats["circles"] += 1
    stats["unweighted gains"] += up(result["cardinality"])>up(2*a*b-b*b+c)
    stats["weighted gains"] += up(result["unadjusted"])>up(base+3*c+w.count("S"))


def physical(w, p, stats, family=False):
    sites = [i for i,z in enumerate(w) if z=="H"]
    info = certificate(sites,p)
    if not info:
        return
    k,z = search(w,p)
    assert k==evaluate(w+"P"*(4+len(w)%2),z,p)
    assert k>=info["lower"]>=info["previous"], (w,p,k,info)
    real = recount(w,fold(w,k,z))
    assert len(real)>=k//2
    stats["walks"] += 1
    stats["positive D"] += info["cost"]>0
    stats["raised half-weight"] += info["lower"]>info["previous"]
    stats["raised integer score"] += info["lower"]//2>info["previous"]//2
    if family:
        m = len(sites)//2
        assert m%6==0 and info["cost"]==2*(m//6//4)
        assert info["lower"]//2>=(6*m+13)//8
        assert info["previous"]//2<(6*m+13)//8
        stats["family"] += 1


def example(k):
    # m = 6k. k/4 (rounded down) internal two-step gaps, kept separate.
    seq = "X"*(3*k)+"XXXYYYYYY"*k
    h = [0]
    for i,(x,y) in enumerate(zip(seq,seq[1:])):
        gap = 3 if x!=y else 2 if x=="Y" or (i%2 and i<2*(k//4)) else 4
        h.append(h[-1]+gap)
    keep = set(h)
    return "".join("H" if i in keep else "P" for i in range(h[-1]+1))


def main():
    stats = Counter()
    for n in range(3,11):
        for w in map("".join,product("XLS",repeat=n)):
            test(w,stats)
    print("exhaustive",stats,flush=True)
    rng = Random(770071)
    for _ in range(240):
        a = rng.randint(4,66)
        letters = list("X"*a)+rng.choices("LS", k=rng.randrange(1,a))
        rng.shuffle(letters)
        test("".join(letters),stats)
    for t in range(1,8):
        for u in range(1,8):
            test("X"*(u+1)+("X"*t+"S"*t)*u,stats)
    print("all token tests",stats,flush=True)
    for _ in range(480):
        w = "H"+"".join("P"*(rng.choice([2,2,2,3,3,4,6,7])-1)+"H"
                         for i in range(rng.randint(6,39)))
        for p in (0,1):
            physical(w,p,stats)
    for k in (12,16,20,24):
        physical(example(k),0,stats,True)
    print("all",stats)


if __name__=="__main__":
    main()
