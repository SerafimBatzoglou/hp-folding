"""Recount the disjoint charges, the site selection and physical contacts."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_joined import recount
from priced import retain, units, fold, candidate
from ranks import changes, sufficient, statistics, lower
from recover import rows
from sparse import ceiling


def markers(z,row):
    # Unwrap after a plain X. The rank is determined by the previous plain slot.
    k = next(i for i,r in enumerate(row) if z[r[-1]]=="X")
    ranks = {}
    letters = []
    group = d = 0
    for slot in row[k:]+row[:k]:
        j = slot[-1]
        if z[j]=="X":
            group += 1
            d = 0
        else:
            d += 1
            ranks[j] = group,d
            letters.append(j)
    left = {j:letters[i-1] for i,j in enumerate(letters)
            if z[j]=="L" and z[letters[i-1]]=="S"}
    return ranks,left


def charges(z,c):
    a = z.count("X")
    b = len(z)-a
    if not a>b>0:
        return
    e,m,_ = statistics(z)
    (u,left),(v,right) = [markers(z,row) for row in rows(z)]
    k = changes(z)
    ru,rv = [len(set(i for i,d in table.values())) for table in (u,v)]
    assert e>=ru*rv
    assert len(left)==len(right)==k
    near = 0
    billed = set()
    for i,j in product(left,right):
        x,y = u[i][1],v[j][1]
        if abs(x-y)<=1:
            near += 1
            continue
        edge = (left[i],j) if x>y else (i,right[j])
        assert edge not in billed
        a0,b0 = edge
        assert (z[a0],z[b0]) == (("S","L") if x>y else ("L","S"))
        assert (u[a0][1]>v[b0][1] if x>y else u[a0][1]<v[b0][1])
        billed.add(edge)
    assert near<=2*k*min(ru,rv)
    assert len(billed)<=m
    assert 3*(3*e+m)>=2*k*k
    c["row pairs"] += 1
    c["far"] += len(billed)
    c["near"] += near


def selection(w,p,c,full=False):
    hs = [i for i,t in enumerate(w) if t=="H"]
    fx = [i for i in hs if i%2==p]
    fy = set(hs)-set(fx)
    sel = retain(hs,p)
    x = len(sel)-len(fy)
    y = len(fy)
    assert set(sel)>=fy and set(sel)<=set(hs)
    assert all(b-a>1 for a,b in zip(sel,sel[1:]))
    assert all(i+2 not in sel for i in sel if i%2==p)
    if not full:
        def allowed(q):
            return all(i+1 not in fy and i-1 not in fy and i+2 not in q for i in q)
        assert not any(allowed(q) for q in combinations(fx,x+1))
    z = "".join(t for t,h in units(sel,p))
    walk = fold(w,sel,p)
    val = len(recount(w,walk))
    if x>len(z)-x>0:
        assert 2*(val+1)>lower(z)
    if sufficient(w,p):
        assert 8*val>=3*ceiling(w)
        c["passes"] += 1
        c["passes with HH"] += "HH" in w
        c["passes with short gaps on both sides"] += (
            any(i+2 in fx for i in fx) and any(i+2 in fy for i in fy))
    if full:
        assert 8*len(recount(w,candidate(w)))>=3*ceiling(w)
    c["selected walks"] += 1


def family(rng,n,cost,extra):
    # n pairs and n singleton units alternating in circular Y order.
    groups = ["SL"[i%2] for i in range(2*n)]
    for _ in range(3*n+max(0,extra)):
        groups.insert(rng.randrange(len(groups)+1),"X")
    if extra < 0:
        groups += ["SL"]*(-extra)
    p = int(groups[0]!="X")
    h = [0]
    used = set()
    for j,t in enumerate(groups):
        if j:
            prev = groups[j-1]
            d = 4 if (prev=="X")==(t=="X") else 3
            if cost and prev==t=="X" and 2 not in used:
                d = 2
                used.add(2)
                cost -= 1
            elif cost and d==3 and 1 not in used:
                d = 1
                used.add(1)
                cost -= 1
            else:
                d += 2*rng.randint(0,2)
            h.append(h[-1]+d)
        if t=="S":
            h.append(h[-1]+2)
    assert not cost
    sites = set(h)
    return "".join("H" if j in sites else "P" for j in range(h[-1]+1)),p


def main():
    c = Counter()
    for n in range(3,12):
        for word in map("".join,product("XLS",repeat=n)):
            charges(word,c)
    rng = Random(993201)
    for _ in range(1000):
        n = rng.randrange(4,140)
        z = list("X"*n)+rng.choices("SL",k=rng.randint(1,n-1))
        rng.shuffle(z)
        charges("".join(z),c)
    print(c,flush=True)
    for n in range(13):
        for w in map("".join,product("HP",repeat=n)):
            for p in range(2):
                selection(w,p,c)
    print(c,flush=True)
    for z in range(90):
        w,p = family(rng,rng.randint(48,73),z%3,rng.choice([-2,0,1,4]))
        assert sufficient(w,p)
        selection(w,p,c,True)
    for z in range(12):
        # Many more Y sites than available centers, testing B >= A.
        w,p = family(rng,48, z%3,-35)
        assert sufficient(w,p)
        selection(w,p,c,True)
    print(c)


if __name__=="__main__":
    main()
