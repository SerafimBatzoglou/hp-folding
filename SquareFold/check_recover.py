"""Independently audit improved weighted and unweighted two-copy bounds."""

from collections import Counter
from itertools import product
from random import Random

from check_joined import recount
from priced import maximum, units, fold
from recover import alignment, bound, recovery, rows


def cyclic(values, sign):
    assert len(values) == len(set(values))
    return sum(sign*(b-a) < 0 for a,b in zip(values,values[1:]+values[:1])) <= 1


def audit(w, c):
    a, b = w.count("X"), len(w)-w.count("X")
    if not a > b > 0:
        return
    x, y = rows(w)
    opt, _ = maximum(w)
    assert opt // 2 >= bound(w)
    extras = total = 0
    old = 0
    for shift in range(a):
        z = y[shift:]+y[:shift]
        pairs, e = alignment(w, x, z)
        assert cyclic([i for i,j in pairs], 1)
        assert cyclic([j for i,j in pairs], -1)
        assert all((w[i]=="X") != (w[j]=="X") for i,j in pairs)
        actual = sum(4 - ("L" in (w[i],w[j])) for i,j in pairs)
        u, v = ([w[r[-1]] for r in row] for row in (x,z))
        singles = sum((i=="X") != (j=="X") for i,j in zip(u,v))
        overlaps = sum("X" not in (i,j) for i,j in zip(u,v))
        simultaneous = sum(u[i] == v[i] == "X" and "X" not in (u[i-1],v[i-1])
                           for i in range(a))
        double_light = sum(i == j == "L" for i,j in zip(u,v))
        assert len(pairs) == singles + overlaps + e
        assert e >= simultaneous
        assert 2*opt >= actual >= 2*(4*b-w.count("L"))-4*overlaps+double_light+3*e
        old += simultaneous
        extras += e
        total += len(pairs)
        c["shifts"] += 1
        c["shifts improved"] += e > simultaneous
    assert total == 2*a*b-b*b+extras
    assert extras == recovery(w)
    c["words"] += 1
    c["new recoveries"] += extras-old
    c["recoveries"] += extras


def endpoint(w, p, c):
    h = [i for i,x in enumerate(w) if x == "H"]
    assert h[0] == 0 and h[-1] == len(w)-1 and len(w)%2 == 0
    assert "HH" not in w and all(i+2 not in h for i in h if i%2==p)
    m = len(h)//2
    assert m%4==1 and sum(i%2==p for i in h)==m
    inner = h[1:] if p else h[:-1]
    a = "".join(t for t,_ in units(inner,p))
    s = a.count("S")
    walk = fold(w,inner,p,join=True)
    contacts = recount(w,walk)
    assert (0,len(w)-1) in contacts
    assert len(contacts) >= 1 + bound(a)
    if scalar(m,s):
        assert 8*len(contacts) >= 3*(2*m+1)
    c["endpoint walks"] += 1
    c["beyond old s threshold"] += 4*s >= m


def scalar(m,s):
    p = s+1
    e = (p*(m-p)+m-1)//m
    odd = (3*(m//4) + (m-1)//2 - s) % 2
    return 3*e > 4*s-m or (m-2*p)**2 < (1+4*odd)*m+4*e


def first_gap():
    for m in range(5,170,4):
        for s in range((m-1)//2+1):
            if not scalar(m,s):
                return m,s


def main():
    c = Counter()
    for n in range(3,12):
        for labels in product("XSL",repeat=n):
            audit("".join(labels),c)
    print(c, flush=True)
    rng = Random(384343)
    for _ in range(500):
        a = rng.randint(4,78)
        u = list("X"*a) + rng.choices("SL",k=rng.randint(1,a-1))
        rng.shuffle(u)
        audit("".join(u),c)
    print(c, flush=True)
    for _ in range(300):
        m = 4*rng.randint(1,45)+1
        s = rng.randint(0,(m-1)//2)
        u = list("X"*(m-1)+"S"*s+"L"*(m-1-2*s))
        rng.shuffle(u)
        labels = "X"+"".join(u)+"L"
        h = [0]
        for i,j in zip(labels,labels[1:]):
            h.append(h[-1] + (3 if (i=="X")!=(j=="X") else 4)
                     + 2*rng.choice([0,0,0,1,3]))
            if j=="S":
                h.append(h[-1]+2)
        sites = set(h)
        w = "".join("H" if j in sites else "P" for j in range(h[-1]+1))
        endpoint(w,0,c)
        endpoint(w[::-1],1,c)
    assert first_gap()==(169,74)
    print(c)
    print("First failure of the two count-only sufficient tests",first_gap())


if __name__=="__main__":
    main()
