"""S77. Recover omitted partners between consecutive centers of a prefix."""

from collections import Counter, defaultdict
from priced import units
from recover import pattern, rows, runs


def profile(w, row):
    """A gap is indexed by the ordinal of the X just after it in its run."""
    out = Counter()
    gaps, occupied = defaultdict(list), defaultdict(list)
    for start, size in runs(pattern(w, row)):
        number = pending = heavy = 0
        for rank in range(1, size+1):
            cell = row[(start+rank-1) % len(row)]
            mark = w[cell[-1]]
            out["run",rank] += 1
            out[mark,rank] += 1
            if len(cell)>1:
                occupied[rank].append(len(cell)-1)
                if number:
                    gaps[number+1].append((pending,heavy))
                    if rank == number+1:
                        out["level"] += 1
                number += len(cell)-1
                pending = heavy = 0
            pending += 1
            heavy += mark=="S"
        assert number == size
    out["gaps"],out["occupied"] = gaps,occupied
    return out


def terms(w):
    """Numerators summed over both copies and all shifts. No physical costs yet."""
    a,s,l = (w.count(c) for c in "XSL")
    b = s+l
    assert a>b>0
    p,q = [profile(w,r) for r in rows(w)]
    c = sum(p["run",t]*q["run",t] for t in range(1,b+1))
    m = 0
    plans = []
    for x,y in ((p,q),(q,p)):
        e = count = weight = num = val = higher = 0
        available = Counter()
        for i in range(b,0,-1):
            m += higher*x["L",i]  # higher-ranked S in y
            higher += y["S",i]
            e += x["S",i]*y["run",i]
            # Each gap offers one partner at each depth, S's first.
            # Sweep ranks down, counting all opposing slots reaching that depth.
            for tie in (False,True):
                if tie:
                    for size in y["occupied"].get(i,()):
                        available.update(range(1,size+1))
                for size,heavy in x["gaps"].get(i,()):
                    for depth in range(1,size+1):
                        n = available[depth]
                        if tie:
                            count += n
                            weight += n*(3+(depth<=heavy))
                        else:
                            num += n
                            val += n*(3+(depth<=heavy))
        plans.append(dict(heavy=e, gaps=count, gain=weight, strict_count=num,
                          strict_gain=val, level=x["level"]))
    base = 2*a*(4*b-l)-4*b*b+l*l
    f = 2*a*b-b*b
    out = dict(a=a,b=b,s=s,base=base,rank=m,ends=c,rows=plans)
    full, paid, card = [], [], []
    for v,u in (plans,plans[::-1]):
        full.append(3*c+v["heavy"]+v["gain"])
        paid.append(2*c+v["heavy"]+v["gain"])
        card.append(c+v["gaps"])
        plain = v["gain"]+u["strict_gain"]
        full.append(plain)
        paid.append(plain)
        card.append(v["gaps"]+u["strict_count"])
    out.update(cardinality=f+max(card), unadjusted=base+m+max(full),
               before_cost=base+m+max(paid))
    return out


def certificate(sites, parity):
    """Lower bound on S71's adjusted half-weight for one selection and parity.

    Return None when the strict token majority hypothesis fails.
    """
    assert all(j-i>=2 for i,j in zip(sites,sites[1:]))
    w = "".join(t for t,group in units(sites,parity))
    if not w.count("X") > len(w)-w.count("X") > 0:
        return None
    a = w.count("X")
    d = sum((sites[i-1]%2==parity)+(sites[(i+2)%len(sites)]%2==parity)
            for i,(u,v) in enumerate(zip(sites,sites[1:]))
            if u%2==parity and v-u==2)
    info = terms(w)
    old = info["base"]+info["rank"]+2*info["ends"]+info["s"]
    def up(v):
        return (v+2*a-1)//(2*a)
    info.update(cost=d, previous=up(old-info["b"]*d),
                lower=max(up(info["before_cost"]-info["b"]*d),
                          up(info["unadjusted"])-d//2))
    return info
