"""S73. Linear-time certificates for the existing marked-arm solver."""

from collections import Counter
from marked import gaps, inventory


def block_counts(w):
    # b counts maximal linear H blocks of size at least two.
    b = sum(w[i:i+2]=="HH" and (i==0 or w[i-1]!="H") for i in range(len(w)))
    g = sum(s=="H" and (i<2 or w[i-2]!="H") and (i+2>=len(w) or w[i+2]!="H")
            for i,s in enumerate(w))
    return b,g


def count_bound(w):
    """The coarser score floor from just the two H counts, b and g."""
    a,m = sorted((w[::2].count("H"), w[1::2].count("H")),reverse=True)
    if m<2:
        return 0
    h = a+m
    b,g = block_counts(w)
    j = 2*b-g
    d = a-m
    extra = d*max(b-m, j-2*b, (j-m+1)//2)
    num = 3*a*m-3*h+(m-2)*j+extra
    return max(0,(num+2*h-1)//(2*h))


def counters(labels, limit):
    """Decorate each gap with the overflow from the periodic counter."""
    z = 0
    for _ in range(limit+1):
        start = z
        out = []
        for gap in labels:
            z = max(0,z+(1 if gap<4 else -1))
            out.append((gap,z>limit))
            z = min(z,limit)
        if start==z:
            return out
    raise AssertionError("monotone periodic counter")


def price(x,y,limit):
    """Net local credit, before accounting for the last pair at each cut."""
    (i,u),(j,v) = x,y
    k = (0,1,1,2,0,0)
    raw = k[i]+k[j]+(i==j==5)
    if limit==1:
        return raw-(u or v)
    return raw-({i,j}=={0,3})-(u!=v)


def cut_bounds(w, *, hooks=False):
    """All-cut sums with exact terminal correction.

    Return the full product, the signed correction to subtract, the number
    of nonempty cuts, and the guaranteed integer score. Limits are
    1, 2 for S73, and 1, 2, 0 in that order when S74 hooks are enabled.
    """
    ring,x,y = inventory(w)
    a,m,h = len(x),len(y),len(x)+len(y)
    limits = (1,2,0) if hooks else (1,2)
    if not m:
        return [(0,0,0,0)]*len(limits)
    left = gaps(ring,x,1)
    right = gaps(ring,y,-1)
    bits = [int(i%2==x[0]%2) for i,t in enumerate(w) if t=="H"]
    # Prefix counts in two copies. A cut after rank k-1 is the inner cap.
    ranks = [0]
    for bit in bits*2:
        ranks.append(ranks[-1]+bit)
    last = [((ranks[k]-1)%a, (ranks[k]-k-1)%m)
            for k in range(m,m+h) if ranks[k]>ranks[k-m]]
    u = sum(w[i:i+2]=="HH" for i in range(len(w)))
    def enrich(row,group,sign):
        from hook_credit import split
        return [((i,bool(split(ring,v,(sign*(z-v))%len(ring) or len(ring),sign))),o)
                for (i,o),v,z in zip(row,group,group[1:]+group[:1])]
    from hook_credit import best_price
    pay = best_price if hooks else price
    out = []
    for limit in limits:
        l,r = counters(left,limit),counters(right,limit)
        if hooks:
            l,r = enrich(l,x,1),enrich(r,y,-1)
        p,q = Counter(l),Counter(r)
        full = sum(s*t*pay(i,j,limit) for i,s in p.items() for j,t in q.items())
        missing = sum(pay(l[i],r[j],limit) for i,j in last)
        value = (3*a*m-len(last)-2*u+full-missing+2*h-1)//(2*h)
        out.append((full,missing,len(last),value))
    return out


def bound(w, *, hooks=True):
    return max(count_bound(w),*(t[3] for t in cut_bounds(w,hooks=hooks)))
