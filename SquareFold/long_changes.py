"""S78. Match whole portions of both sides of each reflected color change."""

from collections import Counter
from math import isqrt
from reflected_sites import columns, counts, short


def threshold(m,z=0):
    """Ceiling of ((sqrt(30)-4)/7)*m + 9/8 + z/4, m positive."""
    return 1+(isqrt(1920*m*m)-32*m+63+14*z)//56


def run_data(sites):
    """List of cyclic runs cut at a change."""
    first = next(i for i,u in enumerate(sites) if (u-sites[i-1])%2)
    runs = []
    for u in sites[first:]+sites[:first]:
        if not runs or (runs[-1][-1]-u)%2:
            runs.append([])
        runs[-1].append(u)
    return runs


def corners(runs):
    """Count ordered opposing ends, excluding a shared run cut too short."""
    z = Counter()
    n = len(runs)
    for i,row in enumerate(runs):
        for step in (-1,1):
            if len(row)<=len(runs[(i+step)%n]):
                z[i%2,step,len(row)] += 1
    total = 0
    for i,row in enumerate(runs):
        for step in (-1,1):
            near = len(runs[(i+step)%n])
            opposite = len(runs[(i+2*step)%n])
            order = row if step<0 else row[::-1]
            for k in range(1,min(len(row),near+1)):
                if abs(order[k]-order[k-1])==2:
                    total += z[i%2,-step,k]
                    total -= int(opposite==k and near<2*k-1)
    return total


def widths(runs):
    """How many boundary pairs can support at least k rungs?"""
    n = len(runs)
    lens = list(map(len,runs))
    towers = [Counter(),Counter()]
    lost = Counter()
    for i,b in enumerate(lens):
        u,v = lens[i-1],lens[(i+1)%n]
        towers[i%2][min(b,v)] += 1
        # A run shared by both boundaries is folded in half at a cap.
        if n>2:
            for k in range((b+1)//2+1,min(u,b,v)+1):
                lost[k] += 1
    if n==2:
        return Counter({k:1 for k in range(1,(min(lens)+1)//2+1)})
    out = Counter()
    x = y = 0
    for k in range(max(lens),0,-1):
        x += towers[0][k]
        y += towers[1][k]
        out[k] = x*y-lost[k]
    return out


def estimate(sites):
    (a,r,A,_,_), (m,_,B,_,_) = counts(sites)
    if not m:
        return 0
    runs = run_data(sites)
    w = widths(runs)
    costs = corners(runs)
    same = A*B+(a-r-A)*(m-r-B)
    return 2*a*m+2*(r-1)*(a+m)+same+2*sum(w.values())-costs


def bridge(cols,lo,hi):
    """Both orders use the same list of widths. Prefer the better joins."""
    cuts = [lo+1]+[k for k in range(lo+2,hi) if (cols[k][0]-cols[k-1][0])%2]+[hi]
    pieces = [(j,min(j-i,k-j)) for i,j,k in zip(cuts,cuts[1:],cuts[2:])]
    if not pieces:
        return [],[],False
    left = cols[lo] if lo>=0 else None
    right = cols[hi] if hi<len(cols) else None
    best = 3
    for flip in (False,True):
        pairs = []
        for j,b in pieces:
            for t in range(j-b,j):
                pairs.append((cols[t+b*flip][0],cols[t+b*(not flip)][1]))
        loss = sum(1 for p,q in ((left,pairs[0]),(pairs[-1],right))
                   if p and q and (short(p[0],q[0]) or short(q[1],p[1])))
        if loss<best:
            best, chosen = loss,pairs
    assert best<=1
    return chosen,pieces,bool(best)


def axis(sites,s):
    cols = columns(sites,s)
    base = [k for k,(i,j) in enumerate(cols) if (i-j)%2]
    lo = -1
    pairs,changes,failed = [],[],[]
    for hi in base+[len(cols)]:
        block,widths,miss = bridge(cols,lo,hi)
        pairs.extend(block)
        changes.extend(widths)
        if miss:
            failed.append((lo,hi,widths[0],widths[-1]))
        if hi<len(cols):
            pairs.append(cols[hi])
        lo = hi
    return pairs,changes,failed


def select(word):
    """Maximize 4r+2m-z on nonconsecutive selections. Zero for one color."""
    # Imbalance, first and last colors, first and last change bits, previous H taken.
    table = {(0,None,None,None,False,False): (0,None)}
    previous = -2
    for i,c in enumerate(word):
        if c!="H":
            continue
        nxt = {}
        p = i%2
        for (d,f,l,first,last,used),(v,trail) in table.items():
            skip = d,f,l,first,last,False
            if skip not in nxt or v>nxt[skip][0]:
                nxt[skip] = v,trail
            if used and previous+1==i:
                continue
            flip = l is not None and l!=p
            first_bit = flip if l is not None and first is None else first
            take = d+1-2*p,p if f is None else f,p,first_bit,flip,True
            value = v+1+2*flip-int(flip and last)
            if take not in nxt or value>nxt[take][0]:
                nxt[take] = value,(i,trail)
        previous,table = i,nxt
    best,back = -1,None
    for (d,f,l,first,last,_),(v,trail) in table.items():
        value = v-abs(d)+(2-first-last if f!=l else 0)
        if value>best:
            best,back = value,trail
    sites = []
    while back:
        i,back = back
        sites.append(i)
    return best,sites[::-1]


def sufficient(word):
    m = min(word[p::2].count("H") for p in (0,1))
    value,sites = select(word)
    # value >= (2+4*mu)*m + 6.
    return not m or 7*(value-6)+2*m>isqrt(480*m*m),sites
