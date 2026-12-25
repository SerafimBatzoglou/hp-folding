"""S76. Reflect H positions, then match across adjacent equal-color columns."""

from collections import Counter
from math import isqrt
from bundles import schedule
from sparse import realize
from strip import score


def threshold(m):
    """Ceiling of (sqrt(22)-4)*m/3 + 11/10, for m>0."""
    return 1+(isqrt(2200*m*m)-40*m+33)//30


def counts(sites):
    """Rows give size, runs, short advances, singleton runs, short run ends."""
    n = len(sites)
    stats = [[0]*5 for _ in range(2)]
    for i,u in enumerate(sites):
        p = u%2
        v = sites[(i+1)%n]
        begin = sites[i-1]%2 != p
        end = v%2 != p
        row = stats[p]
        row[0] += 1
        row[1] += begin
        row[3] += begin and end
        if v-u==2:
            row[2] += 1
            row[4] += begin + int(sites[(i+2)%n]%2 != p)
    return sorted(stats,reverse=True)


def estimate(sites):
    """Numerator in the sharper bound for the sum over two drawings per axis."""
    (a,r,A,u,f), (m,t,B,v,g) = counts(sites)
    assert r==t
    same = A*B+(a-r-A)*(m-r-B)
    return 2*a*m+2*(r-1)*(a+m)+2*r*r+same-f*u-g*v if m else 0


def bound(sites):
    return (estimate(sites)+2*len(sites)-1)//(2*len(sites)) if sites else 0


def columns(sites,s):
    """Include fixed sites at the two ends as repeated entries of a column."""
    h = len(sites)
    return [(sites[((s+1)//2+k)%h],sites[(s//2-k)%h])
            for k in range((h-s%2)//2+1)]


def short(i,j):
    # The padded seam cannot be short in either direction.
    return j-i==2


def bridge(cols,lo,hi):
    """Choose an orientation between two base rungs or at a cap."""
    changes = [k for k in range(lo+1,hi-1) if (cols[k][0]-cols[k+1][0])%2]
    if not changes:
        return [],0,False
    left = cols[lo] if lo>=0 else None
    right = cols[hi] if hi<len(cols) else None
    best, seq = -1, None
    for shift in (0,1):
        pairs = [(cols[k+shift][0],cols[k+1-shift][1]) for k in changes]
        credit = 0
        # In the equal-orientation case a long advance opposite
        # the guaranteed skipped opposite color suffices for two.
        for p,q in ((left,pairs[0]),(pairs[-1],right)):
            if not p or not q:
                continue
            if (p[0]-q[0])%2 or not (short(p[0],q[0]) or short(q[1],p[1])):
                credit += 2
        if credit>best:
            best,seq = credit,pairs
    return seq, len(changes), best < 2*int(left is not None)+2*int(right is not None)


def axis(sites,s):
    cols = columns(sites,s)
    base = [i for i,(u,v) in enumerate(cols) if (u-v)%2]
    pairs = []
    st = Counter(base=len(base))
    lo = -1
    for hi in base+[len(cols)]:
        insert,t,miss = bridge(cols,lo,hi)
        st["changes"] += t
        st["miss"] += miss
        pairs.extend(insert)
        if hi<len(cols):
            if lo>=0 and hi==lo+1:
                i,j = cols[lo]
                u,v = cols[hi]
                if (i-u)%2==0:
                    st["internal"] += 1
                    st["same"] += short(i,u)==short(v,j)
            pairs.append(cols[hi])
        lo = hi
    return pairs,st


def expected(st):
    """Sum of both claimed scores, with any further contacts ignored."""
    return (4*st["base"]-2-2*st["internal"]+st["same"]+
            4*st["changes"]-2*st["miss"])


def candidate(word,sites=None):
    if sites is None:
        sites = [i for i,z in enumerate(word) if z=="H"]
    assert all(word[i]=="H" for i in sites)
    assert all(j-i>=2 for i,j in zip(sites,sites[1:]))
    if not counts(sites)[1][0]:
        return [(i,0) for i in range(len(word))]
    circle = word+"P"*(2+len(word)%2)
    best = 0
    for s in range(len(sites)):
        pairs,st = axis(sites,s)
        values = schedule(circle,pairs)[0]
        assert sum(values)>=expected(st)
        if max(values)>best:
            best = max(values)
            root = pairs,values.index(best)
    pairs,trace = root
    moves = schedule(circle,pairs,trace=trace)[1]
    walk = realize(len(word),pairs,moves)
    assert score(word,walk)>=best>=bound(sites)
    return walk



def select(word):
    """Maximize 2r + m on all nonconsecutive selections, with a witness."""
    # Imbalance, first parity, last parity, previous H taken.
    # Accumulate size plus twice the number of linear changes.
    table = {(0,None,None,False): (0,None)}
    prev = -2
    for i,c in enumerate(word):
        if c!="H":
            continue
        nxt = {}
        p = i%2
        for (d,f,l,used),(v,trail) in table.items():
            skip = d,f,l,False
            if skip not in nxt or v>nxt[skip][0]:
                nxt[skip] = v,trail
            if used and prev+1==i:
                continue
            take = d+1-2*p,p if f is None else f,p,True
            z = v+1+2*int(l is not None and p!=l)
            if take not in nxt or z>nxt[take][0]:
                nxt[take] = z,(i,trail)
        table,prev = nxt,i
    best,back = -1,None
    for (d,f,l,_),(v,trail) in table.items():
        z = v+2*(f!=l)-abs(d)
        if z>best:
            best,back = z,trail
    result = []
    while back:
        i,back = back
        result.append(i)
    assert best%2==0
    return best//2,result[::-1]


def sufficient(word):
    m = min(word[::2].count("H"),word[1::2].count("H"))
    value,sites = select(word)
    # 2r+m' >= (1+2 lambda)m + 3. Square only the positive side.
    return not m or 3*(value-3)+5*m > isqrt(88*m*m),sites
