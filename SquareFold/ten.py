"""S81. Bounded parity runs on a nonconsecutive selection of H sites."""

from reflect_runs import runs
from run_slides import candidate
from sparse import ceiling
from strip import score


def target(word):
    """Integer target g from the upper bound that allows one or two free ends."""
    m0 = min(word[::2].count("H"),word[1::2].count("H"))
    if not m0:
        return 0
    return (3*max(2*m0+1,ceiling(word))+7)//8


def required(g):
    # r >= 144+133*(L+2), L = 4*(g-1)-3*m.
    return 410+532*(g-1)


def select(word, minimum=0):
    """Maximize r+399m with both colors and circular run lengths <=10.

    If minimum>0, zero is returned when no selection meets this bound.
    """
    remaining = [word[p::2].count("H") for p in range(2)]
    if 400*min(remaining)<minimum:
        return 0,[]
    # Even minus odd count, first and last colors, first completed length
    # (zero while monochromatic), last length and previous H taken.
    table = {(0,None,None,0,0,False):(0,None)}
    last = -2
    for i,c in enumerate(word):
        if c!="H":
            continue
        p = i%2
        remaining[p] -= 1
        nxt = {}
        for (d,f,l,t,k,used),(v,prev) in table.items():
            skip = d,f,l,t,k,False
            if skip not in nxt or nxt[skip][0]<v:
                nxt[skip] = v,prev
            if used and last+1==i:
                continue
            change = l is not None and l!=p
            if not change and k==10:
                continue
            first = t or (k if change else 0)
            take = d+1-2*p,p if f is None else f,p,first,1 if change else k+1,True
            gain = v+399+change
            if take not in nxt or nxt[take][0]<gain:
                nxt[take] = gain,(i,prev)
        if minimum:
            # Prefix size <= v//399. Even taking all remaining H's
            # cannot raise r+399m above 400 times the resulting m.
            for key,(v,_) in list(nxt.items()):
                d = key[0]
                m = min((v//399+d)//2+remaining[0],(v//399-d)//2+remaining[1])
                if 400*m<minimum:
                    del nxt[key]
        last,table = i,nxt
        if not table:
            return 0,[]
    best,trail = 0,None
    for (d,f,l,t,k,_),(v,prev) in table.items():
        if not t or (f==l and t+k>10):
            continue
        val = (v+(f!=l)-399*abs(d))//2
        if val>best and val>=minimum:
            best,trail = val,prev
    sites = []
    while trail is not None:
        i,trail = trail
        sites.append(i)
    return best,sites[::-1]


def witness(word):
    g = target(word)
    if not g:
        return []
    cutoff = required(g)
    m = min(word[p::2].count("H") for p in range(2))
    if 400*m<cutoff:
        return None
    if "HH" not in word:
        sites = [i for i,c in enumerate(word) if c=="H"]
        blocks = runs(sites)
        if len(blocks)//2+399*m>=cutoff and max(map(len,blocks))<=10:
            return sites
    return select(word,cutoff)[1] or None


def improve(word,current):
    """Run after discount.improve, which already covers the other construction."""
    sites = witness(word)
    if not sites:
        return current
    walk = candidate(word,sites)[1]
    return max((current,walk),key=lambda v:score(word,v))


def split(pairs,n):
    """Cut two opposite cyclic subsequences simultaneously in linear time."""
    if not pairs:
        return [],[]
    if len(pairs)==1:
        return pairs,[]
    for k,(x,y) in enumerate(pairs):
        a,b = pairs[k-1]
        # The seam must be in (a,x] and (y,b] clockwise. In an
        # intersection at least one of the two closed ends works.
        for cut in (x,b):
            if 0<(cut-a)%n<=(x-a)%n and 0<(cut-y)%n<=(b-y)%n:
                ans = [],[]
                for i,j in pairs[k:]+pairs[:k]:
                    ans[int((i-cut)%n>(j-cut)%n)].append((i,j))
                return ans
    raise AssertionError("missing simultaneous cut")


def insert(w,rows,pairs,sign):
    """Fill gaps on the supplying row only, as in S77's reserved plan."""
    n = len(w)
    allowed = {i for first,second in zip(*rows)
               if w[first[-1]]!="X" for i in second if w[i]=="X"}
    result = []
    for k,(x,y) in enumerate(pairs):
        a,b = pairs[k-1]
        if len(pairs)>1 and w[x]==w[a]=="X":
            # All intervening partners are unused. Take S before L.
            gap = [(a+t*sign)%n for t in range(1,sign*(x-a)%n)]
            partners = [i for i in gap if w[i]!="X"]
            centers = []
            for t in range(1,len(partners)+1):
                i = (y+t*sign)%n
                if i not in allowed:
                    break
                centers.append(i)
            order = [i for label in "SL" for i in partners if w[i]==label]
            wanted = set(order[:len(centers)])
            result.extend(zip((i for i in partners if i in wanted),reversed(centers)))
        result.append((x,y))
    return result


def weight(ring,plan):
    """S71 adjusted half-contact weight after regrouping within Y clusters."""
    total = 0
    n = len(ring)
    for sign,xs,ys in plan:
        total += 2*len(xs)+len(ys)
        for a,b,c in zip(xs,xs[1:],xs[2:]):
            if (sign*(b-a))%n!=2:
                continue
            span = (sign*(c-b))%n
            if not any(ring[(b+t*sign)%n]=="H" for t in range(3,span-2,2)):
                total -= 1
    return total


def matchings(word,sites,p):
    """Stream both orientations of the reserved S77 plans, one shift at a time."""
    from priced import blocks,units
    from recover import rows
    from surplus import plan
    u = units(sites,p)
    w = "".join(ch for ch,_ in u)
    if not w.count("X")>len(w)-w.count("X")>0:
        return
    ring = word+"P"*(4+len(word)%2)
    v,t = rows(w)
    for shift in range(len(v)):
        for sign,a,b in ((1,v,t),(-1,t,v)):
            other = b[shift:]+b[:shift]
            base,_ = plan(w,a,other)
            pairs = insert(w,(a,other),base,sign)
            if sign<0:
                pairs = [(j,i) for i,j in pairs]
            for nested in split(pairs,len(w)):
                groups = blocks(u,nested)
                yield weight(ring,groups),groups


def construct(word):
    """Direct S81 construction. Return None outside the sufficient test."""
    from discount import fold
    from reflect_runs import plans
    from run_slides import plan,draw
    sites = witness(word)
    if sites is None:
        return None
    if not sites:
        return [(i,0) for i in range(len(word))]
    g = target(word)
    blocks = runs(sites)
    shorts = [0,0]
    for i,j in zip(sites,sites[1:]):
        shorts[i%2] += j-i==2
    p = shorts.index(min(shorts))
    n = len(word)+2+len(word)%2
    matches = iter(matchings(word,sites,p))
    # Interleave the two constructions so good early shifts finish quickly.
    for _,groups in plans(blocks):
        for _ in range(4):
            value,parts = next(matches,(0,None))
            if value>=2*g:
                return fold(word,value,parts)
        z,trace = plan(n,groups)
        if z>=g:
            walk = draw(word,groups,trace)
            assert score(word,walk)>=z
            return walk
    for value,parts in matches:
        if value>=2*g:
            return fold(word,value,parts)
    raise AssertionError("S81 bound missed")
