"""Two grouped HP arms, with extra contacts from consecutive H's. See BILATERAL.md."""

from hook_pairs import options, routes, fold
from strip import cap, path, score


def groups(h):
    """Read in the supplied direction. Leave the singleton FIRST in each odd cluster."""
    rev = []
    for i in reversed(h):
        if rev and len(rev[-1]) == 1 and abs(i-rev[-1][0]) == 2:
            rev[-1] = (i, rev[-1][0])
        else:
            rev.append((i,))
    return rev[::-1]


def sample(word):
    sites = [[i for i,c in enumerate(word) if c == 'H' and i%2 == p] for p in (0,1)]
    m = min(map(len, sites))
    first, second = sorted((h[:m] for h in sites), key=lambda h: -len(groups(h)))
    return first, second


def cuts(left, right):
    """First member of each unit marks the position on the padded circle."""
    ring = sorted((g[0], side, g) for side, arm in enumerate((left,right)) for g in arm)
    b = len(right)
    for j in range(len(ring)):
        seq = ring[j:] + ring[:j]
        xx = [g for _, side, g in seq[:b] if not side]
        yy = [g for _, side, g in reversed(seq[b:]) if side]
        assert len(xx) == len(yy)
        if xx:
            yield list(zip(xx, yy))


def mask(f, s):
    return f if s == 1 else (0,2,1,3,5,4)[f]


def schedule(pairs, n):
    """Exact optimization within a one-site pending buffer after each pair of units."""
    X, Y = [], []
    table = {}

    def offer(i, j, state, value, prev, step):
        key = i, j, state
        if key not in table or table[key][0] < value:
            table[key] = value, (prev, step)

    for number, (xx,yy) in enumerate(pairs):
        m, k = len(X), len(Y)
        X.extend(xx)
        Y.extend(yy)
        if not number:
            for s, a, b in ((1,xx,yy),(-1,yy,xx)):
                for j in range(1, len(b)+1):
                    for out, kind, gain in options("O", 3, 3, 2*(j-1)):
                        move = s, a[0], b[0], b[j-1], kind, out
                        offer(1 if s==1 else j, j if s==1 else 1,
                              mask(out,s), gain, None, move)
        for i in range(max(1,m-1),len(X)):
            for j in range(max(1,k-1),len(Y)):
                for f in range(6):
                    if (i,j,f) not in table:
                        continue
                    value, prev = table[i,j,f]
                    for s, a, b, u, v in ((1,X,Y,i,j),(-1,Y,X,j,i)):
                        if mask(f,s)==5:
                            continue
                        for ia in range(u,len(a)):
                            d = s*(a[ia]-a[u-1]) % n
                            for ib in range(v,len(b)):
                                e = s*(b[v-1]-b[ib]) % n
                                for iz in range(ib,len(b)):
                                    r = s*(b[ib]-b[iz]) % n
                                    for out, kind, gain in options(mask(f,s),d,e,r):
                                        move = s, a[ia], b[ib], b[iz], kind, out
                                        l,t = (ia,iz) if s==1 else (iz,ia)
                                        offer(l+1,t+1,mask(out,s),value+gain,prev,move)
        table = {key: row for key,row in table.items()
                 if len(X)-key[0]<=1 and len(Y)-key[1]<=1}
    value, trace = max(table.values(), key=lambda row:row[0])
    steps = []
    while trace:
        trace, move = trace
        steps.append(move)
    return value, steps[::-1]


def draw(word, steps, *, joined=False):
    """Orient the old rung afresh for each step. State 4 is vertical, 5 its reflection."""
    n = len(word) if joined else len(word)+4+len(word)%2
    sites = [None]*n

    def put(i,z):
        assert sites[i] is None
        sites[i] = z

    last = None
    for s,x,y,z,kind,out in steps:
        r = s*(y-z)%n
        if last is None:
            e = s*(x-y)%n
            a,b = e//2,r//2
            if not r:
                lower = [(i,-j) for i,j in cap(e)]
            elif out == 4:
                lower = path((0,0),(0,-a),(1,-a),(1,0),(b,0),(b,1),(0,1))
            else:
                lower = path((0,0),(-a,0),(-a,-1),(b,-1),(b,0),(1,0))
            assert len(lower) == e+r
            for k,(u,v) in enumerate([(0,0)]+lower):
                put((x-s*k)%n,(s*u,v))
        else:
            i,j = last if s==1 else last[::-1]
            d,e = s*(x-i)%n,s*(j-y)%n
            f = mask(state,-s if d%2 else s)
            assert f < 5
            if isinstance(kind,str) and kind.startswith("wide/"):
                from wide_gap import routes as wide_routes
                assert s==1
                left,right = wide_routes(f,d,e,r,kind)
            elif isinstance(kind,str) and kind.startswith("joint/"):
                from joint_gap import routes as joint_routes
                assert s==1
                left,right = joint_routes(f,d,e,r,kind)
            elif isinstance(kind,str) and kind.startswith("span/"):
                from spaced_gap import routes as span_routes
                left,right = span_routes(f,d,e,r,kind)
            elif isinstance(kind,str) and kind.startswith("three/"):
                from three_gap import routes as gap_routes
                left,right = gap_routes(f,d,e,r,kind)
            elif isinstance(kind,str) and kind.startswith("ledger/"):
                from ledger import draw as marked_link
                k = kind.split("/")[1]
                left,right = marked_link(d,e,int(k) if k.isdigit() else k)[:2]
            else:
                left,right = routes(f,d,e,r,kind)
            assert (len(left),len(right)) == (d,e+r)
            a,b = sites[j if d%2 and f==4 else i]
            for start, sign, arm in ((i,s,left),(j,-s,right)):
                for k,(u,v) in enumerate(arm,1):
                    put((start+sign*k)%n,(a+s*u,b+v))
        last = (x,z) if s==1 else (z,x)
        state = mask(out,s)
    a,b = sites[x]
    for k,(u,v) in enumerate(cap(s*(z-x)%n)[:-1],1):
        put((x+s*k)%n, (a-s*v,b+u) if out==4 else (a+s*u,b+v))
    assert None not in sites
    return sites[:len(word)]


def price(xx,yy):
    return (3,4,6)[len(xx)+len(yy)-2]


def symmetric(word, X, Y):
    n = len(word)+4+len(word)%2
    bound, top = 0, []
    for pairs in cuts(groups(X),groups(Y[::-1])):
        a,b = pairs[-1]
        if (b[0]-a[0])%n < 3+2*(len(a)+len(b)-2):
            pairs.pop()
        if not pairs:
            continue
        w = sum(price(a,b) for a,b in pairs)
        lower = (w-1)//2 - ((pairs[0][0][0]-pairs[0][1][0])%n == 1)
        if lower>bound:
            bound, top = lower,pairs
    if not top:
        return 0, [(j,0) for j in range(len(word))]
    value, steps = schedule(top,n)
    assert 2*value >= sum(price(*p) for p in top)-2
    walk = draw(word,steps)
    assert score(word,walk)>=bound
    return bound,walk


def thin(X,Y):
    """A spaced subset of X and just the paired sites of Y."""
    # For X take the first, third, ... from each two-step cluster.
    a = []
    for i in X:
        if not a or i-a[-1]>=4:
            a.append(i)
    return a,[g for g in groups(Y[::-1]) if len(g)==2]


def marked(word, centers, doubles):
    """All centers spaced by at least four. Doubles are in decreasing order."""
    n = len(word)+4+len(word)%2
    bound, top = 0,[]
    for pairs in cuts([(x,) for x in centers],doubles):
        gap = (pairs[-1][1][0]-pairs[-1][0][0])%n
        (x,),(y,z) = pairs[0]
        start = int((x-y)%n == 1)
        straight = [(1,x,y,z,"opening",2)]
        upright = [(1,x,y,z,"vertical opening",4)]
        shifted = [(1,x,y,y,"opening",3)]
        v = w = 2*len(pairs)-start-int(gap==3)
        u = 2*len(pairs)-1-start-int(gap==1)
        for (a,),(b,c) in pairs[1:]:
            e = (z-b)%n
            mx = word[x+1:x+2]=="H"
            v += int(mx and e==2 and word[z-1]=="H")
            w += int(e>=4 and z>0 and word[z-1]=="H")
            u += int(mx and word[y-1]=="H")
            straight.append((1,a,b,c,"double",2))
            upright.append((1,a,b,c,"pivot",4))
            shifted.append((1,a,z,b,"double",2*int(e==2)))
            x,y,z = a,b,c
        if gap == 1:
            # The unshifted last double would pass the other arm.
            straight.pop()
            upright.pop()
            v -= 3
            w -= 3
        for value,plan in ((v,straight),(w,upright),(u,shifted)):
            if value>bound:
                bound,top = value,plan
    walk = draw(word,top) if top else [(j,0) for j in range(len(word))]
    assert score(word,walk) >= bound
    return bound,walk


def candidate(word):
    X,Y = sample(word)
    m = len(X)
    if not m:
        return [(j,0) for j in range(len(word))]
    a,pairs = thin(X,Y)
    s = m-len(a)+2*(m-2*len(pairs))
    if "HH" not in word:
        x,y = m-len(a),len(pairs)
        w = 3*m*m-2*m*(x+y)+2*x*y
        if 50*w >= 69*m*(2*m-x-y):
            _,walk = symmetric(word,X,Y)
        else:
            assert x<y
            walk = fold(word,sorted(a+Y),X[0]%2)
        assert 100*(score(word,walk)+1) >= 69*m
    elif 55*s >= 2*m:
        bound,walk = symmetric(word,X,Y)
    else:
        yy = {i for g in pairs for i in g}
        clean = [i for i in a if i-1 not in yy and i+1 not in yy]
        if 1000*(len(a)-len(clean)) <= 207*m:
            walk = fold(word,sorted(clean+list(yy)),X[0]%2)
        else:
            j = len(word)-1
            f,forward = marked(word,a,pairs)
            g,back = marked(word[::-1],[j-i for i in a[::-1]],
                            [(j-z,j-y) for y,z in reversed(pairs)])
            walk = forward if f>=g else back[::-1]
    assert 1500*(score(word,walk)+5) >= 1003*m
    return walk
