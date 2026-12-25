"""S125. Extra contacts inside both caps and across solid H rectangles."""

import hook_credit
import ledger
from strip import Move, cap, mirror, path, score


def dense(word):
    """The linear density criterion, without making a decision about the ends."""
    sides = (word[::2], word[1::2])
    (n, a), (m, b) = sorted(((s.count("H"), sum(l == r == "H" for l, r in zip(s, s[1:])))
                             for s in sides), reverse=True)
    return a*b > 0 and 3*a*b >= n*b + m*a


def circle(word):
    """Choose the seam. Each appended P is removed after drawing."""
    counts = [word[p::2].count("H") for p in range(2)]
    m, n = sorted(counts)
    if m >= 2 and word[0] == word[-1] == "H":
        if n == m and m%4 == 1 and len(word)%2 == 0:
            return word
        if n > m and m%4 == 2 and counts[0] == m and len(word)%2 == 1:
            return word+"P"
    return word+"P"*(2+len(word)%2)


def end_options(ring, i, j, sign):
    """(ray used, distance to the interior H), or the plain U."""
    yield 0, 0
    n = len(ring)
    length = (sign*(j-i))%n
    for bit, site, step in ((1,i,sign), (2,j,-sign)):
        for t in range(3, length-1, 2):
            if ring[(site+step*t)%n] == "H":
                yield bit, t
                break


def end_path(length, option):
    bit,t = option
    if not bit:
        return cap(length)
    a,h = (t-1)//2, (length-t)//2
    assert a and h
    p = path((0,0), (-a,0), (-a,1), (0,1), (0,h), (1,h), (1,0))
    return p if bit == 1 else mirror([(0,0)]+p)[-2::-1]


def rectangle(t):
    """Consume t paired advances of two on consecutive H sites."""
    assert t >= 4
    k = t % 2
    left = [(0,1)] if k else []
    for r in range(k,t,2):
        left.extend([(-1,r),(-1,r+1),(0,r+1),(0,r+2)])
    if k:
        left.append((0,t+1))
    return Move(left, mirror(left), 3, "solid")


def cuts(ring, forward):
    sites = [i for i,c in enumerate(ring) if c == "H"]
    size = sum(i%2 != forward for i in sites)
    for k in range(len(sites)):
        order = sites[k:]+sites[:k]
        left = [i for i in order[:size] if i%2 == forward]
        right = [i for i in order[size:][::-1] if i%2 != forward]
        if left:
            yield list(zip(left,right))


def steps(ring, pairs):
    """Usable transitions, combining only runs of at least four solid pairs."""
    n = len(ring)
    j = 0
    while j+1 < len(pairs):
        k = j
        while k+1 < len(pairs):
            x,y = pairs[k]
            if (pairs[k+1] != ((x+2)%n,(y-2)%n) or
                    ring[(x+1)%n] != "H" or ring[y-1] != "H"):
                break
            k += 1
        if k-j >= 4:
            yield k-j, None
            j = k
            continue
        x,y = pairs[j]
        a,b = pairs[j+1]
        d,e = (a-x)%n, (y-b)%n
        lh,rh = hook_credit.split(ring,x,d,1),hook_credit.split(ring,y,e,-1)
        yield 1, (d,e,ledger.mark(ring,x,a,1),ledger.mark(ring,y,b,-1),lh,rh)
        j += 1


def schedule(ring, pairs):
    """Best of the guaranteed moves. Scores throughout refer to the cycle."""
    n = len(ring)
    i,j = pairs[0]
    states = {3-bit: (int((i-j)%n > 1)+int(bit != 0), (bit,t))
              for bit,t in end_options(ring,i,j,-1)}
    for count,step in steps(ring,pairs):
        if step is None:
            value,trace = (states[3] if count%2 == 0 else
                           max(states.values(), key=lambda item:item[0]))
            states = {3:(value+3*count-2-count%2,(trace,step,count))}
            continue
        _,_,a,b,lh,rh = step
        bits = int(lh>0)+2*int(rh>0)
        nxt = {}
        for f,(value,trace) in states.items():
            for g,extra,code in hook_credit.options(a,b,f,bits):
                offer = value+1+extra
                if g not in nxt or offer > nxt[g][0]:
                    nxt[g] = offer,(trace,step,code)
        states = nxt
    i,j = pairs[-1]
    return max(((v-int((j-i)%n == 1)+int(bit != 0),trace,(bit,t))
                for bit,t in end_options(ring,i,j,1)
                for f,(v,trace) in states.items() if f&bit == bit),
               key=lambda item:item[0])


def draw(ring, first, result):
    _,trace,close = result
    moves = []
    while len(trace) == 3:
        trace,step,code = trace
        if step is None:
            moves.append(rectangle(code))
        elif isinstance(code,tuple):
            d,e,_,_,lh,rh = step
            moves.append(hook_credit.draw(d,e,code,lh,rh))
        else:
            moves.append(ledger.draw(step[0], step[1], code))
    n = len(ring)
    vertices = [None]*n
    i,j = first
    vertices[i] = (0,0)
    for k,(x,y) in enumerate(end_path((i-j)%n, trace),1):
        vertices[(i-k)%n] = x,-y
    for move in reversed(moves):
        a,b = vertices[i]
        for direction,site,points in ((1,i,move.left),(-1,j,move.right)):
            for k,(x,y) in enumerate(points,1):
                vertices[(site+direction*k)%n] = a+x,b+y
        i,j = (i+len(move.left))%n,(j-len(move.right))%n
    a,b = vertices[i]
    for k,(x,y) in enumerate(end_path((j-i)%n, close),1):
        vertices[(i+k)%n] = a+x,b+y
    return vertices


def fold(word):
    ring = circle(word)
    if "P" not in ring:
        k = len(ring)//2
        return path((0,-1),(0,k-1),(1,k-1),(1,0))
    best = None
    for parity in (0,1):
        for pairs in cuts(ring,parity):
            result = schedule(ring,pairs)
            if best is None or result[0] > best[0]:
                best,first = result,pairs[0]
    if best is None:
        return [(i,0) for i in range(len(word))]
    walk = draw(ring,first,best)[:len(word)]
    assert score(word,walk) >= best[0] + int(len(word)==len(ring))
    return walk
