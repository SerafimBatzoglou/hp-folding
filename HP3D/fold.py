"""Self-avoiding HP folds on the FCC lattice in A3 coordinates."""
O = (0, 0, 0)
UNITS = (O, (1, 0, 0), (0, 1, 0), (0, 0, 1))
STEPS = frozenset((a-d, b-e, c-f) for a,b,c in UNITS for d,e,f in UNITS if (a,b,c) != (d,e,f))


def move(p, v, i=1):
    return tuple(x+i*y for x, y in zip(p, v))


def diff(p, q):
    return tuple(x-y for x, y in zip(p, q))


def ladder(m, a, b, u):
    """Two rays from a and b with common step u, oriented from a to b."""
    if m < 2:
        raise ValueError('Two or more polar beads required')
    k = m//2
    first = second = k
    if m % 2:
        if diff(move(a, u), b) in STEPS:
            first += 1
        elif diff(a, move(b, u)) in STEPS:
            second += 1
        else:
            raise ValueError('No diagonal')
    return [move(a, u, i) for i in range(first)] + [move(b, u, i) for i in reversed(range(second))]


def gap(m, one, a, b, u):
    return [] if m == 0 else [one] if m == 1 else ladder(m, a, b, u)


def split(s):
    if any(x not in 'HP' for x in s):
        raise ValueError("Use H and P")
    h = [i for i, x in enumerate(s) if x == 'H']
    if not h:
        return len(s), [], 0
    return h[0], [j-i-1 for i, j in zip(h, h[1:])], len(s)-1-h[-1]


def bridge(p, q, m):
    x,y,z = p
    if z != q[2]:
        # Vertical edge, exposed at the left (or right in the thin fold).
        d = -1 if x == 0 else 1
        a, b = (x+d,y,z), (x+d,y,z+1)
        return gap(m, b if d == -1 else a, a, b, (d,0,0))
    # The right-hand turn inside a layer.
    a, b = (x+1,y,z), (x+1,q[1],z)
    return gap(m, (x+1,0,z), a, b, (1,0,0))


def trim(s, hpos, gaps, prefix):
    # The last polar tail is routed as part of a gap to a dummy H.
    out = list(prefix)
    for pos, block in zip(hpos, gaps):
        out.append(pos)
        out.extend(block)
        if len(out) >= len(s):
            return out[:len(s)]
    raise ValueError('Insufficient layers')


def thin(s, first=0):
    """Three-site cross sections with the central pivot at one end."""
    lead, runs, tail = split(s)
    if lead == len(s):
        return [(i,0,0) for i in range(len(s))]
    hpos = []
    for z in range(len(runs)//3+2):
        trip = [(1,0,z),(0,1,z),(0,0,z)]
        hpos.extend(trip[::-1] if (z+first) % 2 else trip)
    prefix = [(hpos[0][0],0,-j) for j in range(lead,0,-1)]
    blocks = []
    for m, p, q in zip(runs+[tail], hpos, hpos[1:]):
        z = p[2]
        if z != q[2]:
            detour = bridge(p, q, m)
        elif max(p[0], q[0]) == 1:
            detour = gap(m,(1,1,z),(1,1,z),(0,2,z),(0,1,0))
            if p[1]:
                detour.reverse()
        else:
            detour = gap(m,(-1,1,z),(-1,1,z),(-1,2,z),(-1,0,0))
            if p[1]:
                detour.reverse()
        blocks.append(detour)
    return trim(s, hpos, blocks, prefix)


# Outward coordinates (x,l) in a side. A and C are the extra sites.
POINTS = {'X':(0,0), 'Y':(1,0), 'Z':(2,0), 'A':(1,1), 'C':(2,1),
          'L':(0,1), 'R':(3,1)}
FULL = ('XYACZ', 'XAYCZ', 'XACYZ')
SINGLE = ('XAYZ', 'XYCZ')
EMPTY = 'XYZ'


def mirror(p):
    x, l = p
    return 2-x+l, l


def orient(ph, p, z):
    x, l = mirror(p) if ph >= 2 else p
    return (2-x, 1+l, z) if ph in (1,2) else (x,-l,z)


def choose(w):
    for i in range(3):
        if not (w[i] or w[i+1]):
            return FULL[i]
    if all(w[:3]):
        return EMPTY
    return SINGLE[int(bool(w[1] and w[2]))]


def route(word, w):
    """Polar paths inside a side. Local coordinates (x,l) have positive diagonals."""
    if word in ('XYCZ','XYCRZ','XAYCRZ','XYACRZ'):
        reflected = word[::-1].translate(str.maketrans('XZACLR','ZXCARL'))
        return [[mirror(p) for p in reversed(r)]
                for r in reversed(route(reflected, w[:len(word)-1][::-1]))]
    out = []
    for a, b, m in zip(word, word[1:], w):
        if m == 0:
            out.append([])
            continue
        # Entrance for a one-bead gap, then the two lanes and the step.
        if word == EMPTY:
            t = 0 if a == 'X' else 2
            spec = ((1 if t == 0 else 2,1), (t,1), (t+1,1), (0,1))
        elif a+b == 'LA':
            spec = (1,2),(0,2),(1,2),(0,1)
        elif a+b == 'XA':
            spec = (0,1),(0,1),(1,2),(-1,0)
        elif a+b == 'CZ':
            spec = (3,1),(3,2),(3,1),(1,0)
        elif a+b == 'AC':
            t = 2 if word in (FULL[2], 'XLACYZ') else 1
            spec = (2,2),(t,2),(t+1,2),(0,1)
        elif word in ('XAYZ','XLAYZ') and a+b == 'AY':
            spec = (2,1),(2,2),(2,1),(1,0)
        elif word in ('XAYZ','XLAYZ') and a+b == 'YZ':
            spec = (2,1),(2,1),(3,1),(0,1)
        else:
            raise ValueError((word, w))
        # Convert local coordinates so positive l points along negative y.
        p = gap(m, *((x,-l,0) for x,l in spec))
        out.append([(x,-y) for x,y,_ in p])
    return out


def wide(s, rule=None):
    lead, runs, tail = split(s)
    if lead == len(s):
        return [(i,0,0) for i in range(len(s))]
    gs = runs+[tail]+[0]*16
    pos, blocks = [], []
    side = start = 0
    while start <= len(runs)+1:
        ph, z = side % 4, side//2
        word = choose(gs[start:start+5]) if rule is None else rule(gs, start, side)
        ps = [orient(ph, POINTS[c], z) for c in word]
        if pos:
            blocks.append(bridge(pos[-1], ps[0], gs[start-1]))
        pos.extend(ps)
        for r in route(word, gs[start:start+len(word)-1]):
            blocks.append([orient(ph, p, z) for p in r])
        start += len(word)
        side += 1
    prefix = [(0,0,-i) for i in range(lead,0,-1)]
    return trim(s, pos, blocks, prefix)


def score(s, walk):
    if len(s) != len(walk) or len(walk) != len(set(walk)):
        raise ValueError("Length or self-avoidance failure")
    if any(diff(x,y) not in STEPS for x,y in zip(walk,walk[1:])):
        raise ValueError("Backbone not connected")
    h = {p for x,p in zip(s,walk) if x == 'H'}
    return sum(move(p,d) in h for p in h for d in STEPS)//2-sum(
        a == b == 'H' for a,b in zip(s, s[1:]))


def fold(s):
    choices = (thin(s), thin(s,1), wide(s), list(reversed(wide(s[::-1]))))
    return max(choices, key=lambda w: score(s, w))
