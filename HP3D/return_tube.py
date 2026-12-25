"""Return isolated H's in a fixed-width prism. See RETURN_TUBE.md."""

from fold import ladder

UP = (0, 1, 0)


def triple(x, y, z, a, b):
    """Start at one extreme rail. Take the other after max(a,b) rises."""
    d = 1 if z == -2 else -1
    assert z in (0, -2) and min(a, b) >= 1
    if a > b:
        # Reverse the chain, keeping the end rail. Reflect the local level
        # and the transverse coordinate, so that signed differences stay legal.
        return [(X, 2*y+a-Y, -2-Z)
                for X, Y, Z in reversed(triple(x, y, z, b, a))]
    u, v = (x, y+1, z), (x, y+1, z+d)
    ramp = ([u if d == 1 else v] if a == 1 else ladder(a, u, v, UP))
    return ([(x, y, z)]+ramp+[(x, y, z+d)]
            +[(x, y+j, z+2*d) for j in range(b+1)])


def tube(letters):
    """Return from (0,0,0) to (1,0,0), excluding endpoints. Use y>=1."""
    if 'HH' in letters or len(letters) < 2:
        raise ValueError('Use at least two letters with no consecutive H')
    h = [i for i, a in enumerate(letters) if a == 'H']
    if len(h) < 3:
        return ladder(len(letters), (0, 1, 0), (1, 1, 0), UP)
    blocks = []
    saved = 0
    for i in range(2, len(h), 3):
        a, b = h[i-1]-h[i-2]-1, h[i]-h[i-1]-1
        start = h[i-2]-saved
        saved += min(a, b)+2
        blocks.append((start, h[i]+1-saved, a, b))
    n = len(letters)-saved
    cut = n//2
    # Leave one triple out to pay for a connecting ladder at the top.
    omit = max((j for j, (s, t, _, _) in enumerate(blocks) if s <= cut), default=0)
    blocks.pop(omit)

    def arm(x, items):
        path = []
        at, z = 0, 0
        for start, end, a, b in items:
            if end > cut:
                break
            path.extend((x, j, z) for j in range(at+1, start+1))
            path.extend(triple(x, start+1, z, a, b))
            z = -2-z
            at = end
        path.extend((x, j, z) for j in range(at+1, cut+1))
        return path

    first = arm(0, blocks)
    last = arm(1, ((n-t, n-s, b, a) for s, t, a, b in reversed(blocks)))
    assert first and last
    extra = len(letters)-len(first)-len(last)
    assert extra >= 3
    z, w = first[-1][2], last[-1][2]
    y = cut+1
    if z == w:
        turn = ladder(extra, (0, y, z), (1, y, w), UP)
    else:
        turn = ladder(extra-1, (0, y, -1), (1, y, -1), UP)
        if z == -2:
            turn.insert(0, (0, y, -2))
        else:
            turn.append((1, y, -2))
    return first+turn+last[::-1]


def direct(p, q, letters):
    """Use two free rows beyond a join. The depths are zero-based levels."""
    left = [] if p else [(0, 1, 0)]
    right = [] if q else [(1, 1, 0)]
    middle = tube(letters[1-p:len(letters)-1+q])
    return left+[(x, y+1, z) for x, y, z in middle]+right


def end(x, p, length):
    lead = [] if p else [(x, 1, 0)]
    a = length-len(lead)
    c = (x, 2, 0)
    if a >= 2:
        lead.extend(ladder(a, c, (x, 3, -1), UP))
    elif a:
        lead.append(c)
    return lead+[(x, 2, -1)]


def pair(p, q, letters, *, inside=False):
    """Put the two end H's side by side, optionally folding the middle."""
    i, j = letters.index('H'), letters.rindex('H')
    assert 0 < i < j < len(letters)-1 and 'HH' not in letters
    middle = letters[i+1:j]
    if len(middle) == 1:
        center = [(1, 2, -2)]
    elif inside:
        center = [(x, y+2, z-2) for x, y, z in tube(middle)]
    else:
        center = ladder(len(middle), (0, 3, -2), (1, 3, -2), UP)
    return end(0, p, i)+center+end(1, q, len(letters)-1-j)[::-1]
