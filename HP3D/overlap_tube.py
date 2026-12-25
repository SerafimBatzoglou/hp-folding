"""Overlapping triples on three lines per arm. See OVERLAP_TUBE.md."""

from fold import ladder
from return_tube import UP


def triple(x, y, z, a, b):
    """Connect extremes through an H one level higher when moving toward -2."""
    assert z in (0, -2) and min(a, b) >= 1
    shift = int(z == 0)
    height = max(a, b)+shift
    if a > b:
        return [(X, 2*y+height-Y, -2-Z)
                for X, Y, Z in reversed(triple(x, y, z, b, a))]
    u = (x, y+1, z)
    v = (x, y+shift+1, -1)
    detour = [u] if a == 1 else ladder(a, u, v, UP)
    return ([(x, y, z)]+detour+[(x, y+shift, -1)]
            +[(x, y+shift+t, -2-z) for t in range(b+1)])


def arm(x, positions, n, rail=0):
    path = [(x, t, rail) for t in range(1, positions[0]+2)]
    for i in range(0, 2*n, 2):
        a, b, c = positions[i:i+3]
        path.extend(triple(*path[-1], b-a-1, c-b-1)[1:])
    return path


def heights(positions, rail=0):
    ans = [positions[0]+1]
    for i in range(0, len(positions)-2, 2):
        a, b, c = positions[i:i+3]
        ans.append(ans[-1]+max(b-a, c-b)-((i//2+int(rail == -2)) % 2))
    return ans


def close(first, last, count):
    """Connect two arm tips with count unused letters."""
    if first[1] > last[1]:
        return close(last, first, count)[::-1]
    x, y, z = first
    _, h, w = last
    extra = count-(h-y)
    assert extra >= 1
    if z != w and extra < 3:
        assert h > y and (extra == 2 or z == 0)
        if extra == 2:
            return ([(x, j, z) for j in range(y+1, h+1)]
                    +[(x, h, -1), (x, h, w)])
        return [(x, j, z) for j in range(y+1, h)]+[(x, h, -1), (x, h, w)]
    rise = [(x, j, z) for j in range(y+1, h+1)]
    if z == w:
        if extra == 1:
            return rise+[(0, h+1, z)]
        return rise+ladder(extra, (x, h+1, z), (1-x, h+1, z), UP)
    middle = ladder(extra-1, (x, h+1, -1), (1-x, h+1, -1), UP)
    if z == -2:
        middle.insert(0, (x, h+1, -2))
    else:
        middle.append((1-x, h+1, -2))
    return rise+middle


def tube(letters, *, rail=0):
    """Join (0,0,rail) to (1,0,rail) on either extreme of the prism."""
    assert rail in (-2, 0)
    if 'HH' in letters or len(letters) < 2:
        raise ValueError('Use at least two letters with no consecutive H')
    left = [i for i, c in enumerate(letters) if c == 'H']
    if len(left) < 5:
        return ladder(len(letters), (0, 1, rail), (1, 1, rail), UP)
    if not len(left) % 2:
        left.pop()
    m = len(left)//2
    right = [len(letters)-1-i for i in reversed(left)]
    a, b = heights(left, rail), heights(right, rail)
    if a[0] > b[m]:
        low = []
        high = arm(1, right, m-1, rail)
    elif b[0] > a[m]:
        low = arm(0, left, m-1, rail)
        high = []
    else:
        i = next(t for t in range(m) if a[t+1] >= b[m-t-1])
        low = arm(0, left, i, rail)
        high = arm(1, right, m-i-1, rail)
    start = low[-1] if low else (0, 0, rail)
    end = high[-1] if high else (1, 0, rail)
    join = close(start, end, len(letters)-len(low)-len(high))
    return low+join+high[::-1]
