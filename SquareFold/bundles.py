"""S75. Fill all slots between base rungs, including both ends of a cut."""

from hook_credit import split, draw as detour
from marked import inventory
from sparse import realize
from strip import Move, link, mirror, path, score, switch, zig


def align(a, b, n):
    """Maximize two per pair plus one for matching short/long advances."""
    if not a or not b:
        return 0, []
    if min(len(a), len(b)) == 1:
        return 2, [(a[0], b[0])]
    # pref[i,j] is a best endpoint in a[:i], b[:j].
    pref = [[(0, -1, -1)] * (len(b)+1) for _ in range(len(a)+1)]
    exact = {}
    for i, u in enumerate(a):
        short = i > 0 and (u-a[i-1]) % n == 2
        for j, v in enumerate(b):
            close = j > 0 and (b[j-1]-v) % n == 2
            best = pref[i][j]
            # A long advance on each side.
            z, l, r = pref[i-short][j-close]
            if z:
                best = max(best, (z+1, l, r))
            # A short advance on each side.
            if short and close:
                best = max(best, (exact[i-1, j-1][0]+1, i-1, j-1))
            z, l, r = best
            exact[i,j] = z+2, l, r
            pref[i+1][j+1] = max(pref[i+1][j], pref[i][j+1], (z+2, i, j))
    value, i, j = pref[-1][-1]
    pairs = []
    while i >= 0:
        pairs.append((a[i], b[j]))
        _, i, j = exact[i,j]
    return value, pairs[::-1]


def groups(arc, parity, good):
    base, slots = [], [[]]
    for i in arc:
        if i%2 == parity:
            base.append(i)
            slots.append([])
        elif i in good:
            slots[-1].append(i)
    return base, slots


def cuts(w):
    circle, x, y = inventory(w)
    if not y:
        return
    n, m = len(circle), len(y)
    hs = [i for i, letter in enumerate(w) if letter == "H"]
    good = {i for i in hs if circle[i-1] == circle[i+1] == "P"}
    for shift in range(len(hs)):
        row = hs[shift:] + hs[:shift]
        left, a = groups(row[:m], x[0]%2, good)
        right, b = groups(reversed(row[m:]), y[0]%2, good)
        assert len(left) == len(right)
        pairs = []
        for k in range(len(a)):
            if a[k] and b[k]:
                pairs.extend(align(a[k], b[k], n)[1])
            if k < len(left):
                pairs.append((left[k], right[k]))
        yield pairs


def schedule(circle, pairs, *, trace=None):
    """Alternate a bonus and a reset on switches and equal-type even moves."""
    n = len(circle)
    initial = sum(abs(i-j) > 1 for i,j in pairs)
    # Between consecutive toggles preserve the state, using just the promise.
    values = [initial, initial]
    moves = []
    phase = 0
    for (i,j), (k,l) in zip(pairs, pairs[1:]):
        d, e = (k-i)%n, (j-l)%n
        if d%2:
            assert e%2 and min(d,e) >= 3
            values[phase] += 2
            if trace is not None:
                moves.append(square(d,e) if phase == trace else switch(d,e))
            phase ^= 1
        elif min(d,e) == 2 and d != e:
            start, end, step = (i,k,1) if d > 2 else (j,l,-1)
            values[phase] += circle[(end-step)%n] == "H"
            values[1-phase] += circle[(start+step)%n] == "H"
            if trace is not None:
                moves.append(link(d,e,3 if phase == trace else 0))
        else:
            a, b = split(circle,i,d,1), split(circle,j,e,-1)
            bits = int(bool(a)) + 2*int(bool(b))
            if bits:
                bonus = 3 if bits == 3 else 1
                values[0] += bonus
                values[1] += bonus
                if trace is not None:
                    moves.append(detour(d,e,(bits,bits if phase == trace else 0),a,b))
            else:
                values[phase] += 1
                if d == e == 2 and circle[i+1] == circle[j-1] == "H":
                    values[1-phase] += 1
                if trace is not None:
                    moves.append(zig(d,e) if phase == trace else link(d,e,0))
                phase ^= 1
    return values, moves


def square(d, e):
    def low(gap):
        t = (gap-1)//2
        return path((0,0), (-t,0), (-t,1), (0,1))
    return Move(low(d), mirror(low(e)), 0, "square")


def plan(w):
    circle = inventory(w)[0]
    best, pairs, which = -1, [], 0
    for candidate in cuts(w):
        values, _ = schedule(circle, candidate)
        if max(values) > best:
            best, pairs, which = max(values), candidate, values.index(max(values))
    if not pairs:
        return 0, [], []
    values, moves = schedule(circle, pairs, trace=which)
    assert values[which] == best
    return best, pairs, moves


def bundled(w):
    value, pairs, moves = plan(w)
    if not pairs:
        return [(i,0) for i in range(len(w))]
    walk = realize(len(w), pairs, moves)
    assert score(w,walk) >= value
    return walk
