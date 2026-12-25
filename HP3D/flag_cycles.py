"""Piecewise periodic positive flags, with arbitrary P counts at all ones."""

from math import lcm

from fold import diff, move, score, split
import guarded
import mixed_shift as previous
from overlap import passes
import profile_triples
import retained
import scales
import shells

LIMIT = 26
SCALE = 400000*lcm(*range(1, LIMIT+1))
REST = -37*(SCALE//1000)


def pieces(flags, limit=LIMIT):
    """Minimum number of pieces of period <= limit. Return half-open intervals."""
    if limit < 1:
        raise ValueError('Need a positive period bound')
    a = 0
    while a < len(flags):
        viable = list(range(1, limit+1))
        b = a+1
        while b < len(flags):
            left = [k for k in viable if k > b-a or flags[b-k] == flags[b]]
            if not left:
                break
            viable = left
            b += 1
        yield a, b, min(b-a, viable[0])
        a = b


def partition(word):
    return list(pieces([int(n > 0) for n in split(word)[1]]))


def prices(p, g):
    """Each pair is (credit per flag, extra credit per long)."""
    if 7*g <= p:
        return ((33*(SCALE//1000), 0),)
    f = max(62*g, 90*g-11*p, 100*g-16*p)
    if 28*p <= 100*g <= 45*p:
        f = max(f, (90 if 100*g >= 35*p else 80)*g)
    return tuple((SCALE//50000 - slope*f//(200*p), slope)
                 for slope in (9*(SCALE//16), -6*(SCALE//5)))


def scan(word):
    """Maximum signed surplus over disjoint periodic intervals of the flags."""
    gaps = split(word)[1]
    minimum = (len(gaps)+1).bit_length()
    flags = [int(m > 0) for m in gaps]
    ones, longs = [0], [0]
    dp, trace = [0], [None]
    best = [None]*(LIMIT+1)
    start = [0]*(LIMIT+1)
    for end, m in enumerate(gaps, 1):
        ones.append(ones[-1]+(m > 0))
        longs.append(longs[-1]+(m > 1))
        dp.append(dp[-1]+REST)
        trace.append(None)
        for p in range(1, min(LIMIT, end)+1):
            if end > p and flags[end-1] != flags[end-p-1]:
                start[p] = end-p
                best[p] = None
            a = end-max(minimum, p)
            if a < start[p]:
                continue
            menu = prices(p, ones[end]-ones[end-p])
            if best[p] is None:
                best[p] = [None]*len(menu)
            for i, (u, v) in enumerate(menu):
                prior = dp[a]-u*a-v*longs[a], a
                if best[p][i] is None or prior > best[p][i]:
                    best[p][i] = prior
                high, first = best[p][i]
                gain = high+u*end+v*longs[end]
                if gain > dp[end]:
                    dp[end] = gain
                    trace[end] = first, p
    spans = []
    end = len(gaps)
    while end:
        if trace[end] is None:
            end -= 1
        else:
            a, p = trace[end]
            spans.append((a, end, p))
            end = a
    return dp[-1], spans[::-1]


def strategy(word):
    h = word.count('H')
    if not h:
        return None
    cuts = partition(word)
    if len(cuts)*h.bit_length() <= h:
        return cuts
    value, spans = scan(word)
    if value < 0:
        return None
    cuts = []
    pos = 0
    for a, b, p in spans:
        if pos < a:
            cuts.append((pos, a, 0))
        cuts.append((a, b, p))
        pos = b
    if pos < h-1:
        cuts.append((pos, h-1, 0))
    return cuts


def new_class(word):
    return strategy(word) is not None


def covered(word):
    return new_class(word) or previous.covered(word)


def block(word, w, t):
    # profile_triples.block includes the guarded, strip and surface competitors.
    reverse = retained.guarded(word[::-1])
    return max((profile_triples.block(word, w, t), scales.upright(reverse[::-1])),
               key=lambda path: score(word, path))


def piece(word, indices, choose=block):
    """Compete at all admissible scales of this piece. Keep two terminal H's free."""
    h = len(indices)
    best = [(0, 0, j) for j in range(len(word))]
    high = 0
    a = (max(1, (h-1).bit_length())-1).bit_length()
    size = 512
    while size <= h:
        w = size >> max(3, a//2)
        t = max(1, min(size >> a, w//4))
        if w >= 2*t+6:
            path = scales.join(word, indices, size, lambda s: choose(s, w, t))
            value = score(word, path)
            if value > high:
                best, high = path, value
        size *= 2
    return best


def joined(word, choose=block, cuts=None):
    positions = [j for j, c in enumerate(word) if c == 'H']
    out = []
    for a, b, _ in partition(word) if cuts is None else cuts:
        first, stop = positions[a], positions[b-1]+1
        local = piece(word[first:stop], [j-first for j in positions[a:b]], choose)
        x, y, z = out[-1] if out else (0, 0, -1)
        gap = first-len(out)+1
        out.extend((x, y, z+j) for j in range(1, gap))
        shift = diff((x, y, z+gap), local[0])
        out.extend(move(p, shift) for p in local)
    x, y, z = out[-1] if out else (0, 0, -1)
    out.extend((x, y, z+j+1) for j in range(len(word)-len(out)))
    return out


def fast(word):
    cuts = strategy(word)
    if cuts is None:
        return previous.fast(word)
    if word.count('H') >= 273:
        direct = retained.direct(word)
        if passes(word, score(word, direct), (3, 4)):
            return direct
    path = previous.fast(word)
    if passes(word, score(word, path), (3, 4)) or word.count('H') < 512:
        return path
    return max((path, joined(word, cuts=cuts)), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
