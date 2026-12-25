"""Average over cyclic reflections using at most two contiguous strips."""

from collections import Counter
from functools import cache
from itertools import accumulate

from fold import diff, move, split, score
from row_offsets import across, inside, opposing, width, size, RATIO, passes, upper
import row_offsets
import shells
import side_ports


@cache
def step(a, b, p, count, delta):
    x = p*(width(b)-width(a))+delta
    if not -count-1 <= x <= count:
        return None
    return inside(b, p)+across(a, b, p, delta)+width(b)


@cache
def pair(low, high, band=1):
    """Geometric edge payment, with equal translations at both boundaries.

    A cell contains transitions (previous label, entering label, incoming P
    length). Phase zero first. The integer state is U minus L.
    """
    if len(low) != len(high) or len(low) % 2 or band < 1:
        raise ValueError('Use equal even lengths and positive band')
    states = {0: 0}
    for t, ((a, b, h), (c, d, k)) in enumerate(zip(low, reversed(high))):
        nxt = {}
        for start, val in states.items():
            for cross in range(-band, band+1):
                left = step(a, b, t % 2, h, start-cross)
                if left is None:
                    continue
                for stop in range(-band, band+1):
                    right = step(c, d, 1-t % 2, k, stop-cross)
                    if right is None:
                        continue
                    gain = left+right-1+opposing(b, d, cross, False)
                    gain += opposing(b, c, stop, True)-width(b)-width(c)+1
                    nxt[stop] = max(nxt.get(stop, -1), val+gain)
        states = nxt
    return states[0]


def cells(gaps, labels, length, band=1):
    if not labels or length < 2 or length % 2 or len(labels) % length:
        raise ValueError('Need complete cells of a common even length')
    h = list(accumulate([0]+[size(j) for j in labels]))
    if h[-1] != len(gaps)+1:
        raise ValueError('Wrong population')
    # A dummy previous label and incoming gap for the very first transition.
    records = [(labels[i-1], j, min(2*band+1, gaps[h[i]-1]) if i else 0)
               for i, j in enumerate(labels)]
    return h, [tuple(records[i:i+length]) for i in range(0, len(labels), length)]


def reserve(length):
    return 1+(side_ports.GUARD+2+3*length)//(3*length)


def span(a, b, length):
    """Keep cells [lo,lo+t) and [hi-t,hi), using the rest to connect."""
    g = reserve(length)
    t = max(0, (b-a-2*g-2)//2)
    return a+g, b-g, t


def payment(data, a, b, band=1):
    lo, hi, t = span(a, b, len(data[0]))
    return sum(pair(data[lo+j], data[hi-1-j], band) for j in range(t))


def average_split(data, band=1, *, kernel=pair):
    """Find a cyclic reflection attaining at least the untrimmed mean."""
    n = len(data)
    lo, hi = 1, n+1
    while hi-lo > 1:
        mid = (lo+hi)//2

        def subtotal(l, r):
            window = Counter(data[l-1:r-1])
            total = 0
            for i, a in enumerate(data):
                total += sum(v*kernel(a, b, band) for b, v in window.items())
                window[data[(r-2-i) % n]] -= 1
                window[data[(l-2-i) % n]] += 1
            return total

        if subtotal(lo, mid)*(hi-mid) >= subtotal(mid, hi)*(mid-lo):
            hi = mid
        else:
            lo = mid
    return lo


def choose(data, band=1):
    n = len(data)
    candidates = range(1, n+1) if n < 256 else (average_split(data, band), n)
    return max((payment(data, 0, k, band)+payment(data, k, n, band), k)
               for k in candidates)


def expectation(data, band=1):
    """Numerator of the full product estimate before boundary losses. Divide by 2n."""
    count = Counter(data)
    return sum(na*nb*pair(a, b, band) for a, na in count.items() for b, nb in count.items())


@cache
def cap(k):
    return next(i for i in range(723) if size(i) == k)


def part(labels, h, length, a, b):
    lo, hi, t = span(a, b, length)
    if not t:
        return None
    i, j, u, v = (x*length for x in (lo, lo+t, hi-t, hi))
    # Central replacement has 4r rows and ends with the predecessor of u.
    center = h[u-1]-h[j]
    r = 1+(center-9)//12
    top = cap(center-3*(4*r-2))
    mid = [0]*(4*r-2)
    mid.insert(2*r-1, top)
    plan = [0]+labels[i-1:j]+mid+labels[u-1:v]+[0]
    return h[i-1]-3, h[v]+3, plan


def direct(word, labels, length, band=1, *, zero=False):
    """Fold H's covered by the specified labels, including arbitrary P tails."""
    labels = list(labels)
    points = [i for i, c in enumerate(word) if c == 'H']
    gaps = split(word)[1]
    h, data = cells([0]*len(gaps) if zero else gaps, labels, length, band)
    value, k = choose(data, band)
    out = []
    for a, b in ((0, k), (k, len(data))):
        if a == b:
            continue
        start, stop = points[h[a*length]], points[h[b*length]-1]+1
        piece = part(labels, h, length, a, b)
        if piece is None:
            path = [(0, 0, z) for z in range(stop-start)]
        else:
            p, q, plan = piece
            _, _, offsets = side_ports.fixed(gaps[p:q-1], plan, band)
            strip = side_ports.build(gaps[p:q-1], plan, offsets)
            path = side_ports.arms(strip, points[p]-start, stop-1-points[q-1])
        x, y, z = out[-1] if out else (0, 0, -1)
        dist = start-len(out)+1
        out.extend((x, y, z+r) for r in range(1, dist))
        shift = diff((x, y, z+dist), path[0])
        out.extend(move(v, shift) for v in path)
    x, y, z = out[-1]
    out.extend((x, y, z+i+1) for i in range(len(word)-len(out)))
    return value, k, out


def best_counts(gaps, length, band=1, labels=None):
    """Exact product search for fixed cell length and band. Very large degree.

    Optionally restrict the ordinary alphabet. Return (margin, row labels),
    maximizing 8 times the ordered pair sum minus n times the required
    charge and safety margin, divided by n. Return None on infeasibility.
    """
    from fractions import Fraction
    import lookahead
    if length < 2 or length % 2 or band < 1:
        raise ValueError('Need an even cell length and positive band')
    h = len(gaps)+1
    shapes = lookahead.catalogue()
    menu = tuple(range(len(shapes)) if labels is None else labels)
    flags = ''.join('1' if x else '0' for x in gaps)
    weight = 22*flags.count('1')+9*('0'+flags).count('01')+9*sum(x >= 2 for x in gaps)

    @cache
    def options(p, prev, left):
        if left == 0:
            return [(p, ())]
        count = min(2*band+1, gaps[p-1]) if p and p < h else 0
        out = []
        for j in menu:
            k, _, allowed, _ = shapes[j]
            if p+k+3*(left-1) > h:
                continue
            if int(flags[p:p+k-1][::-1], 2) in allowed:
                record = (prev, j, count)
                for t, suffix in options(p+k, j, left-1):
                    out.append((t, (record,)+suffix))
        return out

    # Keep the first cell separate until the closing predecessor is known.
    dp = [dict() for _ in range(h+1)]
    for t, first in options(0, 0, length):
        dp[t][first, first[-1][1], ()] = [r[1] for r in first]
    for i in range(1, h):
        for (first, prev, hist), order in dp[i].items():
            for t, cell in options(i, prev, length):
                counts = Counter(dict(hist))
                counts[cell] += 1
                dp[t][first, cell[-1][1], tuple(sorted(counts.items()))] = (
                    order+[r[1] for r in cell])
    winner = None
    for labels0 in dp[h].values():
        _, data = cells(gaps, labels0, length, band)
        n = len(data)
        margin = Fraction(8*expectation(data, band), n)+weight-76*h-n
        if winner is None or margin > winner[0]:
            winner = margin, labels0
    return winner


TYPES = ((66, 55, 52, 79), (52, 62, 81, 79))
TABLE = ((318, 315), (315, 322))
MINIMUM = (213, 181)


def packet(bits, j):
    """A block of 36 flags with one unrestricted outgoing flag per row."""
    import lookahead
    if len(bits) != 36:
        return False
    p = 0
    for a in TYPES[j]:
        k, _, masks, _ = lookahead.catalogue()[a]
        if int(bits[p:p+k-1][::-1], 2) not in masks:
            return False
        p += k
    return True


def match(word):
    gaps = split(word)[1]
    flags = ''.join('1' if x else '0' for x in gaps)
    total = 22*flags.count('1')+9*('0'+flags).count('01')+9*sum(x >= 2 for x in gaps)
    for rev, bits in enumerate((flags, flags[::-1])):
        for p in range(min(36, len(bits)-35)):
            n = (len(bits)-p)//36
            choices = []
            for i in range(p, p+36*n, 36):
                block = bits[i:i+36]
                can = tuple(j for j in (0, 1) if packet(block, j))
                if not can:
                    break
                choices.append(can)
            else:
                for types in ([min(c) for c in choices], [max(c) for c in choices]):
                    a, b = types.count(0), types.count(1)
                    prod = 318*a*a+630*a*b+322*b*b
                    if 8*prod+n*total >= n*n*(76*36+1):
                        return bool(rev), p, types
    return None


def blocks(word, data):
    rev, offset, types = data
    s = word[::-1] if rev else word
    points = [i for i, x in enumerate(s) if x == 'H']
    a, b = points[offset], points[offset+36*len(types)-1]
    labels = [j for t in types for j in TYPES[t]]
    _, _, path = direct(s[a:b+1], labels, 4, zero=True)
    x, y, z = path[0]
    before = [(x, y, z-i) for i in range(a, 0, -1)]
    x, y, z = path[-1]
    path = before+path+[(x, y, z+i) for i in range(1, len(s)-b)]
    return path[::-1] if rev else path


def covered(word):
    return match(word) is not None or row_offsets.covered(word)


def fast(word):
    data = match(word)
    if data is None:
        return row_offsets.fast(word)
    path = blocks(word, data)
    if passes(word, score(word, path), (3, 4)):
        return path
    return max((path, row_offsets.fast(word)), key=lambda w: score(word, w))


def solve(word):
    path = fast(word)
    val = score(word, path)
    if passes(word, val, (3, 4)) or (not covered(word) and passes(word, val, RATIO)):
        return path
    return shells.exact(word)


def solve_counts(word, length, band=1, labels=None):
    """Optional full histogram theorem. The practical solve uses just two types."""
    if 'H' not in word:
        return solve(word)
    result = best_counts(split(word)[1], length, band, labels)
    if result is None or result[0] < 0:
        return solve(word)
    _, _, path = direct(word, result[1], length, band)
    if passes(word, score(word, path), (3, 4)):
        return path
    path = fast(word)
    if passes(word, score(word, path), (3, 4)):
        return path
    return shells.exact(word)
