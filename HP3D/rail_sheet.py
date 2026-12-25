"""Select H subchains and two-column traversals in a thick sheet."""
from fractions import Fraction as F

from contract import scan
from fold import gap, move, score, split
import guard_gain
from guard_gain import RATIO, passes, upper
from ridge_slots import allowance
import shells
from thick import level, seam, side_gap
import ladder_returns

# The last five tiles are optional, see SPAN_RAIL.md.
HOLES = {'S': b'\1', 'D': b'\0', 'X': b'\0\0', 'Y': b'\1\1', 'Z': b'\1\0',
         'Q': b'\0\1', 'R': b'\0\0', 'T': b'\0\0\0', 'U': b'\0\0\1', 'V': b'\0\0\1'}
SIZE = {k: 2*len(bits)-sum(bits) for k, bits in HOLES.items()}
SCALE = 256
PRICES = (2, 3, 4, 6, 8, 10, 13, 16)


def rates(p):
    """Tangent at hole fraction p/16 in units of 1/256 contact."""
    assert 0 <= p <= 16
    return 1088-p*p, 960-64*p+p*p


def plan(word, p, *, spans=False):
    """Optimize the tangent. Each record is (value, (previous link, type, start, end))."""
    keep, cost = rates(p)
    ends = [{} for _ in word]
    far = {}
    across = None
    starts = [None]*len(word) if spans else []
    span = None
    winner = (0, None)

    def save(store, state, record):
        if state not in store or record[0] > store[state][0]:
            store[state] = record

    def append(kind, first, last, free, rebate, prior):
        mask = HOLES[kind]
        val, link = prior
        weight = keep*SIZE[kind]-cost*sum(mask)+SCALE*(rebate+(kind == 'Y'))
        save(ends[last], (free, mask[-1]), (val+weight, (link, kind, first, last)))

    for i, letter in enumerate(word):
        if i >= 3:
            for state, record in ends[i-3].items():
                save(far, state, record)
            if spans and starts[i-3] is not None:
                if span is None or starts[i-3][0] > span[0][0]:
                    span = starts[i-3], i-3
        if i >= 2 and word[i-2] == 'H':
            prev = max(ends[i-3].values(), key=lambda x: x[0], default=(0, None)) if i >= 3 else (0, None)
            if across is None or prev[0] > across[0][0]:
                across = prev, i-2
        if letter != 'H':
            continue
        pair = word.startswith('HH', i)
        triple = pair and word.startswith('HHH', i)

        def start(length, free, hole, old):
            positive = int(length > 0)
            if free or length <= 1:
                append('S', i, i, not positive, hole+positive, old)
            if pair and free:
                append('D', i, i+1, not positive, positive, old)
            if spans and free:
                item = old[0]+SCALE*positive, old[1]
                if starts[i] is None or item[0] > starts[i][0]:
                    starts[i] = item
            if pair and positive:
                append('Y', i, i+1, False, 1+hole, old)
                if triple:
                    append('Z', i, i+2, False, 1+hole, old)

        start(0, True, 0, (0, None))
        for length, stored in ((0, ends[i-1] if i else {}),
                               (1, ends[i-2] if i >= 2 else {}), (2, far)):
            for (free, hole), old in stored.items():
                start(length, free or not length, hole, old)
        if triple and across is not None:
            old, first = across
            append('X', first, i+2, False, 1, old)
        if spans:
            # A single intervening bead may be a relabeled H.
            if i >= 2 and starts[i-2] is not None and pair:
                append('Q', i-2, i+1, False, 1, starts[i-2])
                if triple:
                    append('R', i-2, i+2, False, 1, starts[i-2])
            if triple and span is not None:
                old, first = span
                if word.startswith('HHHH', i):
                    append('U', first, i+3, False, 1, old)
                    if word.startswith('HHHHH', i):
                        append('T', first, i+4, False, 1, old)
                if i+4 < len(word) and word[i+4] == 'H':
                    append('V', first, i+4, False, 2, old)
        winner = max(winner, *ends[i].values(), key=lambda row: row[0])

    val, link = winner
    tiles = []
    while link is not None:
        link, kind, first, end = link
        tiles.append((kind, first, end))
    tiles.reverse()
    return val, tiles


def counts(tiles):
    holes = b''.join(HOLES[k] for k, _, _ in tiles)
    n = 2*len(holes)-sum(holes)
    a = sum((k in 'XQRTUV')+(k == 'V') for k, _, _ in tiles)
    a += sum(left[2]+1 < right[1] for left, right in zip(tiles, tiles[1:]))
    return n, a, holes


def lower(tiles):
    n, a, holes = counts(tiles)
    if not n:
        return F(0)
    B = sum(holes)
    return F(17*n-15*B, 4)+a+ladder_returns.pairs(holes)+F(2*B*B, len(holes))


def spanning(kind, left, right, q, w):
    """Q,R and the three-column spans of SPAN_RAIL."""
    k = q % w
    own = lambda x, y: level(w, q+x, y)
    base, top = own(0, 0), own(0, 1)
    if kind in 'QR':
        if not k:
            return ([base, own(1, 1), own(1, 0)] if kind == 'R'
                    else [base, own(1, 0)])
        if k == w-1:
            return [base]+seam(right-left-1, q, w)+[own(1, 0)]
        if kind == 'Q':
            return [top, own(1, 1), base, own(1, 0)]
        return [top, own(1, 2), own(1, 1), base, own(1, 0)]
    assert kind in 'TUV'
    last_gap = int(kind == 'V')
    if not k:
        return [base, own(1, 1), own(1, 0)]+([own(2, 1)] if kind != 'U' else [])+[own(2, 0)]
    if k == w-1:
        return ([base]+seam(right-left-2-last_gap, q, w)+[own(1, 0)]
                +([own(2, 1)] if last_gap else [])+[own(2, 0)])
    if k == w-2:
        a = own(1, 1)
        b = move(a, tuple(x-y for x, y in zip(a, top)))
        u = tuple(x-y for x, y in zip(own(1, 2), a))
        return ([top]+gap(right-left-2-last_gap, a, a, b, u)+[own(1, 0)]
                +seam(last_gap, q+1, w)+[own(2, 0)])
    a, b = own(1, 2), own(2, 2)
    u = tuple(x-y for x, y in zip(a, own(1, 1)))
    return ([top]+gap(right-left-4-int(kind != 'U'), a, a, b, u)
            +([own(2, 1)] if kind == 'T' else [])
            +[own(1, 1), base, own(1, 0)]
            +([own(2, 1)] if last_gap else [])+[own(2, 0)])


def build(word, tiles, w, t):
    """Repair cuts in place. The number of columns never changes."""
    assert w >= 4 and 0 <= t < 4*w
    if not tiles:
        return [(0, 0, i) for i in range(len(word))]
    output = []
    q = t
    end = -1
    last = 0
    for j, (kind, left, right) in enumerate(tiles):
        k = q % w
        m = left-end-1
        following = tiles[j+1][1]-right-1 if j+1 < len(tiles) else 0
        own = lambda x, y: level(w, q+x, y)
        if not k and kind in ('D', 'X'):
            m += 1 if kind == 'D' else right-2-left
        if not k and kind in 'QRTUV':
            m += 2 if kind in 'QR' else right-left-3-int(kind != 'U')
        if j and m:
            if not k:
                output.extend(seam(m, q-1, w))
            elif kind in ('Y', 'Z'):
                a = own(0, 1)
                if k == w-1:
                    b = move(a, tuple(x-y for x, y in zip(a, own(-1, 1))))
                else:
                    b = own(1, 2 if kind == 'Z' else 1)
                u = tuple(x-y for x, y in zip(own(0, 2), a))
                output.extend(gap(m, a, a, b, u))
            else:
                assert kind in 'SDQRTUV'
                upper = kind == 'D' or (kind in 'QRTUV' and k != w-1)
                output.extend(side_gap(m, q-1, last, int(upper), w))
        last = 0
        if kind == 'S' or (kind == 'D' and not k):
            body = [own(0, 0)]
        elif kind == 'D':
            last = int(k < w-1 and following > 0 and (not m or not j))
            body = [own(0, 1-last), own(0, last)]
        elif kind == 'Y':
            body = [own(0, 0), own(1, 0)]
        elif kind in 'QRTUV':
            body = spanning(kind, left, right, q, w)
        elif not k:
            body = [own(0, 0), own(1, 1), own(1, 0)]
        elif k == w-1:
            body = [own(0, 0)]+seam(right-left-1, q, w)+[own(1, 0)]
        elif kind == 'Z':
            body = [own(1, 1), own(0, 0), own(1, 0)]
        else:
            assert kind == 'X'
            body = [own(0, 1)]+side_gap(right-left-3, q, 1, 1, w)
            body += [own(1, 1), own(0, 0), own(1, 0)]
        if not j:
            output.extend(move(body[0], (0, 0, -1), a) for a in range(m, 0, -1))
        output.extend(body)
        q += len(HOLES[kind])
        end = right
    root = output[-1]
    output.extend(move(root, (0, 0, 1), a) for a in range(1, len(word)-end))
    return output


def direct(word, tiles):
    n, _, holes = counts(tiles)
    if n < 64:
        return [(0, 0, i) for i in range(len(word))]
    w, t = ladder_returns.placement(holes, bytes(len(holes)))
    return build(word, tiles, w, t)


def choose(word, *, spans=False):
    """Return the plan with the best proved estimate in the finite menu."""
    return max((plan(word, p, spans=spans)[1] for p in PRICES), key=lower)


def metrics(word):
    gs = split(word)[1]
    bits = ''.join('1' if m else '0' for m in gs)
    g = bits.count('1')
    r = ('0'+bits).count('01')
    b = ('0'+bits).count('011')
    ell = sum(m > 1 for m in gs)
    v = ell-len(scan(gs, False))
    return word.count('H'), g, r, ell, b, v


def signed(h, g, r, ell, b, v):
    return 1079*(h-g)+686*r-393*v+393*max(0, 2*b-r-v)


def new_class(word):
    h, g, r, ell, b, v = metrics(word)
    if not h:
        return False
    required = F(3, 16)*(20*h-2*g-3*(r+ell)-allowance(g, r, ell))+F(h, 10**6)
    return (signed(h, g, r, ell, b, v) >= 256*required or
            any(lower(choose(s)) >= required for s in (word, word[::-1])))


def covered(word):
    return new_class(word) or guard_gain.covered(word)


def improve(word, path):
    candidates = (path, direct(word, choose(word)), direct(word[::-1], choose(word[::-1]))[::-1])
    return max(candidates, key=lambda w: score(word, w))


def fast(word):
    path = guard_gain.fast(word)
    if not passes(word, score(word, path), (3, 4)):
        return improve(word, path)
    return path


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
