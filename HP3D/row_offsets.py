"""Pair strip rows from the ends inward and optimize relative horizontal offsets."""

from functools import cache
from itertools import accumulate

from fold import STEPS, diff, gap, move, score, split
import lookahead
import packet_shift as old
from packet_shift import RATIO, upper, passes
from pivot import turn
import shells


@cache
def size(j):
    return lookahead.catalogue()[j][0]


@cache
def width(j):
    return lookahead.catalogue()[j][1]


@cache
def sites(j, phase):
    return frozenset([(x, 0) for x in range(3)]+[
        (x, y) for x, y, _ in lookahead.catalogue()[j][3][phase]])


@cache
def inside(j, phase):
    pts = sites(j, phase)
    return sum((x+dx, y+dy) in pts for x, y in pts for dx, dy in ((1, 0), (0, 1), (1, -1)))


@cache
def across(i, j, phase, delta):
    """Same face, in local chain order. The entering row has shift delta."""
    u, v = sites(i, 1-phase), sites(j, phase)
    return sum((x+delta+dx, y+dy) in u for x, y in v
               for dx, dy in ((0, 0), (1, 0), (0, 1)))


@cache
def opposing(low, high, c, same):
    """Offset c of the upper base at y=1 relative to the lower base at y=0."""
    lo = 3+c-width(high)
    return sum(lo <= x <= 2+c for x in range(width(low)))+(
        sum(lo <= x-1 <= 2+c for x in range(width(low))) if same else 0)


@cache
def cap_edges(a, b, k):
    """Edges within the cap and from the cap to the last ordinary level."""
    # Last ordinary phase is zero on both sides.
    top = [(x, y, 0) for x, y in sites(a, 0)]
    top += [(2-x, 1-y, 0) for x, y in sites(b, 0)]
    cap, _ = turn((width(a)-1, 0, 0), (2, 1, 0), k, 1)
    return sum(diff(p, q) in STEPS for idx, p in enumerate(cap) for q in top+cap[:idx])


def extend(state, k, step, count, band, finish=False):
    """Append k after a pair of interleaved rows and price the incident edges."""
    z, high = divmod(step, 2)
    phase = z % 2 if not high else 1-z % 2
    i, j, last = state
    # Invert both the direction of time and x on the high side.
    a, b = (k, i) if high else (i, k)
    change = phase*(width(b)-width(a))
    lo = max(-band, -count-1-last-change)
    hi = min(band, count-last-change)
    if finish:
        lo, hi = max(lo, 0), min(hi, 0)
    for d in range(lo, hi+1):
        v = inside(k, z % 2)+across(a, b, phase, last+d)
        v += opposing(j, k, d, True) if high else opposing(k, j, -d, False)
        yield (j, k, d), v


def optimize(options, bridges, band=2):
    """Maximize geometric H edges for fixed row sizes and a prescribed cap.

    options gives alternative legal shapes per row in chain order. The cap
    uses only its size. bridges are the P lengths between successive rows.
    band bounds each successive offset in the interleaved bottom-up order.
    Use band=None to allow any offset.
    """
    m = len(options)//2
    if m < 1 or m % 2 != 1 or len(options) != 2*m+1 or len(bridges) != 2*m:
        raise ValueError('Need 2m+1 rows, m odd, and 2m bridges')
    if band is None:
        band = sum(size(row[0]) for row in options)+sum(bridges)+4
    if band < 1:
        raise ValueError('Use band at least one')
    cap = options[m][0]
    dp = {(a, b, d): inside(a, 0)+inside(b, 0)+opposing(a, b, d, True)
          for a in options[0] for b in options[-1]
          for d in (range(-band, band+1) if m > 1 else (0,))}
    history = []
    # At each step add the row two places after i, on the same face as i.
    for step in range(2, 2*m):
        z, high = divmod(step, 2)
        pos = 2*m-z if high else z
        count = bridges[pos if high else pos-1]
        best, parent = {}, {}
        for state, total in dp.items():
            for k in options[pos]:
                for key, v in extend(state, k, step, count, band, step == 2*m-1):
                    if total+v > best.get(key, -1):
                        best[key] = total+v
                        parent[key] = state
        dp = best
        history.append(parent)
    def final(key):
        return dp[key]+cap_edges(key[0], key[1], size(cap))
    key = max(dp, key=final)
    value = final(key)
    orders, changes = [key[1]], [key[2]]
    for pred in reversed(history):
        key = pred[key]
        orders.append(key[1])
        changes.append(key[2])
    orders.append(key[0])
    orders.reverse()
    offsets = list(accumulate([0]+changes[::-1]))
    rows = orders[::2]+[cap]+orders[::-2]
    return value, rows, offsets


def bridge(p, q, u, length):
    """Use the two exterior half-lines. Pay any excess shift on one end."""
    if not length:
        if diff(q, p) not in STEPS:
            raise ValueError('Unreachable HH')
        return []
    dx, dy, dz = diff(q, p)
    if dy or abs(dz) != 1:
        raise ValueError('Expected a bridge between ordinary levels')
    target = min(max(dx, min(0, -dz)), max(0, -dz))
    extra = abs(dx-target)
    if extra > length:
        raise ValueError('Bridge too short')
    left, right = [], []
    if (dx-target)*u[0] > 0:
        left = [move(p, u, t) for t in range(1, extra+1)]
        p = left[-1]
    elif extra:
        right = [move(q, u, t) for t in range(extra, 0, -1)]
        q = right[0]
    a, b = move(p, u), move(q, u)
    one = a if diff(q, a) in STEPS else b
    return left+gap(length-extra, one, a, b, u)+right


def build(gaps, rows, offsets, *, detour=None):
    """The H-to-H middle. Each gap length is the actual number of P's."""
    m = len(rows)//2
    sites0, lanes = lookahead.build(gaps, rows)
    def loc(p):
        x, y, z = p
        off = offsets[-1] if z >= m else offsets[2*z+int(y >= 1)]
        return x+off, y, z
    out = [loc(sites0[0])]
    for a, b, n, lane in zip(sites0, sites0[1:], gaps, lanes):
        p, q = out[-1], loc(b)
        if a[2] != b[2] and max(a[2], b[2]) < m:
            out.extend(bridge(p, q, lane[3], n))
        elif n:
            if detour is None:
                out.extend(gap(n, *map(loc, lane[:3]), lane[3]))
            else:
                out.extend(map(loc, detour(n, lane)))
        out.append(q)
    return out


def plan(gaps, rows, band=2, *, vary=True):
    """Give a reference partition and optionally vary the shapes of its rows."""
    m = len(rows)//2
    opts, bridges = [], []
    at = 0
    for i, j in enumerate(rows):
        k = size(j)
        if i:
            bridges.append(gaps[at-1])
        if vary and i != m:
            bits = sum((g > 0) << t for t, g in enumerate(gaps[at:at+k-1]))
            opts.append([a for a, (length, _, masks, _) in enumerate(lookahead.catalogue())
                         if length == k and bits in masks])
        else:
            opts.append([j])
        at += k
    if at != len(gaps)+1:
        raise ValueError('Partition has incorrect length')
    value, labels, offsets = optimize(opts, bridges, band)
    return value, build(gaps, labels, offsets)


def interval(gaps, band=1, labels=None):
    """Exact search over partitions of an H-to-H middle, including the cap size.

    Use a subset of the 723 ordinary labels to keep experimental runs small.
    None for the band removes the restriction on interleaved offsets.
    Return None if the specified language cannot cover this middle.
    """
    h = len(gaps)+1
    if band is None:
        band = h+sum(gaps)+4
    if band < 1:
        raise ValueError('Use band at least one')
    shapes = lookahead.catalogue()
    labels = range(len(shapes)) if labels is None else tuple(labels)
    caps = {k: j for j, (k, *_) in enumerate(shapes)}
    left, right = ([[] for _ in range(h+1)] for _ in range(2))
    for p in range(h):
        mask = sum((x > 0) << i for i, x in enumerate(gaps[p:p+23]))
        for j in labels:
            n, _, valid, _ = shapes[j]
            if p+n <= h and mask & ((1 << (n-1))-1) in valid:
                left[p].append(j)
                right[p+n].append(j)
    dp = [{} for _ in range(h+1)]
    for a in left[0]:
        for b in right[h]:
            r = h-size(b)
            if r-size(a) < 3:
                continue
            for d in range(-band, band+1):
                v = inside(a, 0)+inside(b, 0)+opposing(a, b, d, True)
                dp[r-size(a)][size(a), 2, a, b, d] = v, None
    optimum = -1
    for remain in range(h, 2, -1):
        for key, (value, _) in dp[remain].items():
            p, step, i, j, d = key
            end = p+remain
            if step == 2 and d == 0 and remain in caps:
                finish = value+cap_edges(i, j, remain)
                if finish > optimum:
                    optimum = finish
                    win = remain, key
            if remain < 6:
                continue
            high = step % 2
            count = gaps[end-1 if high else p-1]
            for k in right[end] if high else left[p]:
                if size(k)+3 > remain:
                    continue
                tab = dp[remain-size(k)]
                for pair, extra in extend((i, j, d), k, step, count, band):
                    dest = (p if high else p+size(k), (step+1) % 4, *pair)
                    if value+extra > tab.get(dest, (-1,))[0]:
                        tab[dest] = value+extra, (remain, key)
    if optimum < 0:
        return None
    cap = caps[win[0]]
    ids, moves = [], []
    while win is not None:
        remain, key = win
        ids.append(key[-2])
        moves.append(key[-1])
        win = dp[remain][key][1]
    ids.append(key[-3])
    ids.reverse()
    rows = ids[::2]+[cap]+ids[::-2]
    return optimum, rows, list(accumulate([0]+moves[::-1]))


PACKET = (46,)+old.PACKET[1:]


def accepts(bits, priced=True):
    if len(bits) != 90 or priced and 22*bits.count('1')+9*bits.count('01') < 841:
        return False
    p = 0
    for j in PACKET:
        n, _, masks, _ = lookahead.catalogue()[j]
        if int(bits[p:p+n-1][::-1], 2) not in masks:
            return False
        p += n
    return True


def match(word):
    gaps = split(word)[1]
    bits = ''.join('1' if x else '0' for x in gaps)
    total = 22*bits.count('1')+9*('0'+bits).count('01')+9*sum(x >= 2 for x in gaps)
    whole = 90*total >= 841*(len(bits)+1)
    for reverse, s in enumerate((bits, bits[::-1])):
        for offset in range(min(90, len(s)-89)):
            n = (len(s)-offset)//90
            if all(accepts(s[j:j+90], not whole) for j in range(offset, offset+90*n, 90)):
                return bool(reverse), offset, n
    return None


def direct(word, data=None):
    data = match(word) if data is None else data
    if data is None or data[2] < 2:
        raise ValueError('Need at least two compatible packets')
    rev, start, n = data
    s = word[::-1] if rev else word
    t = (n-2)//2
    kept = [i for i, x in enumerate(s) if x == 'H'][start:start+180*t+113]
    rows = PACKET*(2*t+1)+PACKET[:5]
    gaps = [b-a-1 for a, b in zip(kept, kept[1:])]
    _, middle = plan(gaps, rows, 1, vary=False)
    before = [(*middle[0][:2], z) for z in range(-kept[0], 0)]
    after = [(*middle[-1][:2], -z) for z in range(1, len(word)-kept[-1])]
    path = before+middle+after
    return path[::-1] if rev else path


def covered(word):
    return match(word) is not None or old.covered(word)


def fast(word):
    data = match(word)
    if data is not None and data[2] >= 2:
        path = direct(word, data)
        if passes(word, score(word, path), (3, 4)):
            return path
        return max((path, old.fast(word)), key=lambda w: score(word, w))
    return old.fast(word)


def solve(word):
    p = fast(word)
    v = score(word, p)
    if passes(word, v, (3, 4)) or (not covered(word) and passes(word, v, RATIO)):
        return p
    return shells.exact(word)
