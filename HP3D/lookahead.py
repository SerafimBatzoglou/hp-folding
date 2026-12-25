"""Mix SWITCH and ARCHES at arbitrary row boundaries. See LOOKAHEAD.md."""

from functools import cache

import arches
import ports
import relay
import runtrade
import shells
import splits
import switches
import vacancy
from fold import diff, score, split
from pivot import turn
from terraces import BAR, touch
from two_ends import expand


@cache
def catalogue():
    """Size, width, accepted interiors and the two extra sets for each row."""
    out = []
    for j, (w, h, paths) in enumerate(switches.shapes()):
        phases = tuple(frozenset(relay.extras(j, p, True)) for p in (0, 1))
        out.append((len(h), w, frozenset(paths) | switches.switches().get(j, set()), phases))
    for j in arches.MOVES:
        k, m = arches.SIZE[abs(j)], arches.COUNT[abs(j)]
        word = ((1 << m)-1) << (k-1-m if j < 0 else 0)
        phases = tuple(arches.extra(j, p)[0] for p in (0, 1))
        out.append((k, arches.WIDTH[abs(j)], frozenset([word]), phases))
    return tuple(out)


@cache
def menus():
    groups = {}
    for j, (k, _, words, _) in enumerate(catalogue()):
        d = groups.setdefault(k, {})
        for mask in words:
            d.setdefault(mask, []).append(j)
    return tuple((k, (1 << (k-1))-1, d) for k, d in sorted(groups.items()))


@cache
def credit(p, j, growth=False, *, shapes=catalogue):
    """One column, indexed by preceding type. 255 denotes forbidden."""
    k, w, _, phases = shapes()[j]
    q = phases[p]
    b = 11-k+touch(q, q, 0)//2+sum(touch(q, BAR, t) for t in (-1, 0, 1))
    def enter(v, a):
        if p and v < w and not growth:
            return 255
        return b+sum(((x, y, 0) in a)+((x+1, y, 0) in a)+((x, y+1, 0) in a)
                     for x, y, _ in q)
    return bytes(enter(v, r[1-p]) for _, v, _, r in shapes())


def plan(gs):
    """Best complete prefix in units of three times the contact excess."""
    h = len(gs)+1
    menu = menus()
    span = menu[-1][0]+1
    flags = list(map(bool, gs))+[False]*span
    bits = sum(x << i for i, x in enumerate(flags[:span]))
    dp = [[{}, {}] for _ in range(span)]
    dp[0][0][0] = 0, None
    best, stop, trace = 0, 0, None
    for t in range(h+1):
        for p, scores in enumerate(dp[t % span]):
            if not scores:
                continue
            for value, link in scores.values():
                if value > best:
                    best, stop, trace = value, t, link
            for k, mask, words in menu:
                if t+k > h:
                    break
                for j in words.get(bits & mask, ()):
                    column = credit(p, j)
                    top = None
                    for i, (value, link) in scores.items():
                        if column[i] != 255:
                            v = value+3*column[i]-8*k
                            if top is None or v > top:
                                top, prev = v, link
                    if top is not None:
                        dp[(t+k) % span][1-p][j] = top, (j, prev)
            scores.clear()
        if t < h-1:
            bits = (bits >> 1) | (flags[t+span] << (span-1))
    rows = []
    while trace is not None:
        j, trace = trace
        rows.append(j)
    rows.reverse()
    while stop < h or len(rows) % 4 != 3:
        rows.append(0)
        stop += 3
    return rows, best


def layer(j, p, z, gaps):
    if j >= len(switches.shapes()):
        return arches.layer(arches.MOVES[j-len(switches.shapes())], p, z)
    bits = sum(bool(g) << a for a, g in enumerate(gaps))
    long = sum((g >= 2) << a for a, g in enumerate(gaps))
    return relay.row(j, switches.choose(j, bits, long), p, z, True)


def build(gs, rows, *, shapes=catalogue, get_layer=layer):
    def side(types, start):
        points, lanes = [], []
        for z, j in enumerate(types):
            k = shapes()[j][0]
            path, specs = get_layer(j, z % 2, z, gs[start:start+k-1])
            if z:
                lanes.append(relay.join(points[-1], path[0], (2*(z % 2)-1, 0, 0)))
            points.extend(path)
            lanes.extend(specs)
            start += k
        return points, lanes

    m = len(rows)//2
    t = shapes()[rows[m]][0]
    low, a = side(rows[:m], 0)
    high, b = side(rows[m+1:], len(low)+t)
    c = (2, 1, m-1)
    high = [diff(c, x) for x in high]
    b = [None if s is None else
         tuple(diff(c, x) for x in s[:3])+(diff((0, 0, 0), s[3]),) for s in b]
    cap, links = turn(low[-1], high[0], t, m)
    return low+cap+high, a+links+b


def strip(word):
    head, gs, tail = split(word)
    if len(gs) < 168:
        raise ValueError('Need at least 169 H sites')
    pts, lanes = build(gs, plan(gs)[0])
    x, y, z = pts[len(gs)]
    return ([(0, 0, -d) for d in range(head, 0, -1)]
            + expand(pts[:len(gs)+1], lanes[:len(gs)], gs)
            + [(x, y, z-d) for d in range(1, tail+1)])


def confined(gs):
    pts, lanes = build(gs, plan(gs)[0])
    path = [pts[0]]
    for m, lane, site in zip(gs, lanes, pts[1:]):
        path.extend(ports.detour(m, lane))
        path.append(site)
    return path


def guarded(word):
    return ports.ports(word, confined, 169)


def block(word, w, t):
    return max((guarded(word), runtrade.block(word, w, t)), key=lambda p: score(word, p))


def improve(word, best):
    if word.count('H') >= 169:
        best = max((best, strip(word)), key=lambda p: score(word, p))
    return vacancy.improve(word, best, runtrade.sheet, block)


def fast(word):
    return improve(word, splits.fast(word))


def counts(gs):
    g = sum(q > 0 for q in gs)
    r = sum(q > 0 and (not j or not gs[j-1]) for j, q in enumerate(gs))
    return g, r, sum(q >= 2 for q in gs)


def sufficient(word):
    """A count-only sufficient condition for strip(word) to achieve 3/4."""
    _, gs, _ = split(word)
    if len(gs) < 168:
        return False
    g, r, long = counts(gs)
    return 126*g-509*r+135*long >= 80*(len(gs)+1)+31320


def solve(word):
    """All lengths. The exact fallback can be prohibitively expensive."""
    path = fast(word)
    if shells.passes(word, score(word, path), (923, 1250)):
        return path
    return shells.exact(word)


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
