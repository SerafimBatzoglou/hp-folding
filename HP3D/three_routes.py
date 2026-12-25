
"""Three positions of a six-line return and a two-H placement. See THREE_ROUTES.md."""

from re import finditer

import adaptive as old
from adaptive import RATIO, passes, upper
import deep_return
import flag_cycles
from fold import score, ladder
from halo import allowance
import overlap_tube
import prism_rows as prism
from shelf import stats
import shells
import sliding_rows as rows


def patch(p, q, letters, style):
    """Normalized end levels p-1 and q-1. Each long path uses exactly three rows."""
    if style == 'short':
        return deep_return.patch(p, q, letters)[0]
    left = [(0, y, 0) for y in range(p, 3)]
    right = [(1, y, 0) for y in range(q, 3)]
    if style in ('pair', 'nested'):
        i = letters.index('H', len(left))
        j = letters.rindex('H', 0, len(letters)-len(right))
        assert i+1 < j
        left += deep_return.approach(0, 3, i-len(left))+[(0, 3, -1)]
        right += deep_return.approach(1, 3, len(letters)-1-j-len(right))+[(1, 3, -1)]
        if style == 'nested':
            flags = ['P']*(j-i-1)
            for m in finditer('H+', letters[i+1:j]):
                flags[m.start()] = 'H'
            middle = [(x, y+3, z-2) for x, y, z in overlap_tube.tube(''.join(flags))]
        else:
            middle = ([(1, 3, -2)] if j-i == 2 else
                      ladder(j-i-1, (0, 4, -2), (1, 4, -2), (0, 1, 0)))
        return left+middle+right[::-1]
    if style == 'center':
        left.append((0, 3, -1))
        right.append((1, 3, -1))
    dy, dz = {'down': (2, 0), 'center': (3, 1), 'up': (2, 2)}[style]
    word = letters[len(left):len(letters)-len(right)]
    flags = ['P']*len(word)
    for m in finditer('H+', word):
        flags[m.start()] = 'H'
    core = overlap_tube.tube(''.join(flags), rail=-2 if dz else 0)
    return left+[(x, y+dy, z+dz) for x, y, z in core]+right[::-1]


def link(a, b, letters, style, *, build=patch):
    side = 1 if a[1] > 0 else -1
    if b[0]-a[0] != side:
        return link(b, a, letters[::-1], style, build=build)[::-1]
    base = int(side > 0)
    p, q = (1+side*(v[1]-base) for v in (a, b))
    return [(a[0]+side*x, base+side*y, a[2]+side*z)
            for x, y, z in build(p, q, letters, style)]


def describe(word, side, z, tiles):
    data = prism.describe(word, side, z, tiles, count_pair=True)
    for a, b in zip(tiles, tiles[1:]):
        if b.start in data.requests:
            x, direction, first, _ = data.requests[b.start]
            k = sum(1 for _ in finditer('H+', word[a.end:b.start]))
            data.requests[b.start] = x, direction, first, k
    return data


def partition(word, side, w, s, limit=0):
    return rows.partition(word, side, w, s, limit, planner=prism.layout, describe_row=describe)


def choose(data, side, w, s, *, nested=False, supplement=None, custom=None):
    """Conditional means for the original routes or a replacement payment."""
    n = len(data)
    guard = 4 if nested else 2
    power = guard+3
    reach = range(-guard, guard+3)
    if custom is not None:
        power, reach, payment = custom
    tabs, sums = [], []
    for z, row in enumerate(data):
        pair = {x for x in row.free if x+side in row.free}
        triple = {x for x in pair if x+2*side in row.free}
        tabs.append((row.cuts, row.marks, pair, triple))
        counts = [[0]*w for _ in tabs[-1]]
        for i in range(s):
            o = rows.origin(z, w, i)
            for total, mask in zip(counts, tabs[-1], strict=True):
                for x in mask:
                    total[o+x] += 1
        sums.append(counts)
    assigned = [None]*n

    def ask(z, x, kind=2):
        if not 0 <= z < n or not 0 <= x < w:
            return 0
        if assigned[z] is None:
            return sums[z][kind][x]
        return s*(x-assigned[z] in tabs[z][kind])

    def fixed(z, o):
        j = z-side
        single = 0
        for kind in (0, 1):
            for x in tabs[z][kind]:
                u = o+x
                single += ask(j, u, kind)+ask(j, u+side, kind)
                if kind:
                    single += ask(j, u, 0)
        if custom is not None:
            return single*s**(power-1)+payment(data[z], z, side, o, s, ask)
        extra = 0
        for x, d, c, k in data[z].requests.values():
            u = o+x
            single += c*ask(z+d*side, u)
            if k < 4:
                continue
            a, b = ask(j, u), ask(j-side, u)
            if k <= 12:
                extra += (2*a+ask(j, u, 3))*b*s**(power-2)
            else:
                forward = 1
                for t in range(1, guard+2):
                    forward *= ask(z+t*side, u)
                ways = a*b*s**(power-2)+forward*(a*(s-b)+(s-a)*ask(z+(guard+2)*side, u))
                extra += ((k-3)//2-2)*ways
            if nested and k >= 7:
                gain = ((k-5)//2*a if k <= 12 else 3*a+ask(j, u, 3))
                extra += gain*b*ask(j-2*side, u)*ask(j-3*side, u)*s**(power-4)
        if supplement is not None:
            extra += supplement(data[z], z, side, o, s, ask)
        return single*s**(power-1)+extra

    def contribution(z):
        if assigned[z] is not None:
            return s*fixed(z, assigned[z])
        return sum(fixed(z, rows.origin(z, w, i)) for i in range(s))

    offsets = []
    for z in range(n):
        affected = [z-side*i for i in reach if 0 <= z-side*i < n]
        best = -1
        for i in range(s):
            assigned[z] = rows.origin(z, w, i)
            val = sum(contribution(r) for r in affected)
            if val > best:
                best, index = val, i
        assigned[z] = rows.origin(z, w, index)
        offsets.append(index)
    return offsets


def face(word, side, data, w, offsets, *, nested=False):
    free = [{x+rows.origin(z, w, offsets[z]) for x in row.free}
            for z, row in enumerate(data)]
    chosen = {}
    for z, row in enumerate(data):
        for key, (x, d, c, k) in row.requests.items():
            u = x+rows.origin(z, w, offsets[z])

            def ok(i):
                j = z+i*side
                return 0 <= j < len(data) and u in free[j] and u+side in free[j]

            guard = 4 if nested else 2
            if nested and k >= 7 and all(ok(-i) for i in range(1, 5)):
                chosen[key] = 'nested'
            elif k >= 4 and ok(-1) and ok(-2):
                chosen[key] = 'pair' if k <= 12 else 'down'
            elif (k >= 13 and all(ok(i) for i in range(1, guard+2))
                  and (ok(-1) or ok(guard+2))):
                chosen[key] = 'center' if ok(-1) else 'up'
            elif ok(d):
                chosen[key] = 'short'
    return rows.assemble(word, side, data, w, offsets, chosen, link,
                         traverse=prism.visit, connect=prism.bridge)


def local(word, w, s):
    return rows.place(word, w, s, 0, partition, choose, face)


def block(word, w, s):
    return max((old.block(word, w, s), local(word, w, s)), key=lambda p: score(word, p))


def new_class(word):
    h, g, r, ell = stats(word)
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    return bool(h and 4537699*h-4166000*g-4353500*r >= 187500*bound)


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    prior = old.fast(word)
    if word.count('H') < 512 or not new_class(word) or passes(word, score(word, prior), (3, 4)):
        return prior
    ids = [i for i, a in enumerate(word) if a == 'H']
    trial = flag_cycles.piece(word, ids, block)
    return max((prior, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
