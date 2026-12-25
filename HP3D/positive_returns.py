"""Two forward pair routes with asymmetric clearance. See POSITIVE_RETURNS.md."""
from functools import lru_cache, partial
from re import finditer

import flag_cycles
from fold import gap, score
import graded_groups as old
from graded_groups import RATIO, passes, upper
from halo import allowance
import overlap_tube
from shelf import stats
import shells
import sliding_rows as rows
from streak_returns import partition, streaks
import three_routes

UP = (0, 1, 0)


def patch(p, q, letters, style):
    if style not in ('front', 'deep'):
        return three_routes.patch(p, q, letters, style)
    left = [(0, y, 0) for y in range(p, 4)]
    right = [(1, y, 0) for y in range(q, 4)]
    i = letters.index('H', len(left))
    j = letters.rindex('H', 0, len(letters)-len(right))
    assert j-i >= 2

    def approach(x, n):
        a, b = (x, 4, 0), (x, 4, 1)
        return gap(n, a, a, b, UP)+[(x, 3, 1)]

    left += approach(0, i-len(left))
    right += approach(1, len(letters)-1-j-len(right))
    if style == 'front':
        middle = gap(j-i-1, (0, 3, 2), (0, 3, 2), (1, 3, 2), UP)
    else:
        flags = ['P']*(j-i-1)
        for run in finditer('H+', letters[i+1:j]):
            flags[run.start()] = 'H'
        assert flags.count('H') >= 3
        middle = [(x, y+2, z+4) for x, y, z in overlap_tube.tube(''.join(flags), rail=-2)]
    return left+middle+right[::-1]


@lru_cache(maxsize=16384)
def best(k, d, hh, i, x, j, y):
    """k >= 4. i,j count clear rows. x,y are third-column tests."""
    offers = [(0, '')]
    if (i if d == -1 else j):
        offers.append((3+x if hh and d == -1 else 2, 'short'))
    if i >= 2:
        offers.append((4+x, 'pair'))
    if j >= 4:
        offers.append((6+y, 'front'))
    if k >= 7:
        if i >= 8:
            offers.append((4+x+(k-5)//2, 'nested'))
        if j >= 6:
            offers.append((6+y+(k-5)//2, 'deep'))
    if k >= 13:
        if i >= 2:
            offers.append(((k-3)//2, 'down'))
        elif i and j >= 3:
            offers.append(((k-3)//2, 'center'))
        elif j >= 4:
            offers.append(((k-3)//2, 'up'))
    return max(offers)


def distribution(s, pair, triple, stops):
    """Masses scaled by s**stops[-1]. First row distinguishes triple from pair."""
    m = stops[-1]
    initial = pair(1)
    if initial < s:
        yield 0, 0, (s-initial)*s**(m-1)
    if not initial:
        return
    t = triple()
    product = 1
    for i, j in zip(stops, stops[1:]+(m+1,), strict=True):
        if i == m:
            part = product
        else:
            more = product
            for r in range(i+1, j+1):
                more *= pair(r)
            part = product*s**(m-i)-more*s**(m-j)
            product = more
        if part:
            if t:
                yield i, 1, part*t
            if initial > t:
                yield i, 0, part*(initial-t)
        if not product:
            break


def payment(row, z, side, o, s, ask):
    total = 0
    doubles = set(row.doubles)
    for req in row.requests.values():
        x, d, c, k = req
        u = o+x
        hh = req in doubles
        if k <= 3:
            a = ask(z+d*side, u)
            val = c*a
            if hh:
                val += (a+ask(z-side, u, 3) if d == -1 else ask(z+side, u-side, 3))
            total += val*s**13
            continue
        back = distribution(s, lambda i: ask(z-i*side, u), lambda: ask(z-side, u, 3),
                            (1, 2, 8))
        front = list(distribution(s, lambda i: ask(z+i*side, u), lambda: ask(z+side, u, 3),
                                  (1, 3, 4, 6)))
        for i, a, m in back:
            for j, b, n in front:
                total += m*n*best(k, d, hh, i, a, j, b)[0]
    return total


choose = partial(three_routes.choose, custom=(14, range(-8, 7), payment))


def face(word, side, data, w, offsets):
    free = [{x+rows.origin(z, w, offsets[z]) for x in row.free}
            for z, row in enumerate(data)]
    chosen = {}
    for z, row in enumerate(data):
        doubles = set(row.doubles)
        for key, req in row.requests.items():
            x, d, _, k = req
            u = x+rows.origin(z, w, offsets[z])

            def ok(i, length=2):
                j = z+i*side
                return 0 <= j < len(data) and all(u+t*side in free[j] for t in range(length))

            def depth(sign, cap):
                return next((i-1 for i in range(1, cap+1) if not ok(i*sign)), cap)

            if k <= 3:
                style = 'short' if ok(d) else ''
            else:
                _, style = best(k, d, req in doubles, depth(-1, 8), ok(-1, 3),
                                depth(1, 6), ok(1, 3))
            if style:
                chosen[key] = style
    return rows.assemble(word, side, data, w, offsets, chosen,
                         partial(three_routes.link, build=patch),
                         traverse=three_routes.prism.visit, connect=three_routes.prism.bridge)


def local(word, w, s):
    return rows.place(word, w, s, 0, partition, choose, face)


def block(word, w, s):
    return max((old.block(word, w, s), local(word, w, s)), key=lambda p: score(word, p))


# Intercept, cost of S, reward per streak in millionths.
LINES = ((4528980, 4075260, 394400), (4531060, 4097060, 730360))


def new_class(word):
    h, g, r, ell = stats(word)
    f = streaks(word)
    bound = 20*h-2*g-3*(r+ell)-allowance(g, r, ell)
    return bool(h and any((p-1)*h-alpha*(g+r)+beta*f >= 187500*(r+bound)
                          for p, alpha, beta in LINES))


def covered(word):
    return new_class(word) or old.covered(word)


def fast(word):
    path = old.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)) or not new_class(word):
        return path
    ids = [i for i, a in enumerate(word) if a == 'H']
    trial = flag_cycles.piece(word, ids, block)
    return max((path, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
