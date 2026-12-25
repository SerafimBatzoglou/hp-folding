"""Marked even advances and bounds for the two full parity lists."""

from collections import Counter
import hook_credit

from ledger import draw, mark
from sparse import realize
from strip import score

INC = (1, 0, 0, -1, -1, -1)


def credit(x, y):
    if x == y == 5:
        return 1
    if {x, y} == {3, 5}:
        return 2
    if max(x, y) >= 4:
        return 0
    return 2 * ((x & y & 1) + ((x & y) >> 1))


def account(labels, start=(0, 0)):
    a, b = start
    d = k = 0
    for x, y in labels:
        a, b = max(a + INC[x], 0), max(b + INC[y], 0)
        d += max(a, b) > 2
        a, b = min(a, 2), min(b, 2)
        k += credit(x, y)
    return d, k


def periodic(seq):
    counter = 0
    while True:
        start = counter
        losses = []
        for z in seq:
            val = max(0, counter + INC[z])
            losses.append(int(val > 2))
            counter = min(2, val)
        if start == counter:
            return losses
        assert counter > start


def inventory(w):
    circle = w + "P" * (2 + len(w) % 2)
    arms = [[i for i, t in enumerate(w) if t == "H" and i % 2 == p] for p in (0, 1)]
    x, y = sorted(arms, key=len, reverse=True)
    y.reverse()
    return circle, x, y


def label(circle, i, j, sign):
    if i != j:
        return mark(circle, i, j, sign)
    n = len(circle)
    return int(circle[(i + sign) % n] == "H") + 2 * int(circle[(i - sign) % n] == "H")


def gaps(circle, arm, sign):
    return [label(circle, i, j, sign) for i, j in zip(arm, arm[1:] + arm[:1])]


def product_bound(w):
    circle, x, y = inventory(w)
    a, m = len(x), len(y)
    if not m:
        return 0
    left, right = gaps(circle, x, 1), gaps(circle, y, -1)
    r, s = Counter(left), Counter(right)
    total = sum(i * j * credit(b, c) for b, i in r.items() for c, j in s.items())
    p, q = sum(periodic(left)), sum(periodic(right))
    fee = p * m + q * a - p * q
    u = sum(l == r == "H" for l, r in zip(w, w[1:]))
    h = a + m
    return max(0, (3 * a * m - h - 2 * u + total - min(4 * u, 4 * h, total)
                   - fee + 2 * h - 1) // (2 * h))


def plan(w, *, hooks=False, swap=False):
    circle, x, y = inventory(w)
    if not x or not y:
        return 0, [], []
    if swap:
        # S124. Read the other parity forward, preserving both circular orders.
        x,y = y[::-1],x[::-1]
    n = len(circle)
    advance = {}
    hook = {}
    for arm, sign in ((x, 1), (y, -1)):
        for i, j in zip(arm, arm[1:] + arm[:1]):
            length = (sign*(j-i))%n or n
            advance[i] = j,length,label(circle,i,j,sign)
            hook[i] = hook_credit.split(circle,i,length,sign) if hooks else 0

    # Exact best continuation at each ordered inward interval and ray mask.
    table = {}
    best, start = -1, None
    for i, j in sorted(((i, j) for i in x for j in y), key=lambda z: (z[1] - z[0]) % n):
        span = (j - i) % n
        left, d, a = advance[i]
        right, e, b = advance[j]
        bits = int(bool(hook[i]))+2*int(bool(hook[j]))
        for f in range(4):
            value, step = int(span > 1), None
            if d + e < span:
                for g, extra, code in hook_credit.options(a,b,f,bits):
                    new = 1 + extra + table[left, right, g][0]
                    if new > value:
                        value, step = new, (left, right, g, d, e, code)
            table[i, j, f] = value, step
        if value - int(n - span == 1) > best:
            best, start = value - int(n - span == 1), (i, j, 3)

    pairs, moves = [], []
    while True:
        i, j, f = start
        pairs.append((i, j))
        _, step = table[start]
        if step is None:
            break
        l, r, g, d, e, code = step
        if isinstance(code,tuple):
            moves.append(hook_credit.draw(d,e,code,hook[i],hook[j]))
        else:
            moves.append(draw(d,e,code))
        start = l, r, g
    return best, pairs, moves


def marked(w, *, hooks=False):
    best, pairs, moves = plan(w,hooks=hooks)
    if not pairs:
        return [(i, 0) for i in range(len(w))]
    walk = realize(len(w), pairs, moves)
    assert score(w, walk) >= best >= product_bound(w)
    return walk
