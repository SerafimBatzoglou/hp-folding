"""Draw a switch with two close centers and a pair of intervening H sites."""

from itertools import groupby
from typing import NamedTuple

from strip import path, score
from one_turn import prefix as solo_prefix


class Turn(NamedTuple):
    g: int
    h: int
    e: int
    b: int
    route: str

    @property
    def gain(self):
        return 3 if self.route == "tall" and self.e == 3 else 4


def moves(g, h, e, b, route):
    """Start at the old Y (0,0), X (1,0). End at new X then Y."""
    assert g % 2 == b % 2 == 0 and min(g, b) >= 2
    assert h % 2 == e % 2 == 1 and min(h, e) >= 3
    t = (h - 1) // 2
    a = (g - 2) // 2
    if route == "tall":
        assert e + b >= 7
        u = max(0, (e - 5) // 2)
        v = (e + b - 7) // 2 - u
        left = path((0, 0), (-a, 0), (-a, 1), (1, 1), (1, 3),
                    (1-t, 3), (1-t, 4), (1, 4), (1, 6))
        right = path((1, 0), (2+u, 0), (2+u, 1), (2, 1), (2, 4),
                     (2+v, 4), (2+v, 5), (2, 5), (2, 6))
    elif route == "low":
        left = path((0, 0), (0, 1), (1-g, 1), (1-g, 0), (-g, 0),
                    (-g-t, 0), (-g-t, 1), (-g, 1), (-g, 3))
        if b == g + 2:
            u = (e - 1) // 2
            right = path((1, 0), (1+u, 0), (1+u, 1), (1, 1),
                         (1, 2), (1-g, 2), (1-g, 3))
        else:
            assert e == 3 and b >= g + 6
            u = (b - g - 4) // 2
            right = path((1, 0), (1, 1), (2, 1), (2, 0), (2+u, 0),
                         (2+u, 2), (1-g, 2), (1-g, 3))
    else:
        assert route == "high" and g >= 4 and e + b >= h + 4
        u = (e + b - 3) // 2
        left = path((0, 0), (-a, 0), (-a, 2), (0, 2), (0, 1), (1, 1),
                    (1+t, 1), (1+t, 2), (1, 2), (1, 4))
        right = path((1, 0), (1+u, 0), (1+u, 3), (2, 3), (2, 4))
    return left, right


def prefix(word, n, s, xs, ys, old_x, old_y):
    if len(ys) < 2 or s * (xs[1] - xs[0]) % n != 2:
        return None
    d = s * (xs[1] - old_y) % n
    e = s * (old_x - ys[0]) % n
    b = s * (ys[0] - ys[1]) % n
    best = None
    for g in range(2, d - 6, 2):
        h = d - g - 4
        a, c = (old_y + s*g) % n, (old_y + s*(g+2)) % n
        if max(a, c) >= len(word) or word[a] != "H" or word[c] != "H":
            continue
        if b == g + 2 or (e == 3 and b >= g + 6):
            route = "low"
        elif g >= 4 and e + b >= h + 4:
            route = "high"
        elif e + b >= 7:
            route = "tall"
        else:
            continue
        turn = Turn(g, h, e, b, route)
        best = (s, xs[1], ys[1], ys[1], d, e+b, 0, turn, 3), turn.gain
        if turn.gain == 4:
            break
    return best or solo_prefix(word, n, s, xs[1], ys[1], old_y, d, e, b)


def select(word, p, *, triples=False, close_only=False):
    """Maximize three or four contacts per alternating pair of runs."""
    best, trace = 0, None
    # Tags record the last site. Both the initial and final ages are
    # saturated by the padding. An unfinished run may span the seam.
    for start in "abyrtu":
        row = {(start, 4): (0, None)}
        for i, letter in enumerate(word):
            nxt = {}

            def offer(tag, age, value, chain):
                if (tag, age) not in nxt or nxt[tag, age][0] < value:
                    nxt[tag, age] = value, chain

            for (tag, age), (value, chain) in row.items():
                offer(tag, min(age+1, 4), value, chain)
                if letter != "H" or age < 2:
                    continue
                if i % 2 == p:
                    if tag == "u" or (tag == "a" and (not close_only or age == 2)):
                        offer("a" if tag == "u" else "b", 1, value, (i, chain))
                elif tag == "b":
                    offer("y", 1, value, (i, chain))
                elif tag == "y" and age == 4:
                    offer("u", 1, value+3, (i, chain))
                elif tag == "y" and age == 2:
                    offer("r", 1, value, (i, chain))
                elif tag == "r":
                    offer("t", 1, value, (i, chain))
                    if triples and age == 2:
                        offer("u", 1, value+4, (i, chain))
                elif tag == "t" and age == 2:
                    offer("u", 1, value+4, (i, chain))
            row = nxt
        for (tag, _), (value, chain) in row.items():
            if tag == start and value > best:
                best, trace = value, chain
    chosen = []
    while trace is not None:
        i, trace = trace
        chosen.append(i)
    if triples and len(chosen) == 5:
        # One isolated triple facing far centers has a target of three.
        # The endpoints of the triple realize this by the two-Y rule.
        a, b = [i for i in chosen if i % 2 == p]
        if a - b > 2:
            assert not close_only
            return max(select(word, p), select(word, p, triples=True, close_only=True))
    return best, chosen[::-1]


def run_plan(h, p, n):
    """Nest complete alternating runs, taking two centers per X run."""
    start = next((j for j, x in enumerate(h)
                  if x % 2 == p and h[j-1] % 2 != p), None)
    if start is None:
        assert not h
        return [], 0
    xs, ys = [], []
    for center, chunk in groupby(h[start:] + h[:start], key=lambda i: i % 2 == p):
        sites = list(chunk)
        if center:
            assert len(sites) == 2
            xs.append(sites)
        else:
            gaps = [(j-i) % n for i, j in zip(sites, sites[1:])]
            assert ((len(sites) == 2 and gaps[0] >= 4) or
                    gaps == [2, 2] or
                    (len(sites) == 4 and gaps[0] == gaps[2] == 2))
            ys.append(sites)
    # Avoid an opening with a triple and far centers when possible.
    cut = next((k for k, x in enumerate(xs)
                if len(ys[k-1]) != 3 or (x[1]-x[0]) % n == 2), 0)
    xs = xs[cut:] + xs[:cut]
    ys = ys[cut:] + ys[:cut]
    plan = []
    for j in range(len(xs)):
        k = j // 2
        if j % 2:
            plan.append((-1, xs[-1-k][::-1], ys[k]))
        else:
            plan.append((1, xs[k], ys[-1-k][::-1]))
    return plan, 3*len(xs) + sum(len(y) >= 3 for y in ys)


def improve(word, current):
    """Try all Y's against unrestricted X runs, drawing both readings."""
    from hook_pairs import draw, realize
    from priced import blocks, both, maximum, units

    n = len(word) + 4 + len(word) % 2
    for p in (0, 1):
        target, chosen = select(word, p, triples=True)
        if target > score(word, current):
            plan, weight = run_plan(chosen, p, n)
            assert weight == target
            v, trace = realize(word, plan, turns=True)
            walk, raw = draw(word, trace)
            assert target <= v == len(raw) <= score(word, walk)
            current = walk
        if n < 22:
            continue
        h = [i for i, t in enumerate(word) if t == "H" and
             (i % 2 != p or ((not i or word[i-1] == "P") and
                            (i+1 == len(word) or word[i+1] == "P")))]
        u = units(h, p)
        _, pairs = maximum("".join(t for t, _ in u))
        plan = blocks(u, pairs)
        if not plan:
            continue
        for reading in both(plan):
            v, trace = realize(word, reading, turns=True)
            walk, raw = draw(word, trace)
            value = score(word, walk)
            assert len(raw) == v <= value
            if value > score(word, current):
                current = walk
    return current
