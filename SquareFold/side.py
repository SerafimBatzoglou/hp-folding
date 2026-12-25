"""Optimize the S69 floor guarantee with no condition on the Y clusters."""

from hook_pairs import draw, realize
from priced import blocks, both, maximum, units
from selection import half_weight
from strip import score


def bound(x, y):
    base = min(half_weight(x, y, s) for s in range(y//2 + 1)) // 2
    # S70. For x<y the new floor stays constant at fixed x.
    # For x=y+1 the ordinary bound at the next y already reaches it.
    z = min(x,y)
    if z >= 18 and z%4 == 2 and (x<y or x==y+1):
        return max(base, (3*z+6)//4)
    return base


def append(tag, gap, center):
    if gap < 2:
        return None
    if not center:
        return "Y", 0
    if tag == "Y":
        return "A", 0
    if tag == "A":
        return ("D" if gap == 2 else "M"), 0
    if tag == "M":
        return ("E", 1) if gap == 2 else ("M", 0)
    if gap >= 4 and tag in "DF":
        return "F", int(tag == "D")
    return None


def frontier(word, p, joined=False):
    """Return the maximum Y count for each X count and a witnessing trace."""
    n = len(word)
    if joined and (n < 4 or n % 2 or word[0] != "H" or word[-1] != "H"):
        return {}
    ring = word if joined else word + "P" * (4 + n%2)
    out = {}
    for initial in "YADMEF":
        for age in range(1 if joined else 4, 5):
            dp = {(initial, age, 0, 0): (0, None)}
            for i, letter in enumerate(ring):
                nxt = {}
                center = i%2 == p
                for (tag, gap, x, used), (y, trace) in dp.items():
                    skip = tag, min(gap+1, 4), x, used
                    if skip not in nxt or nxt[skip][0] < y:
                        nxt[skip] = y, trace
                    if letter != "H" or (trace is None and gap < 3):
                        continue
                    dest = append(tag, gap, center)
                    if dest is None or used + dest[1] > 1:
                        continue
                    take = dest[0], 1, x+center, used+dest[1]
                    count = y + (not center)
                    if take not in nxt or nxt[take][0] < count:
                        nxt[take] = count, (i, trace)
                dp = nxt
            for (tag, gap, x, used), (y, trace) in dp.items():
                if (tag, gap) != (initial, age) or not x or not y:
                    continue
                if x not in out or out[x][0] < y:
                    out[x] = y, trace
    return out


def optimize(word):
    best = 0, [], 0, False
    for p in (0, 1):
        for joined in (False, True):
            for x, (y, trace) in frontier(word, p, joined).items():
                value = bound(x, y) + joined
                if value <= best[0]:
                    continue
                h = []
                while trace is not None:
                    i, trace = trace
                    h.append(i)
                best = value, h[::-1], p, joined
    return best


def fold(word, h, p, joined=False):
    u = units(h, p)
    total, pairs = maximum("".join(t for t, _ in u))
    plan = blocks(u, pairs)
    value, trace = max((realize(word, z, joined, turns=True) for z in both(plan)),
                       key=lambda v: v[0])
    assert value >= total // 2
    walk, claims = draw(word, trace, joined)
    assert len(claims) == value and score(word, walk) >= value + joined
    return walk


def improve(word, current):
    value, h, p, joined = optimize(word)
    if value <= score(word, current):
        return current
    walk = fold(word, h, p, joined)
    assert score(word, walk) >= value
    return walk
