"""Independent transverse directions on the two triangular faces of an FCC sheet."""

from collections import defaultdict
from itertools import product
from math import isqrt

import bypass
from fold import STEPS, bridge, diff, score, split
import guarded
import mean_groups as previous
import octahedral
from overlap import passes
import shells
from special import site


def rails(path, x, r, side, moves):
    """Advance one entrance at a time, always in the exterior half-space."""
    for j in range(len(path)):
        path[j] = x*side, int(side > 0)+side*(1+j), side*r
        x -= moves.get((side, r+j), 0)


def ladder(m, a, b, moves):
    # For face y=0 reverse both x and z. Now the outward step is positive.
    if m < 2:
        return [a] if m == 1 else []
    u = 1 if a[1] == 2 else -1
    k = m//2
    left, right = [None]*k, [None]*k
    rails(left, u*a[0], u*a[2], u, moves)
    rails(right, u*b[0], u*b[2], u, moves)
    if m%2:
        # Translate the endpoint touching the common next site.
        for tip, mate in ((left[-1], right[-1]), (right[-1], left[-1])):
            dx = moves.get((u, u*tip[2]+k-1), 0)
            p = tip[0]-u*dx, tip[1]+u, tip[2]
            if diff(p, mate) in STEPS:
                left.append(p)
                break
        else:
            raise ValueError('Inconsistent row direction')
    return left+right[::-1]


def slots(gs, w, t):
    """Each long internal gap stores its own entrance, direction and row key."""
    taken = set()
    need = {}
    for i, m in enumerate(gs):
        if not m or (t+i)%w == w-1:
            continue
        x, y, z = site(t+i, w)
        s = 1-2*((t+i)//w%2)
        a = (x+int(s > 0)-y, 3*y-1, z)
        taken.add(a)
        if m >= 2:
            u = 2*y-1
            need[i] = a, s, (u, u*z-1)
    return need, taken


def match(need, taken, moves, omit=()):
    graph, chosen, owner = {}, {}, {}
    for i, ((x, y, z), s, key) in need.items():
        u, _ = key
        right = x+s, y, z
        options = [right, (x-s, y, z)]
        if key not in omit:
            for bit in ((0, 1) if moves is None else (moves.get(key, 0),)):
                options.append((x+u*bit, y, z-u))
        graph[i] = [p for p in options if p not in taken]
        if right not in taken:
            chosen[i], owner[right] = right, i
    return bypass.augment(graph, chosen, owner)


def select(need, taken, span):
    """Optimize within bands, then put the missing transverse edges back."""
    if span < 1:
        raise ValueError('Positive span required')
    # Cut the least populated residue class across both faces.
    mass = [0]*span
    for _, _, (_, r) in need.values():
        mass[r%span] += 1
    cut = min(range(span), key=mass.__getitem__)
    bands = defaultdict(dict)
    skip = set()
    for i, record in need.items():
        u, r = record[-1]
        if r%span == cut:
            skip.add((u, r))
        bands[u, (r-cut)//span][i] = record
    moves = {}
    for part in bands.values():
        keys = sorted({k for _, _, k in part.values()}-skip)
        best = len(part)+1
        for bits in product((0, 1), repeat=len(keys)):
            trial = dict(zip(keys, bits, strict=True))
            _, missed = match(part, taken, trial, skip)
            if len(missed) < best:
                best, pick = len(missed), trial
                if not best:
                    break
        moves.update(pick)
    return moves


def choose(gs, w, t=0, span=None):
    need, taken = slots(gs, w, t)
    balance = defaultdict(int)
    for (x, y, z), _, key in need.values():
        u, _ = key
        balance[key] += int((x, y, z-u) in taken)-int((x+u, y, z-u) in taken)
    greedy = {key: int(x > 0) for key, x in balance.items()}
    first = (*match(need, taken, greedy), greedy)
    if not first[1]:
        return first
    if span is None:
        span = max(2, (len(gs)+1).bit_length()//2)
    moves = select(need, taken, span)
    choices = [moves, {}, {k: 1 for _, _, k in need.values()}]
    return min([first]+[(*match(need, taken, rule), rule) for rule in choices],
               key=lambda p: len(p[1]))


def build(head, gs, tail, w, t, chosen, missed, moves, route=ladder):
    missed = set(missed)
    x, y, z = site(t, w)
    out = [(x, y, z-j) for j in range(head, -1, -1)]
    i = 0
    while i < len(gs):
        x, y, z = site(t+i, w)
        end = site(t+i+1, w)
        m = gs[i]
        if (t+i)%w == w-1:
            out.extend(bridge(out[-1], end, m))
            i += 1
        else:
            s = end[0]-x
            a = x+int(s > 0)-y, 3*y-1, z
            if i in missed:
                assert (t+i)%w < w-2 and gs[i+1]
                b = a[0]+s, a[1], a[2]
                out.extend(route(m+1+gs[i+1], a, b, moves))
                i += 2
            else:
                b = chosen.get(i, a)
                if b != a and diff(b, (x, y, z)) in STEPS:
                    a, b = b, a
                out.extend(route(m, a, b, moves))
                i += 1
        out.append(site(t+i, w))
    x, y, z = out[-1]
    return out+[(x, y, z+j) for j in range(1, tail+1)]


def edges(h, w, t):
    points = {site(i, w) for i in range(t, t+h)}
    return sum((x+a, y+b, z+c) in points for x, y, z in points for a, b, c in STEPS)//2


def plan(word):
    h = word.count('H')
    w = max(2, isqrt(h//2))
    head, gs, tail = split(word)
    choice = choose(gs, w)
    bound = edges(h, w, 0)-9*len(choice[1])-h+1+sum(m > 0 for m in gs)
    return bound, (head, gs, tail, w, 0, *choice)


def new_class(word):
    return word.count('H') >= 4 and 4*plan(word)[0] >= 3*octahedral.upper(word)


def covered(word):
    return new_class(word) or previous.covered(word)


def fast(word):
    if word.count('H') <= 153:
        import seventy
        reference = seventy.solve(word)
        if word.count('H') < 4:
            return reference
        return max((reference, build(*plan(word)[1])), key=lambda p: score(word, p))
    path = build(*plan(word)[1])
    if passes(word, score(word, path), (3, 4)):
        return path
    return max((path, previous.fast(word)), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
