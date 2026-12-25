"""Choose a common turn at each column to steer long gaps above or below."""

from collections import defaultdict
from itertools import product
from math import isqrt

import bypass
from fold import STEPS, bridge, diff, score, split
from row_shift import ladder
import shells
import slide_strip
from slide_strip import RATIO, passes, upper
from special import site


def records(gs, w, t):
    """Slots indexed by lower x of the step, face, unsheared height."""
    taken, need = set(), {}
    for i, m in enumerate(gs):
        if not m or (t+i+1) % w == 0:
            continue
        x, y, z = site(t+i, w)
        s = 1-2*((t+i)//w % 2)
        a = (x-int(s < 0), y, z)
        taken.add(a)
        if m > 1:
            need[i] = a, s
    return taken, need


def vertical(a, bit):
    x, y, z = a
    return x, y, z+(1-2*y)*(1-2*bit)


def matching(taken, need, bits, left=-2, right=None):
    graph, assigned, owner = {}, {}, {}
    for i, (a, s) in need.items():
        x, y, z = a
        slots = [(x+s, y, z), (x-s, y, z), vertical(a, bits[x])]
        graph[i] = [p for p in slots if p not in taken and left <= p[0]
                    and (right is None or p[0] < right)]
        if slots[0] in graph[i]:
            assigned[i], owner[slots[0]] = slots[0], i
    return bypass.augment(graph, assigned, owner)


def select(taken, need, w, span):
    # Cut the residue class with the fewest incident horizontal edges.
    mass = [0]*span
    for (x, y, z), _ in need.values():
        for u in (x-1, x+1):
            if 0 <= u < w-1 and (u, y, z) not in taken:
                mass[max(x, u) % span] += 1
    cut = mass.index(min(mass))
    blocks = defaultdict(dict)
    for i, record in need.items():
        x = record[0][0]
        blocks[cut+span*((x-cut)//span)][i] = record
    bits = [0]*(w-1)
    for start, local in blocks.items():
        lo = start if start > 0 else -1
        hi = start+span if start+span < w-1 else w
        keys = sorted({a[0] for a, _ in local.values()})
        best = len(local)+1
        for trial in product((0, 1), repeat=len(keys)):
            rule = dict(zip(keys, trial))
            lost = len(matching(taken, local, rule, lo, hi)[1])
            if lost < best:
                best = lost
                for x in keys:
                    bits[x] = rule[x]
                if not lost:
                    break
    return bits


def choose(gs, w, t=0, span=None):
    assert w >= 2 and 0 <= t < 4*w
    taken, need = records(gs, w, t)
    balance = [0]*(w-1)
    for a, _ in need.values():
        balance[a[0]] += (vertical(a, 0) in taken)-(vertical(a, 1) in taken)
    greedy = [int(b > 0) for b in balance]
    best = (*matching(taken, need, greedy), greedy)
    if not best[1]:
        return best
    if span is None:
        span = max(2, (len(gs)+1).bit_length()//2)
    for bits in (select(taken, need, w, span), [0]*(w-1), [1]*(w-1)):
        answer = matching(taken, need, bits)
        if len(answer[1]) < len(best[1]):
            best = (*answer, bits)
    return best


def frame(bits):
    w = len(bits)+1
    shifts = [0]
    for b in bits:
        shifts.append(shifts[-1]-b)
    def station(i):
        x, y, z = site(i, w)
        return x, y, z+shifts[x]
    def slot(a):
        x, y, z = a
        return x+1-y, 3*y-1, z+shifts[min(w-1, max(0, x+y))]
    moves = {}
    for x in range(-1, w-1):
        for y in range(2):
            i = x+y
            moves[2*y-1, x if y else -x-2] = bits[i] if 0 <= i < w-1 else 0
    def route(m, a, b):
        flip = lambda p: (p[2], p[1], p[0])
        return [flip(p) for p in ladder(m, flip(a), flip(b), moves)]
    return station, slot, route


def build(head, gs, tail, t, assigned, missed, bits):
    w = len(bits)+1
    station, slot, route = frame(bits)
    missed = set(missed)
    x, y, z = station(t)
    path = [(x, y, z-i) for i in range(head, -1, -1)]
    i = 0
    while i < len(gs):
        m = gs[i]
        if (t+i+1) % w == 0:
            path.extend(bridge(path[-1], station(t+i+1), m))
            i += 1
        elif not m:
            i += 1
        else:
            x, y, z = site(t+i, w)
            s = 1-2*((t+i)//w % 2)
            own = (x-int(s < 0), y, z)
            a = slot(own)
            if i in missed:
                assert (t+i) % w < w-2 and gs[i+1]
                b = slot((own[0]+s, y, z))
                path.extend(route(m+1+gs[i+1], a, b))
                i += 2
            else:
                b = slot(assigned.get(i, own))
                if diff(b, path[-1]) in STEPS:
                    a, b = b, a
                path.extend(route(m, a, b))
                i += 1
        path.append(station(t+i))
    x, y, z = path[-1]
    path.extend((x, y, z+i) for i in range(1, tail+1))
    return path


def plan(word, w=None, t=0):
    h = word.count('H')
    assert h
    if w is None:
        w = max(2, isqrt(h//2))
    head, gs, tail = split(word)
    result = choose(gs, w, t)
    station = frame(result[2])[0]
    cloud = {station(t+i) for i in range(h)}
    edges = sum((x+a, y+b, z+c) in cloud for x, y, z in cloud for a, b, c in STEPS)//2
    bound = edges-h+1+sum(m > 0 for m in gs)-9*len(result[1])
    return bound, (head, gs, tail, t, *result)


def new_class(word):
    return 'H' in word and 4*plan(word)[0] >= 3*upper(word)


def covered(word):
    return new_class(word) or slide_strip.covered(word)


def fast(word):
    if 'H' in word:
        path = build(*plan(word)[1])
        if passes(word, score(word, path), (3, 4)):
            return path
        return max((path, slide_strip.fast(word)), key=lambda w: score(word, w))
    return slide_strip.fast(word)


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
