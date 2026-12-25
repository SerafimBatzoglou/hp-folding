"""Swap two middle stations at a bend of the FCC sheet, then return."""

from functools import cache
from itertools import product
from math import isqrt

from bend_sheet import frame
from fold import STEPS, bridge, diff, score, split
import plain_strip
from plain_strip import RATIO, passes, upper
import shells
from special import site


@cache
def options(pair, y, bits, turns):
    """Return lower, same and upper slot masks, holes, swap direction and spares."""
    here = sum(1 << j for j in range(2) if pair[j])
    spare = [(0, (1-2*y)*(1-2*bits[j])) if pair[j] == 2 and not pair[1-j]
             else ((1-2*y)*(1-2*bits[j]),) if pair[j] == 2
             else (None,) for j in range(2)]
    out = []
    for assignment in product(*spare):
        used = [0, here, 0]
        for j, dz in enumerate(assignment):
            if dz is not None:
                used[1+dz] |= 1 << (j if dz else 1-j)
        out.append((*used, 0, 0, assignment))
    if turns and pair == (2, 2) and bits[0] != bits[1]:
        dz = 1-2*bits[0]
        out.append((3 if dz < 0 else 0, 3, 3 if dz > 0 else 0, 0, dz, (dz, dz)))
    if here == 3 and 2 in pair:
        out.append((0, 3, 0, 1, 0, ()))
    return tuple(out)


def band(pairs, y, bits, turns=True):
    """Optimize one face of two consecutive step columns from bottom to top."""
    cost, history = {(0, 0): 0}, []
    for z, pair in enumerate(pairs):
        nxt, choices = {}, {}
        for move in options(pair, y, bits, turns):
            down, own, up, holes, swap, _ = move
            if swap and not 0 <= z+swap < len(pairs):
                continue
            for state, old in cost.items():
                lo, cur = state
                if lo & down or cur & own:
                    continue
                dest = cur | own, up
                if old+holes < nxt.get(dest, len(pairs)+1):
                    nxt[dest] = old+holes
                    choices[dest] = state, move
        history.append(choices)
        cost = nxt
    state = min(cost, key=cost.get)
    total, path = cost[state], []
    for choices in reversed(history):
        state, move = choices[state]
        path.append(move)
    return total, path[::-1]


def index(x, y, z, w):
    """Within-row gap index given the lesser abscissa of the step."""
    b = y ^ (z % 2)
    return (2*z+b)*w+(w-2-x if b else x)


def plan(gs, w, phase=0, turns=True):
    """Input includes padding to complete all levels."""
    assert w >= 2 and (len(gs)+1) % (2*w) == 0 and phase in (0, 1)
    n = (len(gs)+1)//(2*w)
    bits = [0]*(w-1)
    holes = 0
    swaps, skips, tips = {}, set(), {}
    for x in range(-phase, w-1, 2):
        pairs = [[tuple(min(2, gs[index(t, y, z, w)]) if 0 <= t < w-1 else 0
                        for t in (x, x+1)) for z in range(n)] for y in (0, 1)]

        def trial(bb):
            left, right = (band(pairs[y], y, bb, turns) for y in (0, 1))
            return 9*(left[0]+right[0])+sum(bb), bb, left, right

        _, bb, *moves = min(trial(b) for b in product((0, 1), repeat=2)
                            if all(not b[j] or 0 <= x+j < w-1 for j in range(2)))
        for j in (0, 1):
            if 0 <= x+j < w-1:
                bits[x+j] = bb[j]
        for y, (missing, choices) in enumerate(moves):
            holes += missing
            for z, (_, _, _, omit, dz, spares) in enumerate(choices):
                if dz:
                    # Both slots of the neighbor are used. Its two steps are HH.
                    assert pairs[y][z+dz] == (0, 0)
                    swaps[x+1, y, z] = dz
                    swaps[x+1, y, z+dz] = -dz
                if omit:
                    skips.add(min(index(t, y, z, w) for t in (x, x+1)))
                for j, target in enumerate(spares):
                    if target is not None:
                        i = index(x+j, y, z, w)
                        tips[i] = (x+j if target else x+1-j, y, z+target)
    assert holes == len(skips)
    return 9*holes+sum(bits), bits, swaps, skips, tips


def build(head, gs, tail, plan_data, lanes=None):
    _, bits, swaps, skips, tips = plan_data
    w = len(bits)+1
    station, slot, route = frame(bits)

    def location(i):
        x, y, z = station(i)
        return x, y, z+swaps.get(site(i, w), 0)

    def own(i):
        x, y, z = site(i, w)
        if lanes is not None:
            z = lanes[i]
        return slot((x-(i//w % 2), y, z))

    path = [(0, 0, -k) for k in range(head, -1, -1)]
    i = 0
    while i < len(gs):
        m = gs[i]
        if i % w == w-1:
            path.extend(bridge(path[-1], location(i+1), m))
        elif i in skips:
            path.extend(route(m+1+gs[i+1], own(i), own(i+1)))
            i += 1
        elif m:
            a, b = own(i), slot(tips[i]) if m > 1 else own(i)
            if diff(a, path[-1]) not in STEPS or diff(b, location(i+1)) not in STEPS:
                a, b = b, a
            path.extend(route(m, a, b))
        i += 1
        path.append(location(i))
    x, y, z = path[-1]
    path.extend((x, y, z+i) for i in range(1, tail+1))
    return path


def sheet(word, w=None, turns=True):
    h = word.count('H')
    if not h:
        raise ValueError('Need an H')
    w = max(2, isqrt(h//2)) if w is None else w
    head, gs, tail = split(word)
    positives = sum(m > 0 for m in gs)
    pads = (-h) % (2*w)
    if pads:
        gs.extend([tail]+[0]*(pads-1))
        tail = 0
    layout = min((plan(gs, w, t, turns) for t in (0, 1)), key=lambda item: item[0])
    n = (h+pads)//(2*w)
    bound = 9*w*n-5*w-5*n+2-layout[0]-9*pads-h+1+positives
    return build(head, gs, tail, layout)[:len(word)], layout, bound


def new_class(word):
    return 'H' in word and 4*sheet(word)[2] >= 3*upper(word)


def covered(word):
    return new_class(word) or plain_strip.covered(word)


def fast(word):
    if 'H' not in word:
        return plain_strip.fast(word)
    path = sheet(word)[0]
    if passes(word, score(word, path), (3, 4)):
        return path
    return max((path, plain_strip.fast(word)), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
