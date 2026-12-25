"""Traverse a compact three-level set in arbitrary chain order. See THREE_LEVELS.md."""
from functools import cache
import json
from pathlib import Path

import edit_strip
import endpoint_bonus
import flag_cycles
from fold import diff, score, split
import lookahead
import mixed_tiles
from overlap import passes
import scales
import shells
import strip_gate
from two_ends import reverse
import uniform
import widening

SHAPES = ((68, 76, 68), (61, 157, 26))
LOSS = endpoint_bonus.LOSS+4*96+24
PERIODS = ('0'*17+'1011111101010111111101', '0'*18+'1'*10+'00'+'1'*10)


@cache
def tables():
    def read(raw):
        return {(i, k): (u, [tuple(map(tuple, spec)) if spec else None for spec in lanes])
                for i, k, u, lanes in raw}
    data = json.loads(Path(__file__).with_name('three_level_paths.json').read_text())
    return [(list(map(tuple, sites)), read(left), read(right), orders)
            for sites, left, right, orders in data]


def bits(gaps):
    return (sum((g > 0) << i for i, g in enumerate(gaps)),
            sum((g > 1) << i for i, g in enumerate(gaps)))


def cluster(gaps):
    """The H sites and lane specifications in local ascending coordinates."""
    points, left, right, orders = tables()[len(gaps)-23]
    if any(gaps[6:-6]):
        raise ValueError('Expected a consecutive H run in the center')
    u, a = left[bits(gaps[:6])]
    v, b = right[bits(gaps[-6:][::-1])]
    return ([points[i] for i in orders[u][v]],
            a+[None]*(len(gaps)-12)+[reverse(s) for s in b[::-1]])


@cache
def masks():
    result = []
    for q, (first, mid, last) in enumerate(SHAPES):
        _, left, right, _ = tables()[q]
        fixed = lookahead.credit(1, mid)[first]+lookahead.credit(0, last)[mid]
        marked = (-1-q, mid, last)
        moves = {}
        for a, _ in left:
            for b, _ in right:
                key = a+sum((b >> j & 1) << (22+q-j) for j in range(6))
                moves[key] = first, marked, fixed+key.bit_count()
        result.append(moves)
    return result


def triples(positions):
    choices = {}
    bits = 0
    data = masks()
    for t in reversed(range(len(positions)-1)):
        bits = ((bits << 1) & 0xffffff) | int(positions[t+1] > positions[t]+1)
        for n, menu in enumerate(data, 24):
            key = bits & ((1 << (n-1))-1)
            if t+n <= len(positions) and key in menu:
                choices.setdefault((t, 0), []).append((t+n, *menu[key]))
    return choices


def plan(positions, *, recover=True):
    return endpoint_bonus.plan(positions, recover=recover, triples=triples(positions))


def prepare(kept, rows, extra=(), *, shapes_table=lookahead.catalogue):
    """Revert the one possible cap intersection and locate the other clusters."""
    ids = rows+[0]*((3-len(rows)) % 4)
    m = len(ids)//2
    replacements = []
    z = 0
    for i, j in enumerate(ids):
        if j < 0:
            q = -j-1
            if q < len(SHAPES):
                phase, shapes, n = 0, SHAPES[q], 24+q
            else:
                phase, shapes, sites, _ = extra[q-len(SHAPES)]
                n = len(sites)
            assert i % 2 == phase and tuple(ids[i+1:i+3]) == shapes[1:]
            if i <= m <= i+2:
                ids[i:i+3] = [0]*3
                # Keep nine H's. The omitted suffix makes any next bridge positive.
                kept = kept[:z+9]+kept[z+n:]
            else:
                ids[i] = shapes[0]
                replacements.append((i, z, n))
        z += shapes_table()[ids[i]][0]
    return ids, kept, replacements


def path(kept, rows, extra=(), *, shapes_table=lookahead.catalogue, get_layer=lookahead.layer):
    ids, kept, replacements = prepare(kept, rows, extra, shapes_table=shapes_table)
    m = len(ids)//2
    gaps = [j-i-1 for i, j in zip(kept, kept[1:])]
    scaffold = gaps.copy()
    for _, t, n in replacements:
        scaffold[t:t+n-1] = [0]*(n-1)
    points, lanes = lookahead.build(scaffold, ids, shapes=shapes_table, get_layer=get_layer)
    for i, t, n in replacements:
        if rows[i] >= -len(SHAPES):
            sites, specs = cluster(gaps[t:t+n-1])
        else:
            _, _, sites, specs = extra[-rows[i]-1-len(SHAPES)]
        def place(p):
            x, y, z = p
            return (x, y, z+i) if i < m else (2-x, 1-y, 2*m-i-z)
        def lane(s):
            if s is None:
                return None
            d = s[3] if i < m else diff((0, 0, 0), s[3])
            return tuple(place(p) for p in s[:3])+(d,)
        points[t:t+n] = [place(p) for p in sites]
        lanes[t:t+n-1] = [lane(s) for s in specs]
    out = [points[0]]
    for a, b, n, spec in zip(points, points[1:], gaps, lanes):
        out.extend(widening.routing(a, b, n, spec))
        out.append(b)
    return out


def guarded_strip(word):
    return widening.guarded_strip(word, optimizer=plan, builder=path)


def rate(flags):
    positions = [0]
    for b in flags:
        positions.append(positions[-1]+1+b)
    return plan(positions, recover=False)


def deficit(flags):
    m = len(flags)+1
    g = sum(flags)
    r = sum(b and (not i or not flags[i-1]) for i, b in enumerate(flags))
    t = sum(x*y*z for x, y, z in zip(flags, flags[1:], flags[2:]))
    def cost(v):
        edit = max(0, *(-((k*v+a*m+b*g+c*r+d*t)//k)
                        for k, a, b, c, d in edit_strip.RELAXED))
        return min(edit, mixed_tiles.shortfall(m, g, r, v))
    d = cost(rate(flags))
    return min(d, cost(rate(flags[::-1]))) if d else 0


def covered(word):
    return endpoint_bonus.covered(word) or ('H' in word and strip_gate.qualifies(
        [int(g > 0) for g in split(word)[1]], deficit))


def block(word, w, t):
    return max((endpoint_bonus.block(word, w, t), guarded_strip(word),
                scales.upright(guarded_strip(word[::-1])[::-1])),
               key=lambda p: score(word, p))


def fast(word):
    path = endpoint_bonus.fast(word)
    if word.count('H') < 512 or passes(word, score(word, path), (3, 4)):
        return path
    ids = [i for i, x in enumerate(word) if x == 'H']
    trial = flag_cycles.piece(word, ids, block)
    return max((path, trial), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, uniform.RATIO)):
        return path
    return shells.exact(word)
