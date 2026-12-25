"""Use both the sides and the fronts of a three-level strip. See CROSSING.md."""
from functools import cache
import json
from pathlib import Path

import edit_strip
import endpoint_bonus
import flag_cycles
from fold import score, split
import lookahead
from overlap import passes
import scales
import shells
import strip_gate
import three_levels
import uniform
import widening


@cache
def paths():
    data = json.loads(Path(__file__).with_name('crossing_paths.json').read_text())
    return [(p, tuple(labels), list(map(tuple, h)),
             [tuple(map(tuple, s)) if s else None for s in routes])
            for p, labels, h, routes in data]


@cache
def menu(*, original=False):
    data = {}
    for index, (p, (a, b, c), h, routes) in enumerate(paths()):
        if original and index >= 42:
            break
        key = sum((s is not None) << i for i, s in enumerate(routes))
        credit = lookahead.credit(1-p, b, True)[a]+lookahead.credit(p, c, True)[b]
        tag = -1-len(three_levels.SHAPES)-index
        mask = key
        while True:
            options = data.setdefault((len(h), mask), {})
            new = credit+mask.bit_count(), (tag, b, c)
            if (p, a, c) not in options or options[p, a, c][0] < new[0]:
                options[p, a, c] = new
            if not mask:
                break
            mask = (mask-1) & key
    return {k: [(p, a, rows, v) for (p, a, _), (v, rows) in d.items()]
            for k, d in data.items()}


def triples(positions):
    choices = three_levels.triples(positions)
    table = menu()
    bits = 0
    for t in reversed(range(len(positions)-1)):
        bits = ((bits << 1) & 8191) | int(positions[t+1] > positions[t]+1)
        for n in range(10, min(14, len(positions)-t)+1):
            key = bits & ((1 << (n-1))-1)
            for p, first, rows, v in table.get((n, key), ()):
                choices.setdefault((t, p), []).append((t+n, first, rows, v))
    return choices


def plan(positions, *, recover=True):
    return endpoint_bonus.plan(positions, recover=recover, triples=triples(positions))


def path(kept, rows):
    return three_levels.path(kept, rows, paths())


def guarded_strip(word):
    return widening.guarded_strip(word, optimizer=plan, builder=path)


def rate(flags):
    positions = [0]
    for b in flags:
        positions.append(positions[-1]+1+b)
    return plan(positions, recover=False)


def deficit(flags):
    g = sum(flags)
    r = sum(b and (not i or not flags[i-1]) for i, b in enumerate(flags))
    t = sum(x*y*z for x, y, z in zip(flags, flags[1:], flags[2:]))
    def cost(v):
        return max(0, *(-((k*v+a*(len(flags)+1)+b*g+c*r+d*t)//k)
                        for k, a, b, c, d in edit_strip.RELAXED))
    d = cost(rate(flags))
    return min(d, cost(rate(flags[::-1]))) if d else 0


def covered(word):
    return three_levels.covered(word) or ('H' in word and strip_gate.qualifies(
        [int(g > 0) for g in split(word)[1]], deficit))


def block(word, w, t):
    return max((three_levels.block(word, w, t), guarded_strip(word),
                scales.upright(guarded_strip(word[::-1])[::-1])),
               key=lambda p: score(word, p))


def fast(word):
    path = three_levels.fast(word)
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
