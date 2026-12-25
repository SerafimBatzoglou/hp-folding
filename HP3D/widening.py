"""Use an intervening P to increase width at a right join."""

from fold import diff, move, score, split
import flag_cycles
import guarded
import lookahead
from overlap import passes
import ports
import retained
import scales
import shells
import strip_gate as previous

# Start at flag 28 of the 43-pattern, after a bare row, in phase zero.
TILE = (3, 2, 0, 62, 64, 64, 0, 1, 15, 661, 662, 15, 2, 0, 31, 36, 41, 0)
CONSTRAINTS = ((129, -436, 0, 0), (0, 18, -43, 0), (0, -18, 43, 0),
               (0, 6, 0, -43), (0, -6, 0, 43))


def routing(start, end, count, lane):
    """The growth join has displacement (1,0,1) or its central inverse."""
    delta = diff(end, start)
    if delta not in ((1, 0, 1), (-1, 0, -1)):
        return ports.detour(count, lane)
    if not count:
        raise ValueError('Widening requires a positive bridge')
    step = delta[0], 0, 0
    first = move(start, step)
    left, right = move(first, step), move(end, step)
    return [first]+ports.detour(count-1, (left, left, right, step))


def plan(positions, *, recover=True):
    """Exact relaxed optimizer. Positions are increasing chain indices of H's."""
    if len(positions) < 3:
        return (0, [], []) if recover else 0
    index = retained.starts(positions)
    layer = retained.layer(positions, index, 0, None, growth=True)
    if not recover:
        return layer[0][0][0]-2
    return retained.trace(positions, index, [layer], growth=True)


def rate(flags):
    positions = [0]
    for bit in flags:
        positions.append(positions[-1]+bit+1)
    return plan(positions, recover=False)


def deficit(flags):
    m = len(flags)+1
    g = sum(flags)
    r = sum(b and (i == 0 or not flags[i-1]) for i, b in enumerate(flags))
    target = previous.price(m, g, r)
    def cost(t):
        near = max(436*m-129*t, abs(43*g-18*m), abs(43*r-6*m))
        return min(near, max(0, target-200*t))
    forward = cost(rate(flags))
    return min(forward, cost(rate(flags[::-1]))) if forward else 0


def new_class(word):
    flags = [int(g > 0) for g in split(word)[1]]
    return 'H' in word and previous.qualifies(flags, deficit)


def covered(word):
    return flag_cycles.covered(word) or new_class(word)


def path(kept, rows):
    rows = rows+[0]*((3-len(rows)) % 4)
    gaps = [j-i-1 for i, j in zip(kept, kept[1:])]
    sites, lanes = lookahead.build(gaps, rows)
    out = [sites[0]]
    for start, end, length, lane in zip(sites, sites[1:], gaps, lanes):
        out.extend(routing(start, end, length, lane))
        out.append(end)
    return out


def guarded_strip(word, *, optimizer=plan, builder=path):
    indices = [i for i, c in enumerate(word) if c == 'H']
    if len(indices) < 2*ports.GUARD+273:
        raise ValueError('Need at least 473 H sites')
    _, rows, kept = optimizer(indices[ports.GUARD:-ports.GUARD])
    middle = builder(kept, rows)

    def arm(site, count, direction):
        x, y, z = site
        return ([(x, y, z-k) for k in range(1, z+2)]
                +[(x+direction*k, y, -1) for k in range(1, count-z)])

    left = arm(middle[0], kept[0], -1)
    right = arm(middle[-1], len(word)-1-kept[-1], 1)
    return [(z, y, x) for x, y, z in left[::-1]+middle+right]


def block(word, w, t):
    return max((flag_cycles.block(word, w, t), guarded_strip(word),
                scales.upright(guarded_strip(word[::-1])[::-1])),
               key=lambda walk: score(word, walk))


def fast(word):
    if word.count('H') >= 273:
        trial = retained.direct(word)
        if passes(word, score(word, trial), (3, 4)):
            return trial
    prior = flag_cycles.fast(word)
    if word.count('H') < 512 or passes(word, score(word, prior), (3, 4)):
        return prior
    indices = [i for i, c in enumerate(word) if c == 'H']
    path = flag_cycles.piece(word, indices, block)
    return max((path, prior), key=lambda w: score(word, w))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
