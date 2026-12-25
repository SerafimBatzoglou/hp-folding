"""Slab returns inside axial joins at a common dyadic scale."""

import borrow_slab
import burst_strip
from burst_strip import covered, passes, upper
import flag_cycles
from fold import score
import plain_strip
import ripple
import shells
import slab_mix
import steep

RATIO = 3731, 5000


def local(word, w, *, choose=borrow_slab.best):
    """Expose the two ends of a four-layer slab. Height grows from first to last."""
    h = word.count('H')
    reserve = w+6+h//w
    data = borrow_slab.layout(word[:max(0, len(word)-reserve)])
    if w < 12 or len(data[0]) < 8:
        return [(0, 0, i) for i in range(len(word))]
    k, sides = borrow_slab.faces(data, local=True)
    assert sides[0][1] >= sides[1][1]
    _, offset, sign, chosen = choose(sides, w)
    path = borrow_slab.build(word, data, k, w, offset, sign, chosen)
    return finish(word, path, data, sides, w, offset, sign)


def finish(word, path, data, sides, w, offset, sign):
    return exit_row(word, path, sides[1][1], data[0][-1][2][-1], w, offset, sign)


def exit_row(word, path, length, y, w, offset, sign):
    x, z = ripple.location(length-1, w, offset, sign)
    # Remove the provisional terminal tail, including a possible turn repair.
    del path[path.index((x, y, z))+1:]
    dx = -1 if z % 2 else 1
    limit = w+1 if dx > 0 else -2
    path.extend((i, y, z) for i in range(x+dx, limit+dx, dx))
    if y == 1:
        y = 2
        path.append((limit, y, z))
    assert len(path)+abs(z-ripple.location(0, w, offset, sign)[1]) <= len(word)
    path.extend((limit, y, z-sign*j) for j in range(1, len(word)-len(path)+1))
    return path if sign < 0 else [(-x, -y, -z) for x, y, z in path]


def block(word, w, t):
    return max((local(word, w), slab_mix.block(word, w, t)), key=lambda p: score(word, p))


def fast(word):
    prior = burst_strip.fast(word)
    # A guarded strip may stop early on a long-gap input. Keep the old
    # 744 portfolio as well where its independent comparison applies.
    if word.count('H') >= 473 and plain_strip.new_class(word) and steep.new_class(word):
        prior = max((prior, steep.fast(word)), key=lambda p: score(word, p))
    if word.count('H') < 512 or passes(word, score(word, prior), RATIO):
        return prior
    ids = [i for i, a in enumerate(word) if a == 'H']
    walk = flag_cycles.piece(word, ids, block)
    return max((prior, walk), key=lambda p: score(word, p))


def solve(word):
    walk = fast(word)
    value = score(word, walk)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return walk
    return shells.exact(word)
