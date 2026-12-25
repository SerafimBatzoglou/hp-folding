"""Move the descending side one unit and optimize its exact width correction."""

from functools import cache

import crossing
import endpoint_bonus
from fold import move, score, split
import lookahead
import ports
import retained
import shells
import steep
from steep import RATIO, passes, upper
import three_levels
import widening

RIGHT = (1, 0, 0)
MINIMUM = 342
PACKET = (47, 47, 56, 61, 68, 76)


def accepts(bits):
    if len(bits) != 39 or 22*bits.count('1')+9*bits.count('01') < 309:
        return False
    at = 0
    for j in PACKET:
        k, _, allowed, _ = lookahead.catalogue()[j]
        if int(bits[at:at+k-1][::-1], 2) not in allowed:
            return False
        at += k
    return True


def packets(word):
    """Read complete blocks with at most 38 unconstrained flags on either end."""
    flags = ''.join('1' if m else '0' for m in split(word)[1])
    return any(all(accepts(flags[j:j+39]) for j in range(i, len(flags)-38, 39))
               for i in range(39))


def correction(j):
    """Half-contact units per level."""
    return 1 if lookahead.catalogue()[j][1] == 4 else -3


@cache
def credit(p, j, growth=False):
    b = correction(j)
    return bytes(255 if x == 255 else 2*x+b for x in lookahead.credit(p, j, growth))


def triples(positions):
    # Internal credit is already scaled in the triples argument of retained.layer.
    return {key: [(end, first, rows, 2*v+correction(rows[1])+correction(rows[2]))
                  for end, first, rows, v in entries]
            for key, entries in crossing.triples(positions).items()}


def plan(positions, *, recover=True):
    if len(positions) < 3:
        return (0, [], []) if recover else 0
    index = retained.starts(positions)
    options = dict(growth=True, moves=endpoint_bonus.moves, triples=triples(positions),
                   credit=credit, unit=2)
    layer = retained.layer(positions, index, 0, None, **options)
    if not recover:
        return layer[0][0][0]-3
    value, rows, kept = retained.trace(positions, index, [layer], **options)
    assert len(positions) < MINIMUM or len(rows) >= 8
    return value, rows, kept


def path(kept, rows):
    """Translate after bending, replacing only the cap's outgoing link."""
    original = crossing.path(kept, rows)
    ids, active, _ = three_levels.prepare(kept, rows, crossing.paths())
    m = len(ids)//2
    j = sum(lookahead.catalogue()[i][0] for i in ids[:m+1])
    a, b = active[j-1]-kept[0], active[j]-kept[0]
    assert original[a] == (2, 1, m) and original[b] == (2, 1, m-1)
    output = original[:a+1]
    if b > a+1:
        first = (3, 1, m)
        output.append(first)
        # Translate the ordinary descending join by one, with one fewer bead.
        lower = move(original[b], RIGHT)
        lane = (lower, first, lower, RIGHT)
        output.extend(move(p, RIGHT) for p in ports.detour(b-a-2, lane))
    output.extend(move(p, RIGHT) for p in original[b:])
    return output


def guarded(word):
    return widening.guarded_strip(word, optimizer=plan, builder=path)


def payment(word):
    positions = [i for i, c in enumerate(word) if c == 'H']
    return plan(positions[ports.GUARD:-ports.GUARD], recover=False)


def new_class(word):
    h = word.count('H')
    if h < MINIMUM+2*ports.GUARD:
        return False
    return 10**6*(2*payment(word)-3*upper(word)) >= 4*h


def covered(word):
    return steep.covered(word) or packets(word) or packets(word[::-1]) or new_class(word)


def fast(word):
    prior = steep.fast(word)
    if word.count('H') < MINIMUM+2*ports.GUARD or passes(word, score(word, prior), (3, 4)):
        return prior
    candidates = [prior, guarded(word)]
    if packets(word[::-1]):
        candidates.append(guarded(word[::-1])[::-1])
    return max(candidates, key=lambda w: score(word, w))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, RATIO)):
        return path
    return shells.exact(word)
