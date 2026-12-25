"""Try both transverse options on every demand, using collision-free face routes."""

from math import isqrt

from fold import score, split
import guarded
import octahedral
import outward
from overlap import passes
import row_shift as previous
import shear
import shells
import universal_pairs


def face(a):
    return 1 if a[1] == 2 else -1


def normalize(a):
    u = face(a)
    return u*a[0], u*a[2]


def layout(gs, need, chosen, missed, fallback=True):
    """Precompute one path for each required pair of entrances."""
    targets = {-1: [], 1: []}
    consumed = set()
    for i in sorted(missed):
        if i in consumed:
            continue
        a, s, _ = need[i]
        b = a[0]+s, a[1], a[2]
        targets[face(a)].append((normalize(a), normalize(b), gs[i]+1+gs[i+1]))
        consumed.update((i, i+1))
    for i, b in chosen.items():
        if i not in consumed:
            a = need[i][0]
            targets[face(a)].append((normalize(a), normalize(b), gs[i]))
    paths = {}
    for u, pairs in targets.items():
        ladders = shear.route(pairs)
        if ladders is None:
            if not fallback:
                return None
            if 21 <= len(pairs) <= 24:
                ladders = universal_pairs.route(pairs)
        if ladders is None:
            try:
                ladders = outward.route(pairs)
            except outward.Obstruction:
                return None
        for path in ladders:
            translated = [(u*x, int(u > 0)+u*(1+j), u*r) for x, r, j in path]
            paths[translated[0]] = translated
    return paths


def route(m, a, b, paths):
    if m < 2:
        return [a] if m else []
    line = paths[a] if a in paths else paths[b][::-1]
    assert len(line) == m and line[0] == a and line[-1] == b
    return line


def plan(word, w=None, t=0, fallback=True):
    h = word.count('H')
    if h < 4:
        return None
    if w is None:
        w = max(2, isqrt(h//2))
    head, gs, tail = split(word)
    need, taken = previous.slots(gs, w, t)
    chosen, missed = previous.match(need, taken, None)
    paths = layout(gs, need, chosen, missed, fallback)
    if paths is None:
        return None
    value = previous.edges(h, w, t)-gs.count(0)-9*len(missed)
    return value, (head, gs, tail, w, t, chosen, missed, paths, route)


def new_class(word):
    trial = plan(word)
    return trial is not None and 4*trial[0] >= 3*octahedral.upper(word)


def covered(word):
    return new_class(word) or previous.covered(word)


def fast(word):
    trial = plan(word)
    if trial is None:
        return previous.fast(word)
    path = previous.build(*trial[1])
    if passes(word, score(word, path), (3, 4)):
        return path
    return max((path, previous.fast(word)), key=lambda p: score(word, p))


def solve(word):
    path = fast(word)
    value = score(word, path)
    if passes(word, value, (3, 4)) or (not covered(word) and passes(word, value, guarded.RATIO)):
        return path
    return shells.exact(word)
