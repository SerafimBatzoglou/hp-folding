"""Dense layers with short corners, inserted between ordinary DRIFT layers."""
import drift
from elbow import block as old_block, solve as previous
from fold import score, split
from scales import join


# Bottom width, height in the layer, left and right offsets.
TILES = (
    (4, 4, 0, 1), (4, 4, 0, 2), (4, 6, 1, 1), (4, 6, 2, 2), (4, 6, 3, 1),
    (4, 8, 4, 2), (5, 4, 1, 2), (5, 6, 0, 3), (5, 6, 1, 1), (5, 6, 1, 2),
    (5, 6, 1, 3), (5, 6, 2, 2), (5, 6, 3, 1), (5, 8, 2, 2), (5, 8, 4, 2),
    (6, 6, 0, 3), (6, 6, 0, 4), (6, 6, 1, 2), (6, 6, 1, 3), (6, 6, 1, 4),
    (6, 6, 2, 2), (6, 8, 1, 4), (6, 8, 2, 3), (6, 8, 2, 4), (6, 8, 3, 3),
    (7, 6, 0, 4), (7, 6, 1, 2), (7, 6, 1, 3), (7, 6, 1, 4), (7, 8, 1, 3),
    (7, 8, 1, 4), (7, 8, 2, 4), (8, 6, 0, 4),
)


def tile(w, m, a, b):
    row = []
    back = []
    for y in range(m):
        left = -min(a, max(0, y-1))
        right = w-1-max(0, y-m+1+b)
        back.append((left, y))
        row.extend((x, y) for x in range(left+1, right+1)[::1-2*(y % 2)])
    return [back[0]]+row+back[:0:-1]


def shapes(h):
    return [drift.bar(i) for i in range(5)]+[s for c in TILES if len(s := tile(*c)) <= h]


def taper(word):
    lead, gs, tail = split(word)
    if lead == len(word):
        return [(i, 0, 0) for i in range(lead)]
    _, planes = drift.plan(gs, shapes(len(gs)+1))
    return drift.build(lead, gs, tail, planes)


def block(word):
    return max((old_block(word), taper(word)), key=lambda path: score(word, path))


def solve(word):
    best = max((previous(word), taper(word)), key=lambda path: score(word, path))
    indices = [i for i, x in enumerate(word) if x == 'H']
    size = 128
    while size <= len(indices):
        other = join(word, indices, size, block)
        best = max((best, other), key=lambda path: score(word, path))
        size *= 2
    return best


if __name__ == '__main__':
    import sys

    s = sys.argv[1]
    path = solve(s)
    print(score(s, path), path)
