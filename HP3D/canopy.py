"""Route entire stretches of gaps above two full return lines. See CANOPY.md."""

from dataclasses import dataclass
from math import isqrt

import borrow
import drift
import ports
from fold import diff, ladder, move, score, split
from scales import join

SQUARE = 48
FIRST_LIMIT = 1 << 19


@dataclass(frozen=True)
class Tile:
    width: int
    flags: tuple
    sites: tuple


FULL = Tile(2, (0,)*6, ((0, 0), (0, 1), (0, 2), (1, 2), (1, 1), (1, 0)))


def span(group):
    return len(group)+sum(m >= 2 for m in group)-int(group[0] >= 2)


def canopy(group, extra):
    """A tile with three initial zeros, a nonempty group and 2*span+extra zeros."""
    u, r = divmod(extra, 3)
    short = group[0] >= 2
    x = int(r != 0)
    seq = [(0, 0), (0, 1), (x, 1 if r == 1 else 2)]
    for i, m in enumerate(group):
        if not i and r == 1:
            seq.append((1, 2))
            if short:
                seq.append((2, 3))
            x = 2
        elif i == 0 and short:
            seq.extend(((x, 3), (x+1, 3)))
            x += 1
        else:
            x += 1
            if m:
                seq.append((x, 3))
            if m >= 2:
                x += 1
                seq.append((x, 3))
        seq.append((x, 2))
    for _ in range(u):
        x += 1
        seq.append((x, 2))
    seq.extend((a, 1) for a in range(x, int(r == 1), -1))
    seq.extend((a, 0) for a in range(1, x+1))
    flags = (0,)*3+tuple(group)+(0,)*(2*span(group)+extra)
    return Tile(x+1, flags, tuple(seq))


def rows(tiles, w):
    x = y = z = 0
    s = 1
    for tile in tiles:
        yield x, y, z, s, tile
        x += s*(tile.width-1)
        if s == 1 and x >= w-1:
            y = 1-y
            s = -1
        elif s == -1 and x <= 0:
            z += 1
            s = 1
        else:
            x += s


def strip(tiles, w):
    path = []
    for x, y, z, s, tile in rows(tiles, w):
        a = int(s < 0)-y
        b = 2*y-1
        cells = iter((x+s*i+a*j, y+b*j, z) for i, j in tile.sites)
        for m in tile.flags:
            if m == 1:
                path.append(next(cells))
            elif m > 1:
                path.extend(ladder(m, next(cells), next(cells), (a, b, 0)))
            path.append(next(cells))
    return path


def substring(flags):
    return 'H'+''.join('P'*m+'H' for m in flags[1:])


def slab(tiles):
    bound = max(t.width for t in tiles)
    n = sum(len(t.flags) for t in tiles)
    w = 1+isqrt(((bound+1)*n-1)//4)
    word = ''.join(substring(t.flags) for t in tiles)
    return max((strip(tiles, a) for a in sorted({bound, w})), key=lambda p: score(word, p))


def append(path, piece):
    if not path:
        path.extend(piece)
    else:
        shift = diff(move(path[-1], (0, 0, 1)), piece[0])
        path.extend(move(p, shift) for p in piece)


def tower(tile):
    """Compact the trailing HH run into 48 by 48 squares at fresh heights."""
    flags = tile.flags
    k = 1+max(i for i, m in enumerate(flags) if m > 0)
    result = drift.drift(substring(flags[:k]))
    base = drift.rectangle(SQUARE, SQUARE)
    stack = []
    for i in range(len(flags)-k):
        z, j = divmod(i, len(base))
        x, y = base[-1-j if z % 2 else j]
        stack.append((x, y, z))
    append(result, stack)
    return result


def assemble(tiles, limit, towers):
    path = []
    i = 0
    for j, tile in enumerate(tiles):
        if tile.width > limit:
            if j > i:
                append(path, slab(tiles[i:j]))
            if j not in towers:
                towers[j] = tower(tile)
            append(path, towers[j])
            i = j+1
    if i < len(tiles):
        append(path, slab(tiles[i:]))
    # The three zeros originally at the end were used at the start.
    path = path[3:]
    path.extend([move(path[-1], (0, 0, 1), d) for d in range(1, 4)])
    return path


def covered(flags, clusters):
    tiles = []
    for i, j, end in clusters:
        data = flags[i:j]
        count, extra = divmod(end-j-3-2*span(data), 6)
        assert count >= 0
        tiles.append(canopy(data, extra))
        tiles.extend([FULL]*count)
    largest = max(t.width for t in tiles)
    limits = [largest]
    w = FIRST_LIMIT
    while w < largest:
        limits.append(w)
        w *= 2
    word = letters(flags[clusters[0][0]:clusters[-1][-1]])
    towers = {}
    return max((assemble(tiles, bound, towers) for bound in limits),
               key=lambda p: score(word, p))


def letters(flags):
    return ''.join('P'*m+'H' for m in flags)


def regions(flags, merge=True):
    """Partition incoming flags into end pieces, covered intervals and the rest."""
    h = len(flags)
    i = 0
    while i < h and not flags[i]:
        i += 1
    output = [(0, i, 'end', [])]
    groups = []
    while i < h:
        j, longs = i, 0
        while j < h and flags[j]:
            longs += int(flags[j] > 1)
            j += 1
        end = j
        while end < h and not flags[end]:
            end += 1
        groups.append((i, j, end, longs))
        i = end

    chunks = []
    while groups:
        i, j, end, longs = groups.pop()
        z = end-j
        kind = 'rest'
        if z >= 3+2*(j-i+longs-int(flags[i] > 1)):
            kind = 'covered'
            while merge and groups:
                left, _, _, add = groups[-1]
                t = j-left+longs+add-int(flags[left] > 1)
                if z < 3+2*t:
                    break
                groups.pop()
                longs += add
                i = left
        elif end == h:
            kind = 'end'
        chunks.append((kind, i, j, end))
    while chunks:
        kind, i, j, end = chunks.pop()
        data = []
        start = i
        if kind == 'covered':
            data.append((i, j, end))
        while kind != 'end' and chunks and chunks[-1][0] == kind:
            _, i, j, end = chunks.pop()
            if kind == 'covered':
                data.append((i, j, end))
        output.append((start, end, kind, data))
    return output


def longest(parts):
    """Keep a single covered interval and the two end bonuses."""
    choices = [(b-a, a) for a, b, kind, _ in parts if kind == 'covered']
    if len(choices) < 2:
        return parts
    _, keep = max(choices)
    result = []
    for a, b, kind, clusters in parts:
        if kind == 'end' or a == keep:
            result.append((a, b, kind, clusters))
        elif result[-1][2] == 'rest':
            result[-1] = (result[-1][0], b, 'rest', [])
        else:
            result.append((a, b, 'rest', []))
    return result


def arbitrary(word):
    # Reserve two more H's at the beginning to keep all transverse routes
    # strictly above the first site. The last full block already reserves two.
    best = max((drift.drift(word), borrow.borrow(word)), key=lambda p: score(word, p))
    indices = [i for i, c in enumerate(word) if c == 'H'][2:]
    if len(indices)+2 >= 299:
        best = max((best, ports.ports(word)), key=lambda p: score(word, p))
    a = (max(1, (len(indices)-1).bit_length())-1).bit_length()
    size = 512
    while size <= len(indices):
        w = size >> max(3, a//2)
        t = max(1, min(size >> a, w//4))
        if w >= 2*t+6:
            other = join(word, indices, size, lambda s: ports.block(s, w, t))
            best = max((best, other), key=lambda p: score(word, p))
        size *= 2
    return best


def pieces(flags, parts):
    path = []
    for i, j, kind, clusters in parts:
        if kind == 'covered':
            piece = covered(flags, clusters)
        elif kind == 'end':
            piece = drift.drift(letters(flags[i:j]))
        else:
            piece = arbitrary(letters(flags[i:j]))
        append(path, piece)
    return path


def coverage(word):
    """H populations in the largest guaranteed region and in the whole word."""
    lead, gs, _ = split(word)
    if lead == len(word):
        return 0, 0
    sizes = []
    for seq in (gs, gs[::-1]):
        for merge in (False, True):
            parts = longest(regions([0]+seq, merge))
            sizes.append(sum(b-a for a, b, kind, _ in parts if kind != 'rest'))
    return max(sizes), len(gs)+1


def finite(word):
    """A linear-time sufficient test with explicit allowances for every piece."""
    lead, gs, _ = split(word)
    if lead == len(word):
        return True
    for seq in (gs, gs[::-1]):
        flags = [0]+seq
        for merge in (False, True):
            all_parts = regions(flags, merge)
            for parts in (all_parts, longest(all_parts)):
                margin = 0  # in sixtieths
                for a, b, kind, groups in parts:
                    n = b-a
                    if kind == 'rest':
                        margin -= 12*n+60*734
                    elif kind == 'end':
                        margin += 25*n-60*921
                    else:
                        size = 2
                        for i, j, end in groups:
                            t = span(flags[i:j])
                            u, v = divmod((end-j-3-2*t) % 6, 3)
                            size = max(size, 1+t+u+int(v > 0))
                        root = 1+isqrt((size+1)*n-1)
                        margin += 25*n-60*(36+20*root+50*(size+1))
                if margin >= 0:
                    return True
    return False


def candidate(word):
    lead, gs, tail = split(word)
    if lead == len(word):
        return [(i, 0, 0) for i in range(lead)]
    flags = [0]+gs
    menus = []
    for merge in (False, True):
        all_parts = regions(flags, merge)
        for parts in (all_parts, longest(all_parts)):
            if parts not in menus:
                menus.append(parts)
    core = word[lead:len(word)-tail]
    path = max((pieces(flags, parts) for parts in menus), key=lambda p: score(core, p))
    down = [move(path[0], (0, 0, -1), d) for d in range(lead, 0, -1)]
    up = [move(path[-1], (0, 0, 1), d) for d in range(1, tail+1)]
    return down+path+up


def solve(word):
    return max((ports.solve(word), candidate(word), candidate(word[::-1])[::-1]),
               key=lambda p: score(word, p))


if __name__ == '__main__':
    import sys
    s = sys.argv[1]
    walk = solve(s)
    print(score(s, walk), walk)
