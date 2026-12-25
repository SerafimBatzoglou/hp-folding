"""Dense four-row paths with flexible turns. See INLAY.md."""

from dataclasses import dataclass
from math import isqrt

import diagonal
from drift import route
from fold import ladder, score, split

# Flags include the incoming gap. Pairs are x and outward depth.
# Two P positions at a long gap denote the starts of its two rays.
TABLE = {
    '0': '00',
    '00': '0010',
    '000': '001110',
    '0000': '00011110',
    '0010': '0001121110',
    '00100': '000111211020',
    '0020': '000102121110',
    '00200': '00011122211020',
    '00110': '00011211211020',
    '001100': '0001121122211020',
    '00120': '0010110112222120',
    '001200': '000111102132312030',
    '00210': '0001122211211020',
    '002100': '000102121122211020',
    '0022000': '0001021211223221102030',
    '00220000': '000102121122322110203130',
    '001210': '00101101122221312030',
    '0012100': '0010110112222132312030',
    '00122000': '00101101122221324231203040',
    '001220000': '0010110112222132423120304140',
    '0022100': '000102121122323121102030',
    '00221000': '00010212112232312110203040',
    '00122100': '0010110112222132424131203040',
    '001221000': '001011011222213242413120304050',
}


@dataclass(frozen=True)
class Tile:
    flags: str
    sites: tuple
    width: int
    outer: int
    base: int
    shared: int

    def cost(self, w):
        # Eight times w times the charge in INLAY (4).
        return w*(18*self.outer+42*self.base-4*self.shared+4*self.width)+225*self.width


def menu():
    for flags, text in TABLE.items():
        cells = tuple((int(text[i]), int(text[i+1])) for i in range(0, len(text), 2))
        can_extend = flags.strip('0') and cells[-1][0] < 5
        for extra in ((0, 1) if can_extend else (0,)):
            n = cells[-1][0]+1
            seq = flags+'00'*extra
            path = cells+((n, 1), (n, 0))*extra
            it = iter(path)
            occupied = set()
            for c in seq:
                for _ in range(int(c)):
                    next(it)
                occupied.add(next(it))
            holes = {x for x in range(n+extra) if (x, 1) not in occupied}
            yield Tile(seq, path, n+extra, len(holes), 0, sum(i+1 in holes for i in holes))
    yield Tile('1', (), 1, 1, 0, 0)
    yield Tile('2', (), 2, 2, 1, 2)


TILES = tuple(menu())


def width(h):
    return max(8, 1+isqrt((3*h-1)//2))


def plan(gs, w):
    """Prefer a list of complete tiles with small deletion and width costs."""
    flags = '00'+''.join(str(min(2, n)) for n in gs)+'000'
    choices = [[] for _ in range(3)]
    for tile in TILES:
        choices[int(tile.flags[0])].append((tile.flags, tile.cost(w), tile))
    dp = [0]*(len(flags)+1)
    steps = [None]*len(flags)
    for i in reversed(range(len(flags))):
        best = None
        for code, price, tile in choices[int(flags[i])]:
            if flags.startswith(code, i):
                val = price+dp[i+len(code)]
                if best is None or val < best:
                    best = val
                    steps[i] = tile
        dp[i] = best
    i = 0
    result = []
    while i < len(flags):
        tile = steps[i]
        result.append(tile)
        i += len(tile.flags)
    return dp[0], result


def place(tiles, w):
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


def build(lead, gs, tail, tiles, w):
    gaps = [0, 0]+list(gs)+[0, 0, 0]
    i = 0
    path = []
    for x, y, z, s, tile in place(tiles, w):
        shift = int(s < 0)-y
        def point(a, depth):
            return x+s*a+shift*depth, y+(2*y-1)*depth, z
        v = (shift, 2*y-1, 0)
        if tile.flags == '1':
            start = point(0, 0)
            path.extend(route(path[-1], start, 1))
            path.append(start)
            i += 1
        elif tile.flags == '2':
            path.append(point(0, 0))
            n = gaps[i]-1
            a, b = point(0, 1), point(1, 1)
            path.extend([b] if n == 1 else ladder(n, a, b, v))
            path.append(point(1, 0))
            i += 1
        else:
            cells = iter(tile.sites)
            for flag in tile.flags:
                if flag == '1':
                    path.append(point(*next(cells)))
                elif flag == '2':
                    path.extend(ladder(gaps[i], point(*next(cells)), point(*next(cells)), v))
                path.append(point(*next(cells)))
                i += 1
    assert i == len(gaps)
    path = path[1:-3]
    a, b, c = path[0]
    x, y, z = path[-1]
    return ([(a, b, c-j) for j in range(lead, 0, -1)]+path+
            [(x, y, z+j+1) for j in range(tail)])


def certificate(word):
    lead, gs, _ = split(word)
    if lead == len(word):
        return 0, 0
    h = len(gs)+1
    w = width(h)
    price = min(plan(seq, w)[0] for seq in (gs, gs[::-1]))
    g = sum(n > 0 for n in gs)
    r = sum(n > 0 and (not i or not gs[i-1]) for i, n in enumerate(gs))
    l = sum(n >= 2 for n in gs)
    num = (34*h+8+8*g-100*w-8*(140+27))*w-price
    return max(0, -(-num//(8*w))), (20*h-8-2*g-3*(r+l))//4


def inlay(word):
    lead, gs, tail = split(word)
    if lead == len(word):
        return [(i, 0, 0) for i in range(lead)]
    w = width(len(gs)+1)
    walks = []
    for s in (1, -1):
        seq = gs[::s]
        head, end = (lead, tail) if s == 1 else (tail, lead)
        _, tiles = plan(seq, w)
        walks.append(build(head, seq, end, tiles, w)[::s])
    return max(walks, key=lambda path: score(word, path))


def solve(word):
    return max((inlay(word), diagonal.solve(word)), key=lambda p: score(word, p))


if __name__ == '__main__':
    import sys
    word = sys.argv[1]
    path = solve(word)
    print(score(word, path), path)
