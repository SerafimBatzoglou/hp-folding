"""Weighted square HP matching with two-step center pairs bracketed by Y sites."""

from capacity import double
from turn_pair import Turn, moves as turn_paths, prefix
from one_turn import Solo, moves as solo_paths, claims as solo_claims
from carry import finish, square, vertical_switch
from pivot import step
from priced import blocks, both, maximum, optimize, units
from round_up import improved_plan
from strip import cap, link, mirror, path, reflect, score, switch, zig

V = 4


def options(f, d, e, r, *, hook=0, side=False):
    """States 0..3 are horizontal ray masks, with X in the low bit."""
    if f == "O":
        if r:
            yield V, "vertical opening", 2
            yield 2 * (r == 2), "opening", 2
        else:
            yield 3, "opening", 1
        return

    if f == V:
        if d % 2:
            if r:
                yield 2 * (r == 2), "pivot", 2
            if e >= 5:
                yield V if r else 3, "tall switch", 1 + bool(r)
        elif d == 2:
            if not r and e == 2:
                yield V, "share", 2
        elif not r and d >= 6 and e >= 4:
            yield 3, "tall rise", 1
        elif not r or min(e, r) == 2 or d >= 6:
            yield V if r else 3 if e == 2 else 1, "pivot", 1 + bool(r)
        return

    if d % 2:
        yield V if r else 3, "change", 1 + bool(r)
        if not r and f == 3:
            yield 0, "square", 3
        if r and d >= 5:
            yield 2 * (r == 2), "double", 2
        if side and r and f & 1:
            yield 3 if r == 2 else 1, "side", 2
    elif r:
        if hook and f & 1 and (e == 2 or f & 2):
            yield 2 * (r == 2), hook, 3
        if d >= 4 and (e == 2 or f & 2 or d >= 6):
            yield 2 * (r == 2), "double", 2
        if (d >= 4 and e >= 4) or (d == 2 and (e == 2 or f & 2 or r == 2)):
            yield V, "turn", 2
    else:
        yield 3 if min(d, e) >= 4 else f | (d == 2) | (2 * (e == 2)), "link", 1
        if f & 2 and (f & 1 or d == 2):
            yield 2 * (e == 2), "right", 2
        if f & 1 and (f & 2 or e == 2):
            yield int(d == 2), "left", 2
        if hook and e >= 4 and f & 1:
            yield 3, hook, 2


def unit_options(f, d, e, r, *, side=True):
    """S85. Permit a unit switch. Odd masks are relative to the previous center."""
    if d==e==1:
        if f<V and not r:
            yield 3, "straight", 1
        return
    if min(d,e)>1:
        yield from options(f,d,e,r,side=side)
        return
    assert d%2==e%2==1 and max(d,e)>=3
    if f==V:
        if d==1:
            yield V if r else 3, "unit pivot", 1+bool(r)
    elif (d==1 or f&2) and (e==1 or f&1):
        if not r:
            yield 1 if d==1 else 2, "unit", 2
        elif d==1 and r==2:
            yield V, "unit", 3


def extended(f, d, e, r, xhook=0, yhook=0):
    yield from options(f, d, e, r, hook=xhook)
    if f in ("O", V) or d % 2 or min(d, e) < 4:
        return
    for side, split in ((1, xhook), (2, yhook)):
        if not split:
            continue
        if f & side:
            if r or side == 2:
                yield V if r else 3, (side, split, False), 2 + bool(r)
        elif not r:
            yield 3 - side, (side, split, True), 2


def hooked_arm(length, split, backward=False):
    if backward:
        points = [(0, 0)] + hooked_arm(length, length - split)
        return [(i, 4 - j) for i, j in points[-2::-1]]
    a, b = (split - 1) // 2, (length - split - 3) // 2
    assert a >= 1 and b >= 0
    return path((0, 0), (-a, 0), (-a, 1), (0, 1), (0, 2),
                (-b, 2), (-b, 3), (0, 3), (0, 4))


def routes(f, d, e, r, kind):
    """Local coordinates put the new X arm on the left."""
    if kind == "straight":
        assert d==e==1 and f<V and not r
        return [(0,1)],[(1,1)]
    if kind == "unit pivot":
        assert f==V and d==1 and e>=3
        a = (e-1)//2
        right = path((0,0),(a,0),(a,1),(1,1),(1,2))
        return finish([(0,2)],right,r)[:2]
    if kind == "unit":
        assert f<V and (d==1 or f&2) and (e==1 or f&1)
        assert not r or (d==1 and r==2)
        m = switch(d,e)
        return finish(m.left,m.right,r)[:2]
    if kind == "side":
        assert d % 2 and r and f & 1
        a, b = e // 2, r // 2
        # The old X on the right touches the first Y. The new X
        # touches the last Y. Only the right-hand ray is required.
        return switch(d, e).left, path((1, 0), (1+a, 0), (1+a, 1),
                                        (1, 1), (1, 2), (b, 2), (b, 3), (1, 3))
    if kind == "share":
        return [(-1, 0), (-1, 1)], [(0, 2), (-1, 2)]
    if kind == "pivot":
        return step("V", d, e, r)[:2]
    if kind == "tall switch":
        return vertical_switch(False, d, e, r)[:2]
    if kind == "tall rise":
        a = (d - 4) // 2
        return (path((0, 0), (-a, 0), (-a, 1), (-1, 1), (-1, 5)),
                [(i - 1, j + 1) for i, j in link(4, e, 0).right])
    if kind == "square":
        return square(d, e)[:2]
    if kind == "double":
        return double(d, e, r, f)[:2]
    if kind == "right":
        return zig(d, e)[:2]
    if kind == "left":
        return reflect(zig(e, d))[:2]
    if isinstance(kind, int):
        if r:
            # Hook the old center and take both new partners at height three.
            a, b = (kind - 1) // 2, (d - kind - 3) // 2
            assert a >= 1 and b >= 0
            arm = path((0, 0), (-a, 0), (-a, 1), (0, 1), (0, 2),
                       (-b, 2), (-b, 3), (1, 3))
            return arm, double(d, e, r, f).right
        return hooked_arm(d, kind), link(4, e, 0).right
    if isinstance(kind, tuple):
        side, split, backward = kind
        m = link(d, e, 0)
        left = hooked_arm(d, split, backward) if side == 1 else m.left
        right = mirror(hooked_arm(e, split, backward)) if side == 2 else m.right
        return finish(left, right, r)[:2]
    assert kind in ("link", "turn", "change")
    m = switch(d, e) if d % 2 else link(d, e, f)
    return finish(m.left, m.right, r)[:2]


def draw(word, moves, joined=False):
    n = len(word) if joined else len(word) + 4 + len(word) % 2
    if not moves:
        if joined:
            return [(0, 0)] + cap(n - 1), []
        return [(i, 0) for i in range(len(word))], []
    sites = [None] * n
    claims = []

    def put(i, pt):
        assert sites[i] is None
        sites[i] = pt

    f = "O"
    for s, x, y, z, d, e, r, kind, out in moves:
        if f == "O":
            a, b = e // 2, r // 2
            if not r:
                lower = [(i, -j) for i, j in cap(e)]
            elif out == V:
                lower = path((0, 0), (0, -a), (1, -a), (1, 0), (b, 0), (b, 1), (0, 1))
            else:
                lower = path((0, 0), (-a, 0), (-a, -1), (b, -1), (b, 0), (1, 0))
            for k, (u, v) in enumerate([(0, 0)] + lower):
                put((x - s * k) % n, (s * u, v))
        else:
            i, j = (last_y, last_x) if d % 2 else (last_x, last_y)
            u, v = sites[last_x if f == V else i]
            if isinstance(kind, Solo):
                assert f == out == 3 and d % 2 and not r
                left, right = solo_paths(*kind)
            elif isinstance(kind, Turn):
                assert f == out == 3 and d % 2 and not r
                left, right = turn_paths(*kind)
            else:
                left, right = routes(f, d, e, r, kind)
            assert len(left) == d and len(right) == e + r
            for start, sign, points in ((i, s, left), (j, -s, right)):
                for k, (a, b) in enumerate(points, 1):
                    put((start + sign * k) % n, (u + s * a, v + b))
            if kind in ("right", "share"):
                claims.append((x, j))
            elif kind == "left":
                claims.append((i, y))
            elif kind == "square":
                claims.extend([(i, x), (j, y)])
            elif isinstance(kind, int):
                claims.append((i, (i + s * kind) % n))
            elif isinstance(kind, Solo):
                claims.extend(solo_claims(kind, i, j, x, s, n))
            elif isinstance(kind, Turn):
                a, c = (i + s*kind.g) % n, (i + s*(kind.g+2)) % n
                first, partner = (x - 2*s) % n, (j - s*kind.e) % n
                claims.append((first, c))
                if kind.route == "tall":
                    claims.append((j, a))
                    if kind.e >= 5:
                        claims.append((first, partner))
                else:
                    claims.extend([(first, a), (j, partner if kind.route == "low" else c)])
            elif isinstance(kind, tuple):
                side, split, backward = kind
                a, b, inc = (i, x, s) if side == 1 else (j, y, -s)
                claims.append((b if backward else a, (a + inc * split) % n))
        claims.append((j if kind == "side" else x, y))
        if r:
            claims.append((x, z))
        f, last_x, last_y = out, x, z
    u, v = sites[x]
    for k, (a, b) in enumerate(cap(s * (z - x) % n)[:-1], 1):
        pt = (u - s * b, v + a) if f == V else (u + s * a, v + b)
        put((x + s * k) % n, pt)
    assert None not in sites
    return sites[:len(word)], claims


def realize(word, plan, joined=False, *, turns=False, four=False):
    n = len(word) if joined else len(word) + 4 + len(word) % 2

    # For each index and direction, find the first H at odd distance >=3.
    nxt = {}
    for sign in (1, -1):
        table = [n + 1] * n
        for k in range(2 * n - 1, -1, -1):
            i = sign * k % n
            j = (i + 3 * sign) % n
            table[i] = (3 if j < len(word) and word[j] == "H"
                        else 2 + table[(i + 2 * sign) % n])
        nxt[sign] = table

    def find(i, sign, length):
        gap = nxt[sign][i]
        return gap if gap <= length - 3 else 0

    def rules(s, xs, t):
        if t == 0:
            return lambda f, d, e, r, _: options(f, d, e, r, side=turns)
        i = xs[t - 1]
        xhook = find(i, s, s * (xs[t] - i) % n)

        def local(f, d, e, r, j):
            return extended(f, d, e, r, xhook, find(j, -s, e))

        return local

    turn = (lambda *args: prefix(word, n, *args)) if turns else None
    return optimize(plan, n, triples=True, rules=rules, leftover=2, two_center=turn, four=four)


def fold(word, h, p, joined=False):
    u = units(h, p)
    total, pairs = maximum("".join(a for a, _ in u))
    plan = blocks(u, pairs)
    value, moves = max((realize(word, z, joined) for z in both(plan)), key=lambda z: z[0])
    assert value >= total // 2
    if 2 * value < total:
        better = improved_plan(u, total, plan)
        if better:
            value, moves = max((realize(word, z, joined) for z in both(better)),
                               key=lambda z: z[0])
            assert 2 * value > total
    x = sum(i % 2 == p for i in h)
    m = min(x, len(h) - x)
    assert not m or 4 * value > 3 * m
    walk, claims = draw(word, moves, joined)
    assert len(claims) == value and score(word, walk) >= value + joined
    return walk


def select(h, p, n):
    """Keep all Y's, then as many compatible X's as possible on a padded circle."""
    yy = [i for i in h if i % 2 != p]
    if not yy:
        return []
    start = h.index(yy[0])
    seq = h[start + 1:] + [i + n for i in h[:start + 1]]
    chosen = yy.copy()
    prev = yy[0]
    run = []
    for i in seq:
        if i % 2 == p:
            run.append(i)
            continue
        keep = []
        for j in run:
            if j - prev >= 3 and i - j >= 3 and (not keep or j - keep[-1] >= 4):
                keep.append(j)
        if len(keep) < 2:
            for a, b in zip(run, run[1:]):
                if a - prev >= 5 and b - a == 2 and i - b >= 5:
                    keep = [a, b]
                    break
        chosen.extend(j % n for j in keep)
        prev = i
        run = []
    return sorted(chosen)


def eligible(h, p, n, *, one_sided=False):
    """Check even circles including the seam, also for unpadded endpoint tests."""
    if not h or n % 2 or h[0] + n - h[-1] < 3 or min((b - a) % n for a, b in zip(h, h[1:] + h[:1])) < 2:
        return False
    for j, i in enumerate(h):
        if i % 2 != p or (h[(j + 1) % len(h)] - i) % n != 2:
            continue
        a, b = h[j - 1], h[(j + 2) % len(h)]
        flank = max if one_sided else min
        if a % 2 == p or b % 2 == p or flank((i - a) % n, (b - i - 2) % n) < 5:
            return False
    return True


def candidate(word):
    h = [i for i, c in enumerate(word) if c == "H"]
    n = len(word)
    pad = n + 4 + n % 2
    walks = []
    for p in (0, 1):
        chosen = select(h, p, pad)
        if len(chosen) > 1:
            assert eligible(chosen, p, pad)
            walks.append(fold(word, chosen, p))
        if n >= 4 and n % 2 == 0 and word[0] == word[-1] == "H":
            for inside in (h[1:], h[:-1]):
                if eligible(inside, p, n):
                    walks.append(fold(word, inside, p, True))
    return max(walks, key=lambda v: score(word, v), default=None)
