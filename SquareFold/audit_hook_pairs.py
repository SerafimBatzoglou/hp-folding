"""Adversarial path checks for the weighted construction with short X pairs."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_joined import recount, adjacent
from hook_pairs import V, extended, routes, draw, realize, eligible, select, fold
from priced import units, blocks, maximum, retain
from round_up import varied, spare


def verify_local():
    c = Counter()
    for f, d, e, r in product(range(5), range(2, 19), range(2, 20), range(0, 18, 2)):
        if d % 2 != e % 2:
            continue
        for k in [0] + (list(range(3, d - 2, 2)) + list(range(-3, 2 - e, -2))
                         if not d % 2 else []):
            for g, kind, value in extended(f, d, e, r, max(k, 0), max(-k, 0)):
                if k and not isinstance(kind, (int, tuple)):
                    continue
                a, b = routes(f, d, e, r, kind)
                if f == V:
                    x, y = (0, 0), (0, 1)
                    if d % 2:
                        x, y = y, x
                    def allowed(u, v):
                        return v > 1 or (v >= 0 and (u if d % 2 else -u) > 0)
                else:
                    x, y = (0, 0), (1, 0)
                    mask = f if d % 2 == 0 else 2 * (f % 2) + f // 2
                    def allowed(u, v):
                        return v > 0 or v == 0 and (u < 0 and mask & 1 or u > 1 and mask & 2)
                assert len(a) == d and len(b) == e + r
                assert all(allowed(*pt) for pt in a + b)
                aa, bb = [x] + a, [y] + b
                assert len(set(aa + bb)) == len(aa + bb)
                for arm in (aa, bb):
                    assert all(adjacent(i, j) for i, j in zip(arm, arm[1:]))
                assert adjacent(a[-1], bb[e]) and adjacent(a[-1], b[-1])
                credit = 1 + (r > 0)
                if kind == "square":
                    assert adjacent(x, a[-1]) and adjacent(y, b[-1]) and min(d, e) >= 3
                    credit += 2
                elif kind in ("right", "share"):
                    assert adjacent(a[-1], y)
                    credit += 1
                elif kind == "left":
                    assert adjacent(x, b[-1])
                    credit += 1
                elif isinstance(kind, tuple):
                    side, split, backward = kind
                    arm = aa if k > 0 else bb
                    assert abs(k) == split and side == (1 if k > 0 else 2)
                    assert adjacent(arm[abs(k)], arm[-1] if backward else arm[0])
                    credit += 1
                elif k:
                    assert k == kind and adjacent(aa[k], x)
                    credit += 1
                assert value == credit
                u, v = a[-1]
                assert v >= (2 if f == V and kind != "share" else 1)
                if g == V:
                    assert b[-1] == (u, v + 1)
                    assert all(j <= v + 1 and (j < v or i >= u) for i, j in aa + bb)
                else:
                    assert b[-1] == (u + 1, v)
                    for i, j in aa + bb:
                        assert j <= v
                        if j == v:
                            assert not (g & 1 and i < u or g & 2 and i > u + 1)
                c["hook" if k else kind] += 1
    print("local moves", sum(c.values()), c)


def physical(w, plan, target, c, joined=False):
    score, moves = realize(w, plan, joined)
    assert 2 * score >= target
    walk, edges = draw(w, moves, joined)
    contacts = recount(w, walk)
    claimed = {tuple(sorted(t)) for t in edges}
    assert len(claimed) == len(edges) == score and claimed <= contacts
    if joined:
        assert (0, len(w) - 1) in contacts - claimed
    c["walks"] += 1
    c["edges"] += score
    c["hook edges"] += sum(isinstance(m[-2], (int, tuple)) for m in moves)
    c["shared edges"] += sum(m[-2] == "share" for m in moves)


def arbitrary_plans(rng, c):
    # Arbitrary legal drawings whose X and Y lists need not come from
    # an optimal matching. Embed the two lists independently in the word.
    for test in range(3500):
        extra = test % 4 == 0
        num = 1 if extra else rng.randint(1, 6)
        raw = []
        charge = 0
        for j in range(num):
            q = rng.randint(2, 13)
            gaps = [4]
            for _ in range(q - 1):
                gaps.append(rng.choice([2, 4, 6]) if gaps[-1] != 2 else 6)
            for k in range(1, q):
                if gaps[k] == 2:
                    gaps[k - 1] = 6
            # 6 denotes a split through an extra H. Here use lengths >=10.
            types = [rng.choice("LLSSTT") for _ in range(q + extra)]
            if extra:
                types[0:2] = ["L", "L"]
                if types.count("L") % 2:
                    types[-1] = "S" if types[-1] == "L" else "L"
            charge += sum(3 + (z != "L") for z in types)
            raw.append((gaps[1:], types))
        left, right, side = [], [], rng.choice([-1, 1])
        specs = []
        def arm(pts, gap, keep=True):
            pts.append((gap, keep))
            return len(pts) - 1
        def odd():
            return rng.choice([3, 5, 7, 11])
        def wide():
            return rng.choice([4, 6, 8, 12])
        for j, (gaps, types) in enumerate(raw):
            xs, ys = (left, right) if side == 1 else (right, left)
            ix = [arm(xs, (5 if gaps[0] == 2 else odd()) if j else 0)]
            for d in gaps:
                if d == 6:
                    arm(xs, 5 + 2 * rng.randrange(3), False)
                    d = 5 + 2 * rng.randrange(3)
                ix.append(arm(xs, wide() if d == 4 else d))
            iy = []
            for z in types:
                advance = (2 if z == "T" else wide()) if iy else (
                    (5 if raw[j - 1][0][-1] == 2 else odd()) if j else 0)
                iy.append(arm(ys, advance))
                if z != "L":
                    iy.append(arm(ys, 2))
            specs.append((side, ix, iy))
            side = -side
        pos = [0]
        for gap, _ in left[1:]:
            pos.append(pos[-1] + gap)
        rev = [pos[-1] + odd()]
        for gap, _ in reversed(right[1:]):
            rev.append(rev[-1] + gap)
        rev.reverse()
        sites = set(pos + rev)
        w = "".join("H" if j in sites or rng.randrange(7) == 0 else "P"
                    for j in range(rev[0] + 1))
        plan = []
        for s, ix, iy in specs:
            a, b = (pos, rev) if s > 0 else (rev, pos)
            plan.append((s, [a[i] for i in ix], [b[i] for i in iy]))
        physical(w, plan, charge - (2 if extra else int(num == 1)), c)


def selections(rng, c):
    for n in range(2, 14):
        for bits in product(range(2), repeat=n):
            h = [i for i, t in enumerate(bits) if t]
            for p in (0, 1):
                x = [t for t in h if t % 2 == p]
                y = [t for t in h if t % 2 != p]
                if not x or not y:
                    continue
                m = n + 4 + n % 2
                kept = select(h, p, m)
                assert set(y) <= set(kept) <= set(h)
                assert len(kept) == 1 or eligible(kept, p, m)
                for sub in combinations(x, len(kept) - len(y) + 1):
                    assert not eligible(sorted(y + list(sub)), p, m)
                c["selection maxima"] += 1
    for test in range(1200):
        h = [0]
        for j in range(rng.randrange(7, 66)):
            h.append(h[-1] + rng.choice([1, 2, 2, 3, 4, 5, 5, 7, 9]))
        if h[-1] % 2 == 0:
            h.append(h[-1] + 3)
        sites = set(h)
        w = "".join("H" if i in sites else "P" for i in range(h[-1] + 1))
        for p in (0, 1):
            selected = select(h, p, len(w) + 4)
            c["more centers"] += len(selected) > len(retain(h, p))
            for joined in (False, True):
                keep = selected
                if joined:
                    keep = [j for j in selected if j not in (0, len(w)-1)]
                    if not eligible(keep, p, len(w)):
                        continue
                if len(keep) < 2:
                    continue
                u = units(keep, p)
                text = "".join(t for t, _ in u)
                total, pairs = varied(text)
                assert total == maximum(text)[0]
                plan = blocks(u, pairs)
                if not plan:
                    continue
                spare_ok = bool(total % 2 and spare(text, total))
                low = sum(1 for i in keep if i % 2 == p)
                small = min(low, len(keep) - low)
                physical(w, plan, total - (len(plan) == 1), c, joined)
                contacts = recount(w, fold(w, keep, p, joined))
                assert len(contacts) >= joined + max(3 * small // 4 + 1,
                    (total + int(spare_ok or len(plan) > 1)) // 2)
                threshold = (6 * small + 13) // 8
                assert len(contacts) >= joined + min(len(keep) - low, threshold, (total + 1) // 2), (w, keep, p, joined, text, total, small, contacts)
                c["joined" if joined else "padded"] += 1


if __name__ == "__main__":
    verify_local()
    counts = Counter()
    rand = Random(59027011)
    arbitrary_plans(rand, counts)
    print(counts)
    selections(rand, counts)
    print(counts)
