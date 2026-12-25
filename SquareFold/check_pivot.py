"""Independent unit-edge, free-region, payoff and loss checks for pivot.py."""

from collections import Counter
from itertools import product
from random import Random

from check_balance import optimal
from pivot import draw, match, repack, step


def adjacent(a, b):
    return sum(abs(u - v) for u, v in zip(a, b)) == 1


def unit(walk):
    assert all(adjacent(a, b) for a, b in zip(walk, walk[1:]))


def local(s, d, e, r, c):
    x, y, t, bonus = step(s, d, e, r)
    assert len(x) == d and len(y) == e + r
    if s == "H":
        a, b = (0, 0), (1, 0)
        assert all(v > 0 for u, v in x + y)
    elif s == "V" and d % 2:
        a, b = (0, 1), (0, 0)
        assert all(v > 1 or (v >= 0 and u > 0) for u, v in x + y)
    else:
        a, b = (0, 0), (0, 1)
        assert all(v > 1 or (v >= 0 and u < 0) for u, v in x + y)
    used = [a, b] + x + y
    assert len(used) == len(set(used))
    unit([a] + x)
    unit([b] + y)
    lost = r > 0 and ((s == "V" and d == 4 and min(e, r) >= 4)
                      or (s == "R" and d == 3))
    assert bonus == bool(r and not lost)
    assert adjacent(x[-1], y[-1]) and (not bonus or adjacent(x[-1], y[e - 1]))
    u, v = x[-1]
    if t == "H":
        assert y[-1] == (u + 1, v) and max(b for a, b in used) == v
    elif t == "V":
        assert y[-1] == (u, v + 1)
        assert all(b <= v + 1 and (b < v or a >= u) for a, b in used)
    else:
        assert t == "R" and s == "V" and e == 3 and not r
        assert y[-1] == (u, v - 1)
        assert all(b <= v and (b < v - 1 or a <= u) for a, b in used)
    c["moves"] += 1


def audit(h, p, w, c):
    tokens = "".join("XX" if i % 2 == p else "Y" for i in h)
    opt = optimal(tokens)
    g = repack(h, p, match(h, p))
    v, claims, lost = draw(w, g)
    assert len(v) == len(w) == len(set(v))
    unit(v)
    xs = {i for i in h if i % 2 == p}
    ys = set(h) - xs
    assert all(w[i] == "H" and i + 1 not in h for i in h)
    assert all(i + 2 not in xs for i in xs)
    iso = {j for j in ys if j + 2 not in ys and j - 2 not in ys}
    trapped = {j for j in ys if {j + 3, j - 3} <= xs}
    fours = {i for i in xs if i + 4 in xs}
    assert len(claims) == len(set(claims)) == opt - len(lost)
    assert all(i in xs and j in ys and abs(i - j) > 1 and adjacent(v[i], v[j])
               for i, j in claims)
    charged = set()
    four_used = set()
    for s, i, a, b in lost:
        assert i in iso - charged
        charged.add(i)
        if s == "V":
            assert abs(a - b) == 4 and min(a, b) in fours - four_used
            four_used.add(min(a, b))
        else:
            assert s == "R" and i in trapped
        c[s + " losses"] += 1
    assert len(lost) <= min(len(iso), len(trapped) + len(fours))
    if not iso and xs and ys:
        assert 4 * len(claims) > 3 * min(len(xs), len(ys))
        c["covered"] += 1
    c["drawings"] += 1
    c["contacts"] += len(claims)
    c["max loss"] = max(c["max loss"], len(lost))


def check():
    c = Counter()
    for s in ("H", "V", "R"):
        for d, e, r in product(range(3, 42), range(2, 42), range(0, 42, 2)):
            if (d ^ e) % 2 or (s == "R" and d % 2 == 0):
                continue
            local(s, d, e, r, c)
    print(c, flush=True)
    for n in range(7):
        for gaps in product([2, 3, 4, 5, 6], repeat=n):
            h = [0]
            for t in gaps:
                h.append(h[-1] + t)
            w = "".join("H" if i in h else "P" for i in range(h[-1] + 1))
            for p in [0, 1]:
                if all(i % 2 != p or i + 2 not in h for i in h):
                    audit(h, p, w, c)
    print(c, flush=True)
    rng = Random(361217)
    for k in range(2400):
        h = [rng.randrange(5)]
        p = rng.randrange(2)
        for _ in range(rng.randint(10, 56)):
            i = h[-1]
            x = i % 2 == p
            if k % 3 == 0 and not x and i - 2 not in h:
                gap = 2
            else:
                gap = rng.choice([3, 3, 3, 4, 4, 5, 6, 13, 20] +
                                 ([] if x or k % 3 == 1 else [2, 2, 2]))
            h.append(i + gap)
        if k % 3 == 0 and h[-1] % 2 != p and h[-1] - 2 not in h:
            h.append(h[-1] + 2)
        # Unselected labels may include covalent H-H pairs.
        w = "".join("H" if i in h or (k % 3 == 2 and not rng.randrange(3))
                    else "P" for i in range(h[-1] + rng.randint(1, 6)))
        audit(h, p, w, c)
    assert c["V losses"] and c["R losses"] and c["max loss"] > 1
    print(c)


if __name__ == "__main__":
    check()
