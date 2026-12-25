"""Independently check S68 coordinates, contacts, selectors and ordered plans."""

from collections import Counter
from itertools import product, groupby
from random import Random

from check_joined import adjacent, recount
from hook_pairs import draw, realize
from one_turn import Solo, moves
from priced import both
from turn_pair import run_plan, select


def local(g, h, e, b):
    a, c = moves(g, h, e, b)
    u, v = [(0, 0)] + a, [(1, 0)] + c
    assert len(a) == g+h+2 and len(c) == e+b
    assert len(set(u+v)) == len(u)+len(v)
    for arm in (u, v):
        assert all(adjacent(i, j) for i, j in zip(arm, arm[1:]))
    assert all(0 <= y < a[-1][1] for x, y in u[:-1] + v[:-1])
    assert c[-1] == (a[-1][0]+1, a[-1][1])
    xs, ys = [v[0], u[-3], u[-1]], [u[0], v[e], v[-1]]
    if g:
        ys.append(u[g])
    assert sum(adjacent(x, y) for x in xs for y in ys) >= 4


def check(w, plan, target, c):
    val, trace = realize(w, plan, turns=True)
    walk, raw = draw(w, trace)
    claims = {tuple(sorted(edge)) for edge in raw}
    contacts = recount(w, walk)
    assert target <= val == len(raw) == len(claims) and claims <= contacts
    for *_, kind, out in trace:
        if isinstance(kind, Solo):
            c["solo moves"] += 1
    c["walks"] += 1
    c["claims"] += val
    return val, len(contacts)


def literal(h, p, n):
    if not h or any(a+1 == b for a, b in zip(h, h[1:])):
        return 0
    groups = [list(g) for _, g in groupby(h, key=lambda i: i % 2)]
    if len(groups) < 2:
        return 0
    if len(groups) % 2:
        groups[0] = groups.pop() + groups[0]
    total = 0
    for a in groups:
        d = [(j-i) % n for i, j in zip(a, a[1:])]
        if a[0] % 2 == p:
            if len(d) != 1 or (len(h) == 5 and d != [2]):
                return 0
        elif len(d) == 1 and d[0] >= 4:
            total += 3
        elif d == [2, 2] or (len(d) == 3 and d[0] == d[-1] == 2):
            total += 4
        else:
            return 0
    return total


def verify_select(w, p, c, brute=False):
    n = len(w)+4+len(w)%2
    target, h = select(w, p, triples=True)
    assert literal(h, p, n) == target
    plan, value = run_plan(h, p, n)
    assert target == value
    if target:
        check(w, plan, target, c)
    if brute:
        full = [j for j, t in enumerate(w) if t == "H"]
        best = max(literal([x for x, flag in zip(full, mask) if flag], p, n)
                   for mask in product((0, 1), repeat=len(full)))
        assert best == target, (w, p, best, target, h)
        c["tables"] += 1
        c["subsets"] += 1 << len(full)
    return target


def example(tags, rng, symmetric):
    sides = [[], []]
    plan = []
    for i, letter in enumerate(tags):
        sign = (-1)**i
        a, b = sides[::sign]
        start = a[-1] + rng.choice([3, 3, 7]) if a else 0
        other = b[-1] + rng.choice([3, 3, 5]) if b else 0
        x = [start, start + (2 if letter.islower() else rng.choice([4, 6, 10]))]
        y = [other]
        if letter.upper() == "L":
            gaps = [rng.choice([4, 4, 6, 10])]
        elif letter.upper() == "T":
            gaps = [2, 2 if symmetric else rng.choice([2, 4, 6, 8])]
        else:
            gaps = [2, rng.choice([2, 4, 8]), 2]
        for d in gaps:
            y.append(y[-1]+d)
        a.extend(x)
        b.extend(y)
        plan.append((sign, x, y))
    end = sides[0][-1] + sides[1][-1] + 3
    sites = set(sides[0] + [end-j for j in sides[1]])
    w = "".join("H" if j in sites else "P" for j in range(end+1))
    plan = [(s, a, [end-j for j in b]) if s == 1 else
            (s, [end-j for j in a], b) for s, a, b in plan]
    value = sum(3 if a.upper() == "L" else 4 for a in tags)
    return w, plan, value


def main():
    c, rng = Counter(), Random(68068)
    for g, h, e, b in product(range(0, 25, 2), range(3, 26, 2),
                              range(3, 26, 2), range(4, 25, 2)):
        if (g == 0) != (e == 3 and b >= 6):
            continue
        local(g, h, e, b)
        c["routes"] += 1
    w = ("HPPPHPPHPHPHPHPPHPHPPHPHPHPPHPHPPHPHPHPHPPHPPPH"
         "PPHPPPHPPHPHPPHPPPPPHPPHPHPPHPPPPPHPPHPHPPHPPPH")
    sites = [j for j, t in enumerate(w) if t == "H"]
    plan, target = run_plan(sites, 0, 98)
    assert len(w) == 94 and target == 24
    for z in both(plan):
        assert check(w, z, target, c) == (24, 24)
    for n in range(1, 6):
        for tags in product("LlSsTt", repeat=n):
            symmetric = rng.randrange(2) == 0
            w, plan, value = example(tags, rng, symmetric)
            if tags[0] != "T" or (tags == ("T",)*n and n >= 2):
                check(w, plan, value, c)
                c["ordered plans"] += 1
            if symmetric and "T" in tags:
                assert verify_select(w, 0, c) >= value - (n == 1)
                c["rotations"] += 1
    for i in range(240):
        tags = rng.choices("LlSsTt", k=rng.randrange(6, 32))
        w, _, val = example(tags, rng, True)
        w = "".join("H" if rng.randrange(7) == 0 else t for t in w)
        assert verify_select(w, 0, c) >= val
    # A far triple can tie a legal close triple in the relaxed scan.
    assert verify_select("HPHPPPPPPHPPPPPHHPPPHPPHPHPHPP", 0, c, True) == 4
    for i in range(200):
        tags = rng.choice(["t", "T", "lt", "Lt", "TT", "tL", "Tt"])
        w, _, _ = example(tags, rng, True)
        k = rng.randrange(len(w)) if i % 2 == 0 else 0
        w = w[k:] + w[:k]
        if i % 3 == 0:
            w = "P" + w
        for p in (0, 1):
            verify_select(w, p, c, True)
    print(c)


if __name__ == "__main__":
    main()
