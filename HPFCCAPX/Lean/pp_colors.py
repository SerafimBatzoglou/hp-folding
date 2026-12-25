"""Check the PP offset claim by independent local color consistency.

There is no slab separation assumption and no call into the Lean code.
Each white tip imposes exactly one black neighbor.  A surviving pattern
is locally colorable.  It need not extend to a globally valid fold.
"""

from itertools import product


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


zero = (0, 0, 0)
steps = {x for x in product(range(-1, 2), repeat=3) if dot(x, x) == 2}


def consistent(tips):
    black, white = set(), set()
    for point, normal in tips:
        base = sub(point, normal)
        black.add(base)
        white.add(point)
        white.update(add(point, r) for r in steps if add(point, r) != base)
    return black.isdisjoint(white)


def frames():
    for d, v in product(steps, repeat=2):
        if dot(d, v):
            continue
        for p in steps:
            q = sub(add(d, v), p)
            if q in steps and sub(p, v) in steps and sub(q, v) in steps:
                yield d, v, p, q


def check():
    count = cases = possible = weak = 0
    for d, v, p, q in frames():
        count += 1
        rev = sub(zero, d)
        neighbors = [(v, d), (sub(zero, v), d)]
        shifts = set()
        loose = set()
        for r, e in product(steps, (d, rev)):
            cases += 1
            two = [(zero, d), (r, e)]
            if consistent(two):
                loose.add((r, e))
            if consistent(two + neighbors):
                possible += 1
                shifts.add((r, e))
        turns = {(v, d), (sub(zero, v), d)}
        crosses = {(r, rev) for r in (d, p, sub(p, v), q, sub(q, v))}
        assert shifts == turns | crosses, (d, v, p, q, shifts)
        offsets = set()
        for r, e in shifts - turns:
            delta = sub(sub(r, e), rev)
            dz2 = dot(delta, sub(p, q))
            assert dz2 % 2 == 0
            offsets.add((dz2 // 2, dot(delta, d), dot(delta, v)))
        assert offsets == {(0, 6, 0)} | {
            (z, 5, t) for z, t in product((-1, 1), repeat=2)
        }
        # A negative control. Without the neighboring peak conditions
        # both axial steps would also allow an opposite-facing tip.
        assert loose - shifts == {(v, rev), (sub(zero, v), rev)}
        weak += len(loose - shifts)
    assert count == 48
    print(f"{count} frames, {cases} cases, {possible} locally feasible")
    print(f"{weak} extra cases without the two axial peak conditions")


if __name__ == "__main__":
    check()
