"""Check the actual matching triples emitted by the clause compiler."""
from collections import Counter
from itertools import product
import sys


def parse(lines):
    it = iter(lines)

    def take(n, label):
        out = []
        for _ in range(n):
            tag, *fields = next(it).split()
            assert tag == label
            out.append(tuple(map(int, fields)))
        return out

    for line in it:
        tag, count = line.split()
        assert tag == "formula"
        l = int(count)
        yield l, take(3*l, "literal"), take(21*l, "triple")


def failures(l, literals, x):
    return sum(not any(x[v] == bit for v, bit in literals[i:i+3]) for i in range(0, 3*l, 3))


def matchings(rows):
    # Enumerate an optional triple for each first-part element.
    chosen, used_y, used_z = [], set(), set()

    def rec(i):
        if i == len(rows):
            yield chosen
            return
        yield from rec(i+1)
        for t in rows[i]:
            _, y, z = t
            if y in used_y or z in used_z:
                continue
            used_y.add(y)
            used_z.add(z)
            chosen.append(t)
            yield from rec(i+1)
            chosen.pop()
            used_y.remove(y)
            used_z.remove(z)

    yield from rec(0)


def check(l, literals, tokens):
    n = 6*l
    assert len(set(tokens)) == len(tokens)
    for values in zip(*tokens):
        counts = Counter(values)
        assert set(counts) == set(range(n)) and max(counts.values()) <= 6
    rows = [[t for t in tokens if t[0] == i] for i in range(n)]
    B = max(Counter(v for v, _ in literals).values())
    # Check each direction of the cycles from the incidence data.
    for i, (v, _) in enumerate(literals):
        nxt = next(j % (3*l) for j in range(i+1, i+1+3*l) if literals[j % (3*l)][0] == v)
        assert set(rows[i]) == {(i, i, 2*i), (i, nxt, 2*i+1)}

    satisfying = 0
    for x in product(range(2), repeat=3):
        if failures(l, literals, x):
            continue
        satisfying += 1
        chosen = [next(t for t in rows[i] if t[2] % 2 != x[v])
                  for i, (v, _) in enumerate(literals)]
        for c in range(l):
            i = 3*l+3*c
            available = {2*k+x[literals[k][0]] for k in range(3*c, 3*c+3)}
            for j in range(3):
                t = next(t for t in rows[i+j] if t[2] in available)
                chosen.append(t)
                available.remove(t[2])
        assert all(len(set(col)) == n for col in zip(*chosen))

    checked = perfect = 0
    if l == 1:
        for sol in matchings(rows):
            checked += 1
            perfect += len(sol) == n
            x = [0]*3
            for i, _, z in sol:
                if i < 3*l and z % 2 == 0:
                    x[literals[i][0]] = 1
            assert failures(l, literals, x) <= B*(n-len(sol))
            # A fully covered cycle must be uniform, including when
            # other cycles and some clause rows are uncovered.
            for v in range(3):
                bits = [z % 2 for i, _, z in sol if i < 3*l and literals[i][0] == v]
                if len(bits) == sum(a == v for a, _ in literals):
                    assert len(set(bits)) <= 1
        assert bool(perfect) == bool(satisfying)
    return checked, perfect, satisfying


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    tests = list(parse(sys.stdin))
    assert len(tests) == 43 and len({tuple(data) for l, data, _ in tests if l == 1}) == 40
    counts = [check(*test) for test in tests]
    partial, full, sat = map(sum, zip(*counts))
    print(f"Passed {len(tests)} formulas, {partial} matchings including {full} perfect, "
          f"{sat} satisfying assignments")
