"""Independent formula/matching oracle for ClauseCheck.lean, using only Python."""
from collections import Counter
from pathlib import Path
from random import Random
from subprocess import run


def triples(xs):
    n = len(xs)
    for i, x in enumerate(xs):
        nxt = next((i+t) % n for t in range(1, n+1) if xs[(i+t) % n]//2 == x//2)
        yield i, nxt, 2*i+1
        yield i, i, 2*i
    for i, x in enumerate(xs):
        p = n+3*(i//3)
        yield p, p, 2*i+(x % 2)
    for i in range(n):
        for p in (n+3*(i//3)+2, n+3*(i//3)+1):
            yield p, p, 2*i
            yield p, p, 2*i+1


def exhaustive(rows, first=0, used=frozenset(), L=()):
    yield L
    for i in range(first, len(rows)):
        slots = set(enumerate(rows[i]))
        if not slots & used:
            yield from exhaustive(rows, i+1, used | slots, L+(i,))


def sampled(rows, rng):
    for _ in range(60):
        used, L = set(), []
        for i in rng.sample(range(len(rows)), len(rows)):
            slots = set(enumerate(rows[i]))
            if not slots & used:
                L.append(i)
                used |= slots
        yield tuple(L)


def bad(xs, a):
    return sum(all(a[t//2] != t % 2 for t in xs[k:k+3]) for k in range(0, len(xs), 3))


def fixtures():
    yield ()  # zero-size conversions are well-defined
    yield (0, 0, 0)
    yield (1, 0, 3)
    yield (5, 2, 0)
    yield (0, 0, 0, 1, 1, 1)  # inconsistent
    yield (0, 2, 4, 1, 3, 5, 6, 5, 6, 7, 2, 3)
    rng = Random(193)
    for l in range(2, 9):
        for _ in range(3):
            yield tuple(rng.randrange(8) for _ in range(3*l))


def check():
    rng = Random(927)
    cases, lines = [], []
    for xs in fixtures():
        rows = list(triples(xs))
        tests = list(exhaustive(rows) if len(xs) <= 3 else sampled(rows, rng))
        cases.append((xs, rows, tests))
        lines.append("|".join(" ".join(map(str, z)) for z in [xs]+tests))
    out = run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--run", "ClauseCheck.lean"], input="\n".join(lines)+"\n", stdout=-1, text=True,
              check=True, cwd=Path(__file__).resolve().parent)
    emitted = iter(out.stdout.splitlines())
    matched = perfect = tries = nt = ne = 0
    for xs, rows, tests in cases:
        n = 2*len(xs)
        B = max(Counter(t//2 for t in xs).values(), default=1)
        assert rows == [tuple(map(int, next(emitted).split())) for _ in rows]
        for part in zip(*rows):
            assert set(part) == set(range(n)) and max(Counter(part).values()) <= 6
        nt += len(rows)
        for mask in range(16):
            violations, *L = map(int, next(emitted).split())
            a = [(mask >> i) & 1 for i in range(4)]
            assert violations == bad(xs, a)
            tries += 1
            if not violations:
                assert len(L) == n
                for d in range(3):
                    assert {rows[i][d] for i in L} == set(range(n))
                perfect += 1
        for L in tests:
            digits, count = next(emitted).split()
            a = list(map(int, digits))
            negative = {xs[rows[i][0]]//2 for i in L if rows[i][0] < len(xs) and rows[i][2] % 2}
            assert a == [int(j not in negative) for j in range(4)]
            assert int(count) == bad(xs, a) <= B*(n-len(L))
            matched += 1
            ne += len(xs) <= 3
    assert next(emitted, None) is None
    print(len(cases), "formulas,", nt, "triples,", tries, "assignments,", perfect,
          "perfect constructions,", matched, "decodes including", ne, "exhaustive cases")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check()
