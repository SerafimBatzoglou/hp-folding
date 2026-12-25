"""Exhaustive finite checks of occurrence splitting, graph padding and rounding."""
from collections import Counter
from subprocess import run
from pathlib import Path


def queries(xs):
    for j in range(0, len(xs), 3):
        yield tuple(2*i + xs[i] % 2 for i in range(j, j+3))
    for i, x in enumerate(xs):
        ids = [j for j, y in enumerate(xs) if y//2 == x//2]
        m = len(ids)
        assert 1 <= m <= 8
        p = 1 << (m-1).bit_length()
        for d in range(16):
            tag, slot = divmod(d, 8)
            ix = tag*m + ids.index(i)
            j = ids[slot % m] if ix < p and slot < p else i
            for b in [0, 1]:
                yield 2*i+(1-b), 2*j+b, 2*j+b


def score(rows, a):
    return sum(all(a[x//2] != x % 2 for x in row) for row in rows)


def main():
    cases = [(0, 1, 4), (1, 2, 6), (0, 0, 0, 1, 1, 1), (0, 1, 3, 0, 1, 0),
             (3, 7, 5, 4, 2, 1, 6, 0, 2), (0, 0, 0, 0, 0, 0, 0, 0, 3),
             (1, 1, 1, 0, 0, 0, 0, 3, 3)]
    data = "".join(" ".join(map(str, xs))+"\n" for xs in cases)
    out = run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
               "--run", "SplitCheck.lean"], input=data, stdout=-1, text=True,
              check=True, cwd=Path(__file__).resolve().parent)
    stream = iter(out.stdout.splitlines())
    assignments = clauses = 0
    for xs in cases:
        rows = list(queries(xs))
        assert len(rows) == 97*(len(xs)//3)
        assert rows == [tuple(map(int, next(stream).split())) for _ in rows]
        assert Counter(x//2 for row in rows for x in row) == {i: 97 for i in range(len(xs))}
        original = [xs[j:j+3] for j in range(0, len(xs), 3)]
        clauses += len(rows)
        for mask in range(1 << len(xs)):
            u = [(mask >> i) & 1 for i in range(len(xs))]
            groups = [[u[i] for i, x in enumerate(xs) if x//2 == z] for z in range(4)]
            a = [int(2*sum(g) > len(g)) for g in groups]
            digits, bad = next(stream).split()
            assert list(map(int, digits)) == a
            failed = score(rows, u)
            changed = sum(u[i] != a[x//2] for i, x in enumerate(xs))
            assert int(bad) == score(original, a) <= failed
            assert changed <= failed-score(rows[:len(original)], u)
            if not changed:
                assert failed == int(bad)
            assignments += 1
    assert next(stream, None) is None
    print(len(cases), "formulas,", clauses, "expanded clauses,", assignments, "assignments")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    main()
