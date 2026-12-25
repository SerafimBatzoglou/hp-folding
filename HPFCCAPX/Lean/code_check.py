"""Check Lean's collision filter, address order and translated-box counts."""
from itertools import combinations, product
from pathlib import Path
from random import Random
from subprocess import check_output


def around(point, s):
    return product(*(range(x-s, x+s+1) for x in point))


def near(a, b, s):
    return max(abs(x-y) for x, y in zip(a, b)) <= s


def survivors(points, s):
    # The 9 distinct keys map in order to 0,1,...,6,0,1.
    # Build output buckets explicitly, then mark both ends of each pair.
    keys = list(product(range(6), range(3)))
    bucket = [[] for _ in range(7)]
    for i, j in keys:
        bucket[(3*(i//2)+j) % 7].append((i, j))
    bad = set()
    for group in bucket:
        for (i, j), (l, m) in combinations(group, 2):
            if (i//2, j) != (l//2, m) and near(points[i], points[l], s):
                bad.update([(i, j), (l, m)])
    # Check the counting proof by recomputing every larger window.
    centers = {c for point in points for c in around(point, s)}
    large = 0
    small = 0
    for c in centers:
        cover = {i for i, x in enumerate(points) if near(c, x, 2*s)}
        repeated = set()
        for group in bucket:
            inside = [(i, j) for i, j in group if i in cover]
            if len({(i//2, j) for i, j in inside}) >= 2:
                repeated.update(inside)
        marked = {(i, j) for i, j in bad if near(c, points[i], s)}
        assert marked <= repeated
        large += len(cover)
        small += len(marked)
    assert small == len(bad)*(2*s+1)**3
    assert large <= len(points)*(4*s+1)**3 <= 8*len(points)*(2*s+1)**3
    return "".join("0" if key in bad else "1" for key in keys)


def main():
    rng = Random(1821)
    cases = []
    for s in (0, 1, 2):
        for d in [s, s+1]:
            cases.append((s, [(0, 0, 0)]*2 + [(7, 7, 7)]*2 + [(d, -d, d)]*2))
        for _ in range(32):
            points = [tuple(rng.randint(-2, 2) for _ in range(3)) for _ in range(6)]
            cases.append((s, points))
    data = "".join(str(s)+" "+" ".join(str(v) for p in pts for v in p)+"\n"
                   for s, pts in cases)
    output = check_output(["lake", "env", "lean", "-DautoImplicit=false",
                           "-DwarningAsError=true", "--run", "CodeCheck.lean"],
                          input=data, text=True, cwd=Path(__file__).resolve().parent).splitlines()
    expected = "".join(str(((a == 2)+(b == 1)+(c == 0)) % 2)
                       for a, b, c in product(range(4), repeat=3))
    assert output[0] == expected
    assert len(output) == len(cases)+1
    for (s, points), result in zip(cases, output[1:]):
        assert survivors(points, s) == result, (s, points, result)
    print("64 addresses,", len(cases), "window configurations,",
          18*len(cases), "retention decisions verified")


if __name__ == "__main__":
    main()
