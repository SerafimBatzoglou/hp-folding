"""Check the Lean menu arithmetic and mirror against the old cubic drawings.

The Python oracle enumerates options by increasing height, not by inverting
credit. Extra intervening primaries can be ignored by the coupled rules.
"""
from collections import Counter
from itertools import chain, product
import os
import random
import subprocess

from check_spans import HERE, audit, single_options, stamps
import mixed


def trials():
    rng = random.Random(199500)
    for h in range(1, 32):
        for stretch, exit_sign in product((1, 3), (-1, 1)):
            for bonus in (1, 2, 3):
                r = 2*h + bonus - 2
                if r > 62 or (bonus == 3 and not 2 <= h <= 28):
                    continue
                row = (0,)*h+(exit_sign*(h+bonus),)
                a, b = stamps(row, rng, stretch)
                yield r, a[1:-1], b, a[-1]
    for h in range(2, 15):
        # Plain at h+1 and extra at h, both witnessing 2h+1.
        a, b = stamps((0,)*(h+1)+(h+3,), rng, 3)
        yield 2*h+1, a[1:-1], b, a[-1]
    for h, first, stretch, end, extra, boost in product(
            (1, 2, 3), (3, -3, 4), (1, 4), (-1, 1), (0, 2), (0, 1)):
        # Put the last usable run before any excess primaries.
        row = (first,)+(0,)*(h-1)+(end*(h+2+boost),)+(0,)*extra
        a, b = stamps(row, rng, stretch)
        yield 2*h+1+boost, a[1:-1], b, a[-1]
    for row, stretch in product(((7, 0, 7), (4, 6, 6), (6, 6, 4),
                                 (3, 6, 6), (6, 6, 3), (7, 7, 7)), (1, 4)):
        a, b = stamps(row, rng, stretch)
        yield 8, a[1:-1], b, a[-1]


def options(r, u, v, d, down):
    yield from single_options(r, u, v, d, down)
    for h in range(1, min(4, len(u))):
        for name, path in single_options(r, u[:h], v, d, down):
            if name in ("coupled", "boost", "unit"):
                yield name, path


def fields(pts):
    return " ".join(map(str, chain.from_iterable(pts)))


def run():
    requests, expected, details = [], [], []
    for r, u, v, d in trials():
        paths = [dict(options(r, u, v, d, down)) for down in (False, True)]
        assert paths[0] and paths[0].keys() == paths[1].keys(), (r, u, v, d)
        for name in paths[0]:
            pair = [list(paths[k][name]) for k in (0, 1)]
            for down, pts in enumerate(pair):
                audit(pts, u, v, d, r, bool(down))
            requests.append(fields(pair[0]))
            expected.append(fields(pair[1]))
        details.append((r, len(u), set(paths[0])))
    result = subprocess.run(["lake", "env", "lean", "-j2", "--run", "CheckMenu.lean"],
                            cwd=HERE, env={**os.environ, "LEAN_NUM_THREADS": "2"},
                            text=True, input="\n".join(requests)+"\n", capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stdout[-500:]+result.stderr[-500:])
    lines = result.stdout.splitlines()
    table = {}
    for line in lines[:7]:
        label, *values = line.split()
        assert len(values) == 63
        table[label.split(".")[-1]] = list(map(int, values))
    hooks = [*range(97), 257]
    for h, line in zip(hooks, lines[7:7+len(hooks)], strict=True):
        path = [(x, y, 0) for x, y in mixed.hook(h)] + [(1, 1, 0)]
        assert line == fields(path)
        assert path[-2] == (0, 1, 0)
        if h:
            assert path[-4] == (-1, 2, 0)
    assert lines[7+len(hooks):] == expected
    assert len(table) == 7
    coefficients = dict(plain=-1, tip=0, extra=1, coupled=1, boost=2, unit=2)
    for label, values in table.items():
        for r, actual in enumerate(values):
            heights = [h for h in range(1, 33) if
                       (h == 2 and r == 8 if label == "eight" else 2*h+coefficients[label] == r)]
            assert actual == next(iter(heights), 0), (label, r, actual, heights)
    counts = Counter()
    ambiguous = omitted = 0
    for r, q, names in details:
        label = next(s for s in table if s in names)
        h = table[label][r]
        assert 0 < h <= q
        counts[label] += 1
        ambiguous += len(names) > 1
        omitted += h < q
    assert counts.keys() == table.keys() and ambiguous and omitted, counts
    print(f"{len(details)} requests, {ambiguous} ties, {omitted} using fewer primaries, "
          f"{len(expected)} reflected paths, {len(hooks)} hooks, {dict(counts)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the regression requires assertions")
    run()
