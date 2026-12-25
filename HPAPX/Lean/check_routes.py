"""Check emitted lattice paths without using the rank or detour formulas."""
from itertools import combinations, product
import sys

# Each triple gives y, z and the final x of the straight H-to-H core.
tips = [(1, 1, 2), (200, 1, 18), (200, 200, 2),
        (2, 1, 2), (2, 2, 18), (1, 2, 18)]


def box(a, b):
    assert sum(x != y for x, y in zip(a, b)) <= 1
    return tuple((min(x, y), max(x, y)) for x, y in zip(a, b))


def overlaps(a, b):
    return all(lo <= hi2 and lo2 <= hi for (lo, hi), (lo2, hi2) in zip(a, b))


def disjoint(left, right):
    return all(not overlaps(a, b) for a, b in product(left, right))


def parse(lines):
    routes = []
    for line in lines:
        tag, x, y, z = line.split()
        v = int(x), int(y), int(z)
        if tag == "start":
            routes.append((v, []))
        else:
            assert int(tag) > 0 and sum(map(abs, v)) == 1
            routes[-1][1].append((int(tag), v))
    assert len(routes) == len(tips)**2
    return routes


def check(routes):
    bodies = [box((-1, y, z), (last+1, y, z)) for y, z, last in tips]
    paths = {}
    total = count = 0
    for (i, j), (p, runs) in zip(product(range(6), repeat=2), routes):
        y, z, end = tips[i]
        yy, zz, _ = tips[j]
        assert p == (end+2, y, z)
        size = 1
        blocks = [box(p, p)]
        for n, delta in runs:
            # Include the new sites only. Each axial block represents
            # exactly the lattice sites in its closed bounding box.
            first = tuple(x+d for x, d in zip(p, delta))
            p = tuple(x+n*d for x, d in zip(p, delta))
            blocks.append(box(first, p))
            size += n
        assert p == (-2, yy, zz)
        assert size+3 == 120000 + ((y+z+yy+zz) % 2)
        assert all(not overlaps(a, b) for a, b in combinations(blocks, 2)), "revisit"
        assert disjoint(blocks, bodies)
        total += size
        paths[i, j] = blocks
    for (i, j), (k, l) in combinations(paths, 2):
        if i != k and j != l:
            assert disjoint(paths[i, j], paths[k, l])
            count += 1
    assert count == 450
    return total, count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    paths = parse(sys.stdin)
    total, pairs = check(paths)
    # Preserve the start, end and length. Two opposite steps inserted
    # into a long +y run and compensated in the -y run force a revisit.
    p, runs = paths[0]
    bad = runs.copy()
    up = next(i for i, (n, d) in enumerate(bad) if n > 1000 and d == (0, 1, 0))
    down = next(i for i, (n, d) in enumerate(bad) if n > 1000 and d == (0, -1, 0))
    bad[down] = bad[down][0]-1, bad[down][1]
    bad[up:up+1] = [(1, (0, 1, 0)), (1, (0, -1, 0)), (bad[up][0]-1, (0, 1, 0))]
    try:
        check([(p, bad)] + paths[1:])
    except AssertionError as exc:
        assert str(exc) == "revisit"
        print(f"Passed 36 routes, {total} P sites, {pairs} simultaneous pairs, rejected revisit")
    else:
        raise AssertionError("Missed an interior revisit")
