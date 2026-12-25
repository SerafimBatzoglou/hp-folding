"""Independent cyclic prefix check using integer difference constraints."""
from itertools import combinations
from audit_close_prefix import search, stats, tighten


def exclude(n, a, peaks, gap=0, extra=()):
    # Use exactly a centers. Deleting surplus centers can preserve the
    # specified peaks, leaves gaps empty, and respects upper bounds.
    assert sum(h for _, h in peaks) <= a
    period, width = 2*n, n-12
    vertices = range(period)
    d = [[a if i < j else 0 for j in vertices] for i in vertices]

    def edge(i, j, k):
        return i % period, j % period, k + (i//period - j//period)*a

    bounds = [edge(2*i, 2*i+1, 1) for i in range(n)]
    bounds += [edge(i, i+2*width, 13) for i in vertices]
    if gap:
        bounds.append(edge(0, 2*gap, 0))
    for i, h in peaks:
        bounds.append(edge(2*i+2, 2*i+1, -h))
        for k in range(1, h+1):
            for j in (i+k, i+13-k):
                bounds.append(edge(2*j+1, 2*(j+width), 12-k))
    bounds += [edge(2*i, 2*i+3, 2) for i in extra]
    for e in bounds:
        d = tighten(d, *e)
        if d is None:
            return True
    choices = []
    for i in range(n):
        for j in range(i+1, i+width+1):
            for k in range(j, j+11):
                end = k+width+1-(j-i)
                r, s = k-j+1, i+n-end+1
                assert r+s == 13
                for p, q in ((r, s), (s, r)):
                    choices.append((edge(2*i, 2*j+1, p+1), edge(2*k+1, 2*end, q-1)))
                    choices.append((edge(2*i+1, 2*j, p-1), edge(2*k, 2*end+1, q+1)))
    return search(d, choices)


def rotations():
    # Allow equal coordinates across opposite sets, including at the
    # original origin. Check both counts at every interior rank.
    for v in combinations(range(9), 4):
        for raw in combinations(range(9), 3):
            u = sorted(x if x >= v[0] else x+9 for x in raw)
            for h, cut in enumerate(v):
                rolled = [x if x >= cut else x+9 for x in u]
                offset = sum(x < cut for x in u)
                for i in range(len(v)+1):
                    wrap, j = divmod(h+i, len(v))
                    for closed in range(1 if i == len(v) else 2):
                        z = v[j]+closed
                        assert offset + sum(x < z+9*wrap for x in rolled) == (
                            sum(x < z for x in u) + wrap*len(u))
                        stats["rotations"] += 1


if __name__ == "__main__":
    assert __debug__
    rotations()
    for i in range(4, 16):
        assert exclude(16, 32, [(i, 5)], gap=4)
        stats["joint"] += 1
    print(stats)


def two(x, y, l, r):
    return max(min(x+y, max(l, r)), min(l+r, max(x, y)),
               min(x, l)+min(y, r), min(x, r)+min(y, l))


def three(x, y, z, l, m, r):
    # Read the six arcs in order, choosing each possible outside cut.
    rows = [x, l, y, m, z, r]
    values = [two(x, y, l, m+r), two(y, z, m, r+l), two(z, x, r, l+m)]
    for _ in rows:
        values.append(sum(min(a, b) for a, b in zip(rows[:3], rows[::-1])))
        rows = rows[1:] + rows[:1]
    return max(values)


def group_checks():
    for i in range(1, 16):
        assert exclude(16, 31, [(0, 8), (i, 4)])
        stats["eights"] += 1
        if two(7, 7, i, 16-i) < 13:
            assert exclude(16, 32, [(0, 7), (i, 7)])
            stats["sevens"] += 1
    for i in range(1, 15):
        if two(9, 9, i, 15-i) >= 13:
            continue
        extra = []
        for j in range(1, 15):
            if j == i:
                continue
            (u, a), (v, b) = sorted([(i, 9), (j, 1)])
            if three(9, a, b, u, v-u, 15-v) >= 13:
                extra.append(j)
        assert exclude(15, 32, [(0, 9), (i, 9)], extra=extra)
        stats["nines"] += 1
    for n, cap, goal in [(15, 9, 20), (16, 8, 17)]:
        for x in range(1, cap+1):
            for y in range(1, x+1):
                for z in range(1, x+1):
                    if x+y+z <= goal:
                        continue
                    if n == 15 and x+max(y, z) > 17:
                        continue
                    if n == 16 and x == 8:
                        assert max(y, z) >= 4
                        continue
                    for i, j in combinations(range(1, n), 2):
                        stats["triple configurations"] += 1
                        if three(x, y, z, i, j-i, n-j) >= 13:
                            continue
                        assert n == 16
                        assert exclude(16, 31, [(0, x), (i, y), (j, z)])
                        stats["triple prefix checks"] += 1


if __name__ == "__main__":
    stats.clear()
    group_checks()
    print(stats)
