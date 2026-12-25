"""Round-trip the polynomial row codes on all short self-avoiding walks."""

from collections import Counter
from audit_sweep import scan, check


def instructions(positions, y):
    n = len(positions)
    codes = []
    for i, (x, k) in enumerate(positions):
        if k != y:
            key = int(k < y)
        else:
            up = (i + 1 < n and positions[i + 1] == (x + 1, k)) or (
                i > 0 and positions[i - 1] == (x - 1, k)
            )
            address = x + n - i if up else x + i
            assert 0 <= address <= 3 * n
            key = 2 + 4 * int(up) + 8 * address
        if not codes or key != codes[-1][1]:
            codes.append((i, key))
    return codes


def at(code, n, K, i):
    for _ in range(2 * K + 1):
        code, u = divmod(code, (n + 1) * 8 * (3 * n + 1))
        bits, start = divmod(u, n + 1)
        if start <= i:
            x = max(0, bits // 8 + (i - n if bits & 4 else -i)) if bits & 2 else 0
            return (bool(bits & 1), bool(bits & 2), x)
    raise AssertionError("missing marker")


def walks(path, remaining):
    yield path
    if remaining:
        x, y = path[-1]
        for v in ((x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)):
            if v not in path:
                yield from walks(path + [v], remaining - 1)


def audit(path, stats):
    n = len(path)
    pos = [(x + n, y + n) for x, y in path]
    assert all(1 <= x <= 2 * n and 1 <= y <= 2 * n for x, y in pos)
    K = max(
        sum((a[1] < y) != (b[1] < y) for a, b in zip(pos, pos[1:]))
        for y in range(2 * n + 2)
    )
    base = 8 * (n + 1) * (3 * n + 1)
    rows = []
    for y, expected in enumerate(scan(pos, 2 * n)):
        codes = instructions(pos, y)
        assert len(codes) <= 2 * K + 1
        z = 0
        for start, key in codes:
            z = base * z + (n + 1) * key + start
        assert 0 <= z < base ** (2 * K + 1)
        actual = [at(z, n, K, i) for i in range(n)]
        for (b, h, x), (u, v, zx) in zip(expected, actual):
            assert (b, h) == (u, v) and (not h or x == zx)
        rows.append(actual)
        stats["rows"] += 1
    assert check(rows)
    stats["walks"] += 1
    stats["max crossings"] = max(stats["max crossings"], K)


if __name__ == "__main__":
    assert __debug__
    stats = Counter()
    audit([], stats)
    for path in walks([(0, 0)], 8):
        audit(path, stats)
    print(dict(stats))
