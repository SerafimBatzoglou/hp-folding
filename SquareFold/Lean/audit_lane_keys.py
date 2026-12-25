"""Independent small-order checks for the packed interval formulas."""

from itertools import combinations
from collections import Counter


def bits(value, length):
    return f"{value:0{length}b}"[::-1] if length else ""


def sub(pattern, word):
    it = iter(word)
    return all(c in it for c in pattern)


def least(m):
    n = 2 * m
    for indices in combinations(range(n), m):
        d = ["0"] * n
        for j in indices:
            d[j] = "1"
        direct = "".join(d)
        for w in (direct, direct.translate(str.maketrans("10", "01"))):
            if any((w[s:] + w[:s]) < direct for s in range(n)):
                break
        else:
            yield int(direct, 2)


def audit(m, stats):
    n = 2 * m
    mask = (1 << n) - 1
    for value in least(m):
        stats["least"] += 1
        order = bits(value, n)
        assert order[0] == "1"
        for k in range(1, n + 1):
            x = value >> k
            base = x << k
            stats["intervals"] += 1
            assert bits(x, n - k) == order[k:]
            a = k + x.bit_count() - m
            b = m - 1 - x.bit_count()
            assert a == order[1:k].count("0") and b == order[1:k].count("1")
            for sup in (base + (1 << k) - 1, mask - base):
                for h in range(1, n + 1):
                    z = sup << h
                    assert ((z | (z >> n)) & mask) >= base
                    stats["rotations"] += 1
            for i in range(a + 1):
                for j in range(b + 1):
                    stats["splits"] += 1
                    l = 1 | (((1 << j) - 1) << (i + 1)) | (x << (i + j + 1))
                    left = bits(l, i + j + 1 + n - k)
                    if sub(left, order):
                        continue
                    assert i and j
                    p, q = b - j + 2, a - i + 1
                    r = (1 << p) - 1 | (x << (p + q))
                    right = bits(r, p + q + n - k)
                    assert sub(right, order)
                    stats["required right"] += 1


if __name__ == "__main__":
    stats = Counter()
    for m in range(1, 9):
        audit(m, stats)
    print(dict(stats))
