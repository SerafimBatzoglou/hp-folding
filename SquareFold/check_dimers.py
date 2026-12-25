"""Finite circular lemmas for marked dimers."""

from itertools import combinations
from alignment import optimize
from random import Random
from sparse import realize
from dimers import dimers, upper
from strip import score


def rings(m, lo, hi):
    # Mark edge 0, orient it XY. The cyclic gap before 0 is unmarked.
    n = 2 * m
    for rest in combinations(range(2, n), m - 1):
        w = [0] * n
        w[1] = 1
        for i in rest:
            w[i] = 1
        candidates = [i for i in range(2, n - 1) if w[i] != w[i + 1]]
        for t in range(lo, hi + 1):
            for d in combinations(candidates, t - 1):
                if all(v - u > 1 for u, v in zip(d, d[1:])):
                    yield w, (0,) + d


def simple(w, d):
    m = len(w) // 2
    v = w + w
    for i in range(m):
        if (i - 1) % (2 * m) in d or i + m - 1 in d:
            continue
        h = sum(v[i : i + m])
        if max(h, m - h) >= (m + 1) // 2 + 1:
            return True
        if m % 2:
            wanted = int(2 * h > m)
            for s in d:
                r = (s - i) % (2 * m)
                l = i + (r // m) * m
                p = wanted ^ (r // m)
                if p == w[s] and p in v[i + r + 2 : l + m]:
                    return True
                if p != w[s] and p in v[l : i + r]:
                    return True
    return False


def indices(w, d):
    a = [0]
    for i in range(len(w) - 1):
        a.append(a[-1] + (1 if i in d else 3 if w[i] != w[i + 1] else 4))
    return a


def check_walk(a, v, s, p):
    w = letters(a)
    walk = realize(len(w), p, s)
    assert score(w, walk) >= v
    # Independently check a cyclic-order and mark-only certificate.
    m = len(a)
    positions = [a.index(i) for i, _ in p] + [a.index(j) for _, j in p[::-1]]
    offsets = [(t - positions[0]) % m for t in positions]
    assert offsets == sorted(set(offsets))
    assert all((i - j) % 2 for i, j in p)
    paid = len(p) - sum(abs(i - j) == 1 for i, j in p)
    free = {0, 1}
    for (i, j), (k, l), op in zip(p, p[1:], s):
        if op == "P":
            assert (i - k) % 2
            long = {c for c, (x, y) in enumerate(((i, k), (j, l))) if abs(x - y) > 1}
            if len(long) == 2:
                free = {0, 1}
            else:
                assert long <= free
                free = {0, 1} - long
        else:
            assert not (i - k) % 2
            if op == "L":
                paid += int(i + 1 in a and j - 1 in a) + int(k - 1 in a and l + 1 in a)
                free = {0, 1}
            else:
                assert free == {0, 1} and op in "Zz"
                paid += 1 + sum(
                    t in a for t in ((j - 1, k - 1) if op == "Z" else (i + 1, l + 1))
                )
                free.clear()
    assert len(s) == len(p) - 1 and paid == v


def letters(a):
    s = ["P"] * (a[-1] + 1)
    for i in a:
        s[i] = "H"
    return "".join(s)


def random_test():
    rng = Random(912)
    for _ in range(3000):
        a = []
        for j in range(rng.randrange(1, 22)):
            a.append(a[-1] + rng.randrange(3, 20) if a else rng.randrange(4))
            if rng.randrange(3) == 0:
                a.append(a[-1] + 1)
        w = letters(a) + "P" * rng.randrange(4)
        walk = dimers(w)
        z = score(w, walk)
        if min(w[::2].count("H"), w[1::2].count("H")) >= 3:
            assert 8 * z >= 3 * upper(w), (w, z, upper(w))
    print("3000 random physical folds")


def finite(m, lo, hi):
    count = extra = bad = 0
    for w, d in rings(m, lo, hi):
        count += 1
        if simple(w, d):
            continue
        extra += 1
        a = indices(w, d)
        v, s, p = optimize(a)
        check_walk(a, v, s, p)
        if 8 * v < 3 * (2 * m + 2):
            if bad < 10:
                print("FAIL", w, d, v, s, p)
            bad += 1
    print(m, lo, hi, count, extra, bad)
    assert not bad


if __name__ == "__main__":
    finite(5, 1, 2)
    finite(9, 1, 2)
    finite(6, 3, 6)
    random_test()
