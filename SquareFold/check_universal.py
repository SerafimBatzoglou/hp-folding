"""Independent checks for the small-minority finite proof. See UNIVERSAL.md."""

from collections import Counter
from itertools import product
from math import comb, gcd
from pathlib import Path
from random import Random
from subprocess import check_output
from chain import chain
from ledger import ledger


def necklaces(n, m):
    return sum(
        comb(n // d, m // d)
        for k in range(n)
        if m % (d := n // gcd(n, k)) == 0
    ) // n


def direct(gaps):
    # Work on single rotations and enumerate every transition explicitly.
    # A color change reveals nothing about the spacing until tested.
    n = len(gaps)
    col = [0]
    for x in gaps:
        col.append(col[-1] ^ (x != "0"))
    assert col.pop() == 0
    result, values = 0, {}

    def choices(g):
        return (0, 1) if g == "?" else (int(g == "1"),)

    for span in range(1, n):
        for i in range(n):
            j = (i + span) % n
            if col[i] == col[j] or (span == 1 and gaps[i] != "3"):
                continue
            for free in [False, True]:
                scores = []
                for l, r in product(choices(gaps[i]), choices(gaps[j - 1])):
                    v = 1
                    for a in range(1, span):
                        for b in range(1, span - a):
                            x, y = (i + a) % n, (j - b) % n
                            if (x, y, False) not in values:
                                continue
                            spent = 1 + values[x, y, False]
                            clear = 1 + values[x, y, True]
                            if col[x] == col[i]:
                                v = max(v, spent + free)
                                if free or (a - l >= 2 and b - r >= 2):
                                    v = max(v, clear)
                            else:
                                left, right = (a > l), (b > r)
                                if left == right:
                                    v = max(v, clear)
                                if free and (left or right):
                                    v = max(v, spent + left + right)
                    scores.append(v)
                values[i, j, free] = min(scores)
            if span < n - 1 or gaps[j] == "3":
                result = max(result, values[i, j, True])
    return result


def compare(rng):
    sample = [
        "".join(x)
        for n in range(3, 7)
        for x in product("013?", repeat=n)
        if (n - x.count("0")) % 2 == 0
    ]
    for n in range(7, 18):
        for _ in range(40):
            bits = [rng.randrange(2) for _ in range(n)]
            sample.append(
                "".join(
                    "0" if bits[i - 1] == bits[i] else rng.choice("13??")
                    for i in range(n)
                )
            )
    out = check_output(
        [".scratch/univ", "probe"], input="\n".join(sample) + "\n", text=True
    ).splitlines()
    assert len(sample) == len(out)
    for s, v in zip(sample, out):
        assert direct(s) == int(v), (s, v, direct(s))
    print("robust DP comparisons", len(out))


def verify_walk(w, walk):
    assert len(w) == len(walk) == len(set(walk))

    def dist(i, j):
        return sum(abs(a - b) for a, b in zip(walk[i], walk[j]))

    assert all(dist(i, i + 1) == 1 for i in range(len(w) - 1))
    return sum(
        dist(i, j) == 1
        for i, a in enumerate(w)
        if a == "H"
        for j in range(i + 2, len(w))
        if w[j] == "H"
    )


def replay(s, method, rng):
    # Make actual words with their two or three padding residues removed.
    candidates = [i for i, x in enumerate(s) if x in "34"]
    if not candidates:
        candidates = [i for i, x in enumerate(s) if x == "0"]
    assert candidates
    for trial in range(2):
        cut = rng.choice(candidates) + 1
        g = [int(x) or 2 for x in s[cut:] + s[:cut]]
        if g[-1] == 2:
            g[-1] = 4
        if trial:
            for i, x in enumerate(s[cut:] + s[:cut]):
                if x in "034":
                    g[i] += 2 * rng.randint(1, 6)
        t = "".join("H" + "P" * (d - 1) for d in g)
        pad = 2 + int(trial and g[-1] >= 4)
        w = t[:-pad]
        if trial:
            w = w[::-1]
        m = len(s) // 2
        assert w[::2].count("H") == w[1::2].count("H") == m
        walk = {"C": chain, "Z": ledger}[method](w)
        value = verify_walk(w, walk)
        assert 8 * value >= 6 * m + 6, (method, s, w, value)


def audit():
    rng = Random(401605)
    compare(rng)
    rows = Path(".scratch/univ.out").read_text().splitlines()[1:]
    rows = [tuple(map(int, s.split())) for s in rows]
    assert [r[:2] for r in rows] == [
        (m, e) for m in range(3, 17) for e in range(3 if m <= 6 else 1)
    ]
    expected = Counter()
    for m, e, words, nodes, tighter, extra, cases, z, c, failures in rows:
        assert words == necklaces(2 * m + e, m)
        assert failures == 0 and cases == 2 * (z + c) - extra
        expected[m, "Z"] += z
        expected[m, "C"] += c
    print("words nodes tighter refined cases zip chain failures")
    print(*(sum(col) for col in list(zip(*rows))[2:]))
    leaves = Path(".scratch/univ.leaves").read_text().splitlines()
    found = Counter()
    for row in leaves:
        method, s = row.split()
        found[len(s) // 2, method] += 1
        replay(s, method, rng)
    assert +expected == found
    print("residual leaves", len(leaves), "literal walks", 2 * len(leaves))


if __name__ == "__main__":
    audit()
