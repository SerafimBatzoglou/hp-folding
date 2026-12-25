"""Test the sector inequalities by independent subsequence and walk counts."""

from collections import Counter
from random import Random
from capacity import fold
from check_turns import audit
from strip import score


def sectors(total, parts=()):
    if not total:
        yield parts
    for width in range(1, total + 1):
        if parts and 2 * max(max(parts), width) > 3 * min(min(parts), width):
            continue
        yield from sectors(total - width, parts + (width,))


def text(parts):
    return "".join("X" * (2 * d) + "Y" * d for d in parts)


def opposite(a, b):
    # Common subsequence of a and the complement of reversed b.
    row = [0] * (len(b) + 1)
    for c in a:
        t = [0]
        for j, d in enumerate(b[::-1]):
            t.append(max(t[-1], row[j + 1], row[j] + (c != d)))
        row = t
    return row[-1]


def nested(w):
    data = {}
    for k in range(1, len(w) + 1):
        for i in range(len(w) - k + 1):
            j = i + k - 1
            data[i, j] = max(
                data.get((i + 1, j), 0),
                data.get((i, j - 1), 0),
                data.get((i + 1, j - 1), 0) + (w[i] != w[j]),
            )
    return data[0, len(w) - 1]


def test_partition(a, b, stats):
    if len(a) > len(b):
        a, b = b, a
    blocks = []
    j = 0
    if max(b) <= min(a):
        stats["floor"] += 1
        x = y = 0
        for d in a:
            x += d
            i = j
            while j < len(b) and y + b[j] <= x:
                y += b[j]
                j += 1
            blocks.append(b[i:j])
    else:
        stats["packing"] += 1
        for k, d in enumerate(a):
            i = j
            while len(b) - j > len(a) - k - 1 and 2 * sum(b[i : j + 1]) <= 5 * d:
                j += 1
            blocks.append(b[i:j])
    assert j == len(b)
    for d, group in zip(a, blocks):
        u = sum(group)
        assert group and 2 * u <= 5 * d and (2 * u >= d or 4 * group[-1] >= d), (
            a,
            b,
            d,
            group,
        )
        if 2 * u < d:
            stats["short"] += 1
        stats["group"] += 1


def physical(z, paired, rng, stats):
    letters = "".join("X" * (d * (1 + paired)) + "Y" * d for a in z for d in a)
    rotate = rng.randrange(len(letters))
    letters = letters[rotate:] + letters[:rotate]
    h = []
    for j, c in enumerate(letters):
        if j == 0:
            h.append(rng.randrange(6))
        else:
            equal = c == letters[j - 1]
            if equal and c == "X":
                d = 4 if paired else 6
            elif equal:
                d = 2
            else:
                d = 3 if paired else 5
            h.append(h[-1] + d + 2 * rng.choice((0, 0, 0, 1, 5)))
        if c == "Y" and paired:
            h.append(h[-1] + 2)
    w = "".join("H" if i in h else "P" for i in range(h[-1] + 1 + rng.randrange(6)))
    p = (h[0] % 2) ^ int(letters[0] == "Y")
    assert w[p::2].count("H") == w[1 - p :: 2].count("H") == len(h) // 2
    k = len(z)
    t = sum(z[0])
    if paired:
        count = 2 * audit(w, p, False, stats)
    else:
        walk = fold(w, h, p)
        count = score(w, walk)
        assert count == sum(
            abs(x - u) + abs(y - v) == 1
            for i, (x, y) in enumerate(walk)
            for j, (u, v) in enumerate(walk)
            if j >= i + 2 and w[i] == w[j] == "H"
        )
        stats["capacity"] += 1
    assert 4 * count >= (1 + paired) * t * (3 * k + 1)
    if len(h) // 2 >= 3:
        assert 8 * count >= 3 * (len(h) + 2)
    stats["physical"] += 1


def check():
    stats = Counter()
    # The exact weaker threshold can fail without the scale assumption.
    assert opposite(text((1, 1, 5)), text((1, 1, 5))) == 10
    for n in range(1, 19):
        options = list(sectors(n))
        for a in options:
            assert nested(text(a)) == n
            stats["self"] += 1
            for b in options:
                test_partition(a, b[::-1], stats)
                assert 2 * opposite(text(a), text(b)) >= 3 * n, (a, b)
                stats["pair"] += 1
    print(stats, flush=True)
    rng = Random(921397)
    for _ in range(15000):
        n = rng.randint(6, 200)
        opts = []
        for k in range(2):
            count = rng.choice(
                [
                    r
                    for r in range(1, n + 1)
                    if n % r == 0 or 2 * (n // r + 1) <= 3 * (n // r)
                ]
            )
            q, rem = divmod(n, count)
            a = [q + 1] * rem + [q] * (count - rem)
            rng.shuffle(a)
            opts.append(a)
        test_partition(*opts, stats)
    for n in range(1, 13):
        opts = list(sectors(n))
        for k in range(1, min(10, 42 // n) + 1):
            for _ in range(6):
                z = rng.choices(opts, k=k)
                for paired in (True, False):
                    physical(z, paired, rng, stats)
    for z in [
        [(12,), (1,) * 12, (4,) * 3, (3,) * 4, (2,) * 6],
        [(24,), (1,) * 24, (8,) * 3],
    ]:
        for paired in (True, False):
            physical(z, paired, rng, stats)
    print(stats)


if __name__ == "__main__":
    check()
