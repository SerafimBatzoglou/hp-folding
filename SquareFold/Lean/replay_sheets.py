"""Independent scalar replay of the compressed columns in written Lean files.
Checks all accepted paths and the declared gain. Draws every Nth path.
"""

import argparse, re
from collections import Counter
from functools import lru_cache
from pathlib import Path
from replay_books import check


def column(text, n):
    if not text:
        return [0] * n
    inp = iter(ord(t) - 35 - (t > "\\") for t in text)
    out = []
    bank = [0]
    for op in inp:
        if op < 64:
            out.append(bank[-op] if op else 0)
        elif op < 86:
            shift = next(inp)
            k = 0
            for _ in range(op - 63):
                k = k * 64 + next(inp)
            bank.append(k << shift)
            out.append(bank[-1])
        else:
            assert op <= 88
            count = next(inp) + 1
            z = out[-1] if op != 86 else 0
            out.extend(z + (j + 1) * (op == 88) for j in range(count))
    assert len(out) == n
    return out


BYTE_POSITIONS = [
    [tuple(offset + i for i in range(8) if value & (1 << i)) for value in range(256)]
    for offset in range(0, 128, 8)
]


@lru_cache(maxsize=8192)
def ranks(x):
    assert 0 <= x < 1 << 128
    out = []
    j = 0
    while x:
        out.extend(BYTE_POSITIONS[j][x & 255])
        x >>= 8
        j += 1
    return tuple(out)


def path(bits, s, l, moves, x, y, d, t, total, stride):
    n = len(bits)
    a = ranks(x)
    b = ranks(y)[::-1]
    assert len(b) == d + 1 and 2 <= len(a) <= len(b)
    assert a[0] < n and b[0] < a[0] + n

    def far(u, v):
        return u + 1 < v or bool(l >> (u % n) & 1)

    def unit(u, v):
        return u + 1 == v and bool(s >> (u % n) & 1)

    draw = stride and total["paths"] % stride == 0
    if draw:
        steps = [a[0], b[0] % n]
    score = int(far(b[0], a[0] + n)) - int(not far(a[-1], b[len(a) - 1]))
    clear = True
    for k, u in enumerate(a):
        v = b[k]
        assert u < v and bits[u % n] != bits[v % n]
        if k == 0:
            continue
        i, j = a[k - 1], b[k - 1]
        odd = bits[u % n] != bits[i % n]
        spend = moves >> (k - 1) & 1
        adjacent = unit(i, u) and unit(v, j)
        score += 1
        if odd and adjacent:
            tag = "swap"
            clear = True
        elif spend:
            assert clear
            tag = "swap" if odd else "slide"
            score += far(i, u) + far(v, j) if odd else 1
            clear = False
        elif odd:
            assert far(i, u) and far(v, j)
            clear = True
            tag = "low"
        else:
            tag = "link"
        if draw:
            steps.extend([tag, u % n, v % n])
    assert score >= t, (bits, score, t)
    total["paths"] += 1
    if draw:
        for case in range(3):
            gaps = []
            for i, ch in enumerate(bits):
                even = bits[(i + 1) % n] == ch
                length = 1 + even
                if not s >> i & 1 and (case or l >> i & 1):
                    length += 2
                    if case == 2:
                        length += 2 * ((i * 5 + 7) % 13)
                gaps.append(length)
            if max(gaps) == 1:
                gaps[next(i for i in range(n) if not s >> i & 1)] = 3
            value = check(gaps, steps)
            assert value >= score, (bits, gaps, steps, value, score)
            total["drawings"] += 1


def order(bits, cols, d, t, total, stride):
    s, l, y, *paths = cols
    assert s * l == 0 and max(s, l, y) < 1 << len(bits)
    assert all(v.bit_count() <= 1 for v in (s, l, y))
    for k, pivots in enumerate([(s, l), (l | y, s), (l, s | y)]):
        if k > 0 and not (s or l) or k == 2 and not y:
            break
        path(bits, *pivots, *paths[3 * k : 3 * k + 3], d, t, total, stride)
    total["orders"] += 1


def fixed(m, t, a, b, line, total, extra=None):
    from replay_projected import unpack, PATTERN, numbers, decode

    n = 2 * m
    k = (b - a).bit_length() - 1
    assert 1 << k == b - a and not a % (1 << k)
    r = m - a.bit_count()
    assert r in (1, k)
    word = f"{a+(1<<r)-1:0{n}b}"[::-1]
    mo = re.search(r"\.packed \d+ \[[^\]]*\]", line)
    assert mo
    tokens = iter(re.findall(PATTERN, unpack(["(" + mo[0] + ")"])))
    assert numbers(next(tokens)) == [n]

    def visit(marked):
        op = next(tokens)
        if op.startswith(".branch"):
            (j,) = numbers(op)
            assert j not in marked and word[j] != word[(j + 1) % n]
            visit({**marked, j: 1})
            visit({**marked, j: 3})
            return
        if op == ".impossible":
            assert all(marked.get(i) == 1 for i in range(n))
            return
        assert op.startswith(".leaf")
        steps = decode(op)
        if extra is not None:
            extra(word, marked, steps, t)
        total["spacing leaves"] += 1
        for case in range(3):
            gaps = []
            for i, h in enumerate(word):
                z = marked.get(i, 1 + (h == word[(i + 1) % n]) + 2 * (case > 0))
                if z > 2 and case == 2:
                    z += 2 * ((i * 7 + 11) % 13)
                gaps.append(z)
            if max(gaps) == 1:
                gaps[next(i for i in range(n) if i not in marked)] = 3
            assert check(gaps, steps) >= t
            total["fixed drawings"] += 1

    visit({})
    assert next(tokens, None) is None
    total["fixed"] += 1


def audit(paths, stride):
    total = Counter()
    start = None
    counts = None
    for file in paths:
        for line in file.read_text().splitlines():
            if line.startswith(("theorem rows", "theorem gate")):
                m, t, a, b = map(int, line.split(" : Range ")[1].split()[:4])
                if line.startswith("theorem gate0 ") and start is not None:
                    assert a <= start < b
                    start = a
                assert counts in (None, (m, t)) and start in (None, a)
                counts = (m, t)
                start = a
            elif line.startswith("    (ticket := .packed "):
                fixed(m, t, a, b, line, total)
                start = b
            elif line.startswith("theorem covered "):
                assert start == 1 << (2 * m)
            elif line.startswith("  apply Sheet.proves"):
                data, tail = line.split(" (n := ")
                n, d = map(int, re.findall(r"\d+", tail))
                cols = re.findall(r'\(lane%"([^"]*)"\)|(0)', data)
                assert len(cols) == 31
                for k, x, h, i, j, p, q, *choices in zip(
                    *(column(s, n) for s, _ in cols), strict=True
                ):
                    assert start == x << k and 0 < k <= 2 * m
                    a = start
                    start += 1 << k
                    assert start <= 1 << (2 * m)
                    if h:
                        mask = (1 << (2 * m)) - 1
                        assert 1 <= h <= 2 * m
                        assert (
                            min(
                                ((u << h) | (u >> (2 * m - h))) & mask
                                for u in (mask - a, start - 1)
                            )
                            < a
                        )
                        total["rotations"] += 1
                        continue
                    suffix = f"{x:0{2*m-k}b}"[::-1]
                    zeros = k - m + suffix.count("1")
                    ones = m - 1 - suffix.count("1")
                    assert i <= zeros and j <= ones
                    assert p == ones + 2 - j and q == zeros + 1 - i
                    order(
                        "1" + "0" * i + "1" * j + suffix,
                        choices[:12],
                        d,
                        t,
                        total,
                        stride,
                    )
                    if i * j:
                        order(
                            "1" * p + "0" * q + suffix,
                            choices[12:],
                            d,
                            t,
                            total,
                            stride,
                        )
                    total["projections"] += 1
                assert start == b
        print(file.name, start, dict(total), flush=True)


if __name__ == "__main__":
    assert __debug__
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("paths", type=Path, nargs="+")
    p.add_argument("--stride", type=int, default=100)
    a = p.parse_args()
    audit(a.paths, a.stride)
