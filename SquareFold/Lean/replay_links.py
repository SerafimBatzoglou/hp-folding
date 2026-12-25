"""Replay the printed chain proofs without the generator or its binary format."""

import re, argparse
from collections import Counter
from pathlib import Path
from replay_sheets import column, fixed, order


def rows(data, n, d):
    if "Dense.expand" not in data:
        cols = re.findall(r'\(lane%"([^"]*)"\)|(0)', data)
        assert len(cols) == 24
        yield from zip(*(column(s, n) for s, _ in cols), strict=True)
        return
    assert data.startswith(f"  apply Edge.proves (s := (Dense.expand {n} ")
    pieces = re.findall(r'fused%"([^"]*)"', data)
    assert len(pieces) == 4

    def read(part, widths):
        strings = part.split("!")
        assert len(strings) == len(widths)
        values = [column(s, n) for s in strings]
        for vs, w in zip(values, widths):
            assert max(vs) < 1 << w
        return zip(*values, strict=True)

    def expand(part):
        for seq, shift, k, count, w in read(part, [56, 6, 6, 5, 21]):
            if not seq:
                assert shift == k == count == w == 0
                yield [0, 0, 0]
                continue
            assert seq % 2 and k and seq.bit_length() > k
            u = (seq % (1 << k)) << shift
            v = (seq >> k) << (shift + k)
            assert (u >> shift).bit_length() == k and count + u.bit_count() == d + 1
            assert u.bit_count() == v.bit_count() and shift + k >= count
            yield [w, u, v + (1 << count) - 1]

    header = read(pieces[0], [6, 6] + 9 * [5] + [6, 6, 56])
    for h, p, q, r in zip(header, *(expand(part) for part in pieces[1:]), strict=True):
        k, rot, *counts, i, j, x = h
        yield [k, x, rot, *counts, 0, (1 << i) // 2, (1 << j) // 2, *p, *q, *r]


def audit(files, stride, initial=None):
    total = Counter()
    start, counts = initial, None
    width = 0
    pending = None
    for file in files:
        for line in file.read_text().splitlines():
            if line.startswith("theorem link"):
                m, t, a, b = map(int, line.split(" : Range ")[1].split()[:4])
                assert (
                    start in (None, a) and counts in (None, (m, t)) and pending is None
                )
                counts = (m, t)
                start = a
            elif line.startswith("    (tree := "):
                from replay_rich import rich

                rich(m, t, a, b, line, total)
                start = b
            elif line.startswith("    (ticket := .packed "):
                fixed(m, t, a, b, line, total)
                start = b
            elif line.startswith("theorem covered "):
                assert start == 1 << (2 * m)
            elif line.startswith("  apply Edge.proves"):
                data, tail = line.split(" (n := ")
                n, d = map(int, re.findall(r"\d+", tail))
                for k, x, h, na, nb, j, r, l, i, f, g, z, *choices in rows(data, n, d):
                    assert start == x << k and 0 < k <= 2 * m
                    stop = start + (1 << k)
                    assert stop <= 1 << (2 * m)
                    if h:
                        assert pending is None and 1 <= h <= 2 * m
                        mask = (1 << (2 * m)) - 1
                        assert (
                            min(
                                ((u << h) | (u >> (2 * m - h))) & mask
                                for u in (mask - start, stop - 1)
                            )
                            < start
                        )
                        start = stop
                        total["rotations"] += 1
                        continue
                    suffix = f"{x:0{2*m-k}b}"[::-1]
                    assert na == k + suffix.count(
                        "1"
                    ) - m and nb == m - 1 - suffix.count("1")
                    if pending is None:
                        assert (j, r) in ((0, na), (nb, 0))
                        width = 0
                    else:
                        assert pending == (j, r, k)
                    assert 1 <= z <= 31
                    if r + l > na:
                        assert z == r + l - na
                        pattern = "1" * j + "0" * z + "1" * i
                    else:
                        assert z == i + j - nb
                        pattern = "0" * l + "1" * z + "0" * r
                    order("1" + pattern + suffix, choices, d, t, total, stride)
                    width += 1
                    if f:
                        assert l and i and g and i + f == nb + 1 and l + g == na + 1
                        pending = (f, g, k)
                    else:
                        assert (l, i) in ((0, nb), (na, 0))
                        pending = None
                        total["chains"] += 1
                        total["max length"] = max(total["max length"], width)
                        start = stop
                assert start == b and pending is None
        print(file.name, start, dict(total), flush=True)
    return start, total


if __name__ == "__main__":
    assert __debug__
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", type=Path, nargs="+")
    p.add_argument("--stride", type=int, default=100)
    args = p.parse_args()
    audit(args.files, args.stride)
