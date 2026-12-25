"""Untrusted encoding for Lane.Sheet.proves. All semantic checks are in Lean."""

from audit_lane_choices import choice
from replay_projected import PATTERN, numbers, decode
import re

TOKEN = re.compile(PATTERN)


def tree(q, text, d):
    it = iter(TOKEN.findall(text))

    def visit(s, l):
        token = next(it)
        if token.startswith(".branch"):
            (j,) = numbers(token)
            yield from visit(s | 1 << j, l)
            yield from visit(s, l | 1 << j)
        else:
            assert token.startswith(".leaf"), token
            yield q, s, l, decode(token)

    a = choice(list(visit(0, 0)), d)
    assert a and next(it, None) is None
    return a[2:]


def bounds(row):
    k, x = row[:2]
    return x << k, (x + 1) << k


def row(line, m, d):
    header, *paths = line.rstrip().split("\t")
    sk, sbase, op, s, t = header.split()
    k, base, i, j = map(int, (sk, sbase, s, t))
    x = base >> k
    assert base == x << k
    if op == "R":
        return [k, x, 2 * m - i] + [0] * 28
    assert op == "P"
    a = k + x.bit_count() - m
    b = m - x.bit_count() - 1
    p = b - j + 2
    q = a - i + 1
    suffix = f"{x:0{2*m-k}b}"[::-1]
    u = tree("1" + "0" * i + "1" * j + suffix, paths[0], d)
    v = tree("1" * p + "0" * q + suffix, paths[1], d) if i * j else [0] * 12
    return [k, x, 0, i, j, p, q, *u, *v]


def structure(xs):
    def paths(x):
        return "⟨" + ",".join(x) + "⟩"

    def trials(x):
        return paths([*x[:3], *(paths(x[j : j + 3]) for j in (3, 6, 9))])

    return paths(
        [paths(xs[:2]), xs[2], paths([*xs[3:7], trials(xs[7:19]), trials(xs[19:31])])]
    )


def plain(batch):
    def literal(xs):
        return (
            '(pack%"' + "".join(f"{y:032x}" for y in reversed(xs)) + '")'
            if any(xs)
            else "0"
        )

    return structure([literal(column) for column in zip(*batch)])


def proof(batch, m, d, t, name="example", encoder=plain):
    a, b = bounds(batch[0])[0], bounds(batch[-1])[1]
    return (
        f"{name} : Range {m} {t} {a} {b} := by\n"
        f"  apply Sheet.proves (r := {encoder(batch)}) (n := {len(batch)}) (d := {d}) (by decide) (by decide) (by decide) (by decide) (by decide)\n"
        f"  decide +kernel\n"
    )


ALPHABET = "".join(chr(d) for d in range(35, 127) if d != 92)


def encode(xs):
    chars = []
    table = {}
    size = 0
    i = 0
    while i < len(xs):
        x = xs[i]
        assert 0 <= x < 1 << 128
        if not x or (i and x in (xs[i - 1], xs[i - 1] + 1)):
            inc = bool(x and x != xs[i - 1])
            j = i + 1
            while j < min(len(xs), i + 64) and xs[j] == xs[j - 1] + inc:
                j += 1
            if j - i >= 3 or (inc and j - i >= 2):
                chars.extend([86 if not x else 87 + inc, j - i - 1])
                i = j
                continue
        i += 1
        if not x:
            chars.append(0)
        elif size - table.get(x, -64) < 63:
            chars.append(size - table[x] + 1)
        else:
            size += 1
            table[x] = size
            k = min(63, (x & -x).bit_length() - 1)
            x >>= k
            length = (x.bit_length() + 5) // 6
            chars.extend([63 + length, k])
            chars.extend((x >> (j * 6)) & 63 for j in reversed(range(length)))
    return "".join(ALPHABET[v] for v in chars)


def compact(batch):
    def literal(xs):
        return '(lane%"' + encode(xs) + '")' if any(xs) else "0"

    return structure([literal(column) for column in zip(*batch)])


PRELUDE = """module

public import SquareFold.LaneData

@[expose] public section
open SquareFold.Lane
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 16000000
"""
