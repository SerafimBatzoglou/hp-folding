"""Reconstruct contact counts and check the emitted assignment tree for 35.
Run with PYTHONPATH=. from HP3D. No certificate generator is imported.
"""

from ast import literal_eval
from functools import cache
from pathlib import Path
import re

from arches_checks import BAR
from lookahead import layer, catalogue
from patterns import edges, crossing, fcc
from switches import shapes, switches
from walk_checks import DELTAS

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[1] / "HP3D"


@cache
def profile(num):
    p, j = divmod(num, 723)
    assert p in (0, 1)
    k, _, masks, _ = catalogue()[j]
    path, lanes = layer(j, p, 0, [(min(masks) >> i) & 1 for i in range(k - 1)])
    assert len(path) == k == len(set(path))
    extra = tuple(sorted(set(path) - set(BAR)))
    if j < 113:
        accepted = set(shapes()[j][2]) | switches().get(j, set())
    else:
        accepted = {0}
        for i, lane in enumerate(lanes):
            if not lane:
                continue
            need = {v + (1 << i) for v in accepted}
            a, b = map(fcc, path[i : i + 2])
            if tuple(y - x for x, y in zip(a, b)) not in DELTAS:
                accepted = need
            else:
                accepted |= need
    base = 11 + edges(BAR + extra) - 9 + crossing(BAR, extra) + crossing(extra, BAR)
    return k, path[0][0], path[-1][0], extra, base, accepted


def decode(d):
    i = d % 2048
    n = (d >> 11) % 32
    w = (d >> 16) % 4
    m = (d >> 18) % 2**23
    x = (d >> 41) % 4
    price = (d >> 43) % 128
    j = d >> 50
    k, start, end, E, p, A = profile(i)
    assert start == x and n + 1 == k and m % (2**w) == 0
    assert all(m | a in A for a in range(2 ** min(w, n)))
    if j >= 4:
        _, rx, _, G, _, _ = profile(j - 4)
        p += crossing(E, G)
    else:
        rx = j
    assert (rx == 0) == (end == 0) and rx <= end
    assert p == price <= 127
    return i, k, m, w, x, p, j


def leaves():
    for source in sorted(ROOT.glob("RefinedStops*.lean")):
        parts = re.split(r"def v(\d+) : Six.Fork :=\s*", source.read_text())[1:]
        for key, body in zip(parts[::2], parts[1::2], strict=True):
            prefix = bin(int(key))[3:]
            tokens = iter(re.finditer(r"\.split|\.leaf (\[\(.*?\)\])", body))

            def visit(v):
                node = next(tokens)
                if node[1]:
                    yield v, literal_eval(node[1])
                else:
                    yield from visit(v + "0")
                    yield from visit(v + "1")

            yield from visit(prefix)
            assert next(tokens, None) is None


def check():
    h = re.search(r"0x[\da-f]+", (ROOT / "RefinedData00.lean").read_text())[0]
    code = int(h, 16)
    assert len(h) == 2 + 5392 * 16
    cards = [decode((code >> (64 * i)) % (2**64)) for i in range(5392)]
    used = set()
    words = set()
    steps = 0
    tight = 0
    for v, lines in leaves():
        assert 1 <= len(v) <= 96
        assert v not in words
        words.add(v)
        assert sorted(b for b, _ in lines) == list(range(6))
        total = 0
        for a, (b, path) in enumerate(lines):
            u = a % 3
            needs = 2 * (a // 3)
            for index in path:
                assert 0 <= index < len(cards)
                steps += 1
                used.add(index)
                i, k, m, w, x, p, j = cards[index]
                assert i == needs - 4 if needs >= 4 else x == needs
                assert w == max(0, 3 - u)
                interior = ("000" + v)[u : u + k - 1]
                assert len(interior) == k - 1 and int(interior[::-1], 2) == m
                total += 3 * p - 11 * k
                needs = j
                u += k
            assert u == len(v) + b % 3 and needs == 2 * (b // 3)
        cost = 45 * v.count("0") - 6 * v.count("1") - 157 * v.count("01")
        assert 20 * total >= 6 * cost
        tight += int(20 * total == 6 * cost)
    assert steps == 599202 and len(used) == 5392
    assert len(words) == 14812 and max(map(len, words)) == 92
    assert sum(1 << (96 - len(v)) for v in words) == 1 << 96
    assert all(not any(v[:k] in words for k in range(1, len(v))) for v in words)
    print(
        len(words),
        "stops",
        steps,
        "row uses",
        len(used),
        "instructions",
        tight,
        "tight stops",
    )


if __name__ == "__main__":
    check()
