"""Check the emitted Lean tree independently with the original SIX
predecessor scores. This test needs no optimizer or NumPy.
"""

from ast import literal_eval
from pathlib import Path
import re

from window_checks import catalogue

ROOT = Path(__file__).resolve().parents[1] / "HP3D"
if not __debug__:
    raise RuntimeError("Enable assertions")


def replay(source):
    rows = iter(source.splitlines())
    assert int(next(rows)) == 113
    lengths = []
    allowed = []
    for _ in range(113):
        k, size, *masks = map(int, next(rows).split())
        assert len(masks) == size
        lengths.append(k)
        allowed.append(set(masks))
    costs = [[list(map(int, next(rows).split())) for j in range(113)] for p in range(2)]
    data = int(
        re.search("0x[0-9a-f]+", (ROOT / "StripSixData.lean").read_text())[0], 16
    )
    assert data.bit_length() <= 46 * 380
    text = (ROOT / "StripSixProof.lean").read_text()
    tokens = iter(re.finditer(r"\.split|\.leaf (\[\(.*?\)\])", text))
    counts = []
    used = set()
    oriented = set()

    def visit(v):
        node = next(tokens)
        if not node[1]:
            assert len(v) < 40
            visit(v + "0")
            visit(v + "1")
            return
        paths = literal_eval(node[1])
        assert v and sorted(b for b, _ in paths) == list(range(6))
        score = 0
        moves = 0
        for a, (b, ids) in enumerate(paths):
            pos = a % 3
            phase = a // 3
            prev = 0
            paid = actual = 0
            for i in ids:
                assert 0 <= i < 380
                used.add(i)
                moves += 1
                d = data >> (46 * i)
                num = d % 1024
                oriented.add(num)
                p, j = divmod(num, 723)
                assert p == phase
                k = lengths[j]
                assert k == 1 + (d >> 10) % 16 and pos + k <= len(v) + 2
                prefix = ("111" + v)[pos : pos + k - 1]
                bits = int(prefix[::-1], 2)
                mask = (d >> 14) % 8192
                assert bits & mask == bits
                y = mask
                while True:
                    assert y in allowed[j]
                    if not y:
                        break
                    y = (y - 1) & mask
                value = costs[p][j][prev]
                assert value >= 0
                actual += value + k
                paid += (d >> 29) % 128
                score += 3 * value - 8 * k
                pos += k
                prev = j
                phase ^= 1
            assert phase == b // 3 and pos == len(v) + b % 3
            assert actual == paid
        runs = v.split("1")
        z = len(runs.pop())
        cost = 288 * z + sum(
            max(0, 288 * len(s) - 1184, 275 * len(s) - 1080) for s in runs
        )
        assert 160 * score >= 6 * cost
        counts.append((len(v), moves, 160 * score - 6 * cost))

    visit("")
    assert next(tokens, None) is None and used == set(range(380))
    assert len(counts) == 827 and len(oriented) == 51
    assert sum(2 ** (40 - d) for d, _, _ in counts) == 2**40
    assert sum(n for _, n, _ in counts) == 16418
    print(
        len(counts),
        "leaves, 16418 moves, maximum depth",
        max(d for d, _, _ in counts),
        "tight stops",
        sum(e == 0 for _, _, e in counts),
    )


if __name__ == "__main__":
    replay(catalogue())
