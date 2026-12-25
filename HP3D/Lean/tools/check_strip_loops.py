"""Replay the Lean loops with the independent predecessor convention."""
from itertools import product
from pathlib import Path
import re

from retained_checks import geometry
from lookahead import catalogue
from patterns import crossing


def cases(mask, n):
    assert 0 <= mask < 2**n
    for m in range(mask + 1):
        if m & ~mask == 0:
            yield tuple((m >> i) & 1 for i in range(n))


def replay():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    _, masks, score = geometry()
    source = (Path(__file__).resolve().parents[1] / "HP3D/StripLoop.lean").read_text()
    data = re.findall(r"rowOK ((?:\d+ ){5}\d+)", source)
    assert len(data) == 4
    for start, length, surplus in [(0, 22, 32), (2, 40, 1440)]:
        legs = [list(map(int, s.split())) for s in data[start : start + 2]]
        words = []
        payment = 0
        for k, (i, j, cross, n, mask, paid) in enumerate(legs):
            p, row = divmod(j, 723)
            assert i == legs[1 - k][1] and p + i // 723 == 1
            entries = score[p][row]
            assert entries[i % 723] >= 0
            prev = catalogue()[i % 723][3][1 - p]
            curr = catalogue()[row][3][p]
            assert crossing(prev, curr) == cross
            assert paid == n + 1 + entries[i % 723]
            payment += paid
            allowed = set(cases(mask, n))
            assert allowed <= masks[row]
            words.append([u + (b,) for u in allowed for b in (0, 1)])
        total = 0
        slack = 10**9
        for a, b, x in product(*words, (0, 1)):
            v = a + b
            assert len(v) == length
            changes = sum(i > j for i, j in zip(v, v[1:] + (x,)))
            for base, gap, fall in ((944, 338, 145), (920, 275, 112)):
                slack = min(slack, 200 * payment - base * len(v) + gap * sum(v) + fall * changes)
                total += 1
        assert slack == surplus
        print(length, "flags", payment, "payment", total, "checks", slack, "minimum slack")


if __name__ == "__main__":
    replay()
