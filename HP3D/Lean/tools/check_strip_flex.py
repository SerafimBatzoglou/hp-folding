"""Independently compare the serialized three-level menu to geometry and crossing.menu."""

from collections import Counter
from pathlib import Path
import re

import crossing
from check_strip_rows import across, masks, meter
from joint_prefix import EXTENDED
from strip_rows import make, witness

SOURCE = Path(__file__).resolve().parents[1] / "HP3D" / "StripFlexTriples.lean"


def verify(rows, src):
    claims = re.findall(
        r"⟨(true|false),(\d+),(\d+),(\d+),⟨(\d+),(\d+),(\d+),0,0x([a-f0-9]+),0⟩⟩", src)
    assert len(claims) == 44
    choices = {}
    links = Counter()
    count = 0
    for pos, (flag, a, b, u, k, n, m, bits) in enumerate(claims):
        a, b, u, k, n, m = map(int, (a, b, u, k, n, m))
        assert k == 1446 + pos
        p = int(flag == "true")
        first = rows[723*p + EXTENDED[a]]
        last = rows[723*p + EXTENDED[b]]
        panel, length, _, tags = rows[k]
        assert n == length and m == meter(panel) - n - 1
        assert m == meter(first[0]) - first[1] - 1 + u
        assert first[0][0] == panel[0] and last[0][1] == panel[1]
        actual = masks(tags, n)
        assert int(bits, 16) == sum(1 << int(f"{i:0{n}b}"[::-1], 2) for i in actual)
        count += len(actual)
        for word in actual:
            key = (n+1, word, p, EXTENDED[a], EXTENDED[b])
            choices[key] = max(u, choices.get(key, -1))
        for j in [723*(1-p) + r for r in EXTENDED] + list(range(1446, 1490)):
            other = rows[j][0]
            assert across(panel, other) >= across(last[0], other)
            assert across(other, panel) >= across(other, first[0])
            links[p] += 2
    expected = {(n, w, p, a, path[-1]): pay - w.bit_count()
                for (n, w), q in crossing.menu().items() for p, a, path, pay in q}
    assert choices == expected
    return count, len(expected), sum(links.values())


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    s = SOURCE.read_text()
    data = make(list(witness()))
    print("masks, distinct moves, interfaces", verify(data, s), flush=True)
    for old, new in [("0,2,21,", "0,2,22,"), ("0,2,21,", "0,3,21,"),
                     ("1446,10,29,0,0xf", "1446,10,29,0,0xe")]:
        assert old in s
        try:
            verify(data, s.replace(old, new, 1))
        except AssertionError:
            continue
        raise AssertionError("mutation accepted")
    print("three corruptions rejected")
