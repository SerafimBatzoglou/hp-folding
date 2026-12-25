"""Check the sublist implications and both numeric masks on all short words."""

from itertools import product
from collections import Counter
from audit_lane_keys import sub, bits


def audit(s, total):
    a = s.count("0")
    b = len(s) - a
    total["words"] += 1
    rises = [
        (j, r) for j in range(b + 1) for r in range(a + 1) if sub("1" * j + "0" * r, s)
    ]
    falls = [
        (l, i) for l in range(a + 1) for i in range(b + 1) if sub("0" * l + "1" * i, s)
    ]
    for l in range(1, a + 1):
        for i in range(1, b + 1):
            if (l, i) not in falls:
                assert (b + 1 - i, a + 1 - l) in rises
                total["forced"] += 1
    for (j, r), (l, i) in product(rises, falls):
        if r + l > a:
            z = r + l - a
            pattern = "1" * j + "0" * z + "1" * i
            assert sub(pattern, s)
            code = (1 << (1 + j)) - 1 | (((1 << i) - 1) << (1 + j + z))
            assert bits(code, 1 + len(pattern)) == "1" + pattern
            total["zero middle"] += 1
        if i + j > b:
            z = i + j - b
            pattern = "0" * l + "1" * z + "0" * r
            assert sub(pattern, s)
            code = 1 | (((1 << z) - 1) << (1 + l))
            assert bits(code, 1 + len(pattern)) == "1" + pattern
            total["one middle"] += 1


if __name__ == "__main__":
    assert __debug__
    total = Counter()
    for k in range(11):
        for s in product("01", repeat=k):
            audit("".join(s), total)
    print(dict(total))
