"""A deterministic lower bound from the frequencies of pairs of gaps."""

from collections import Counter
from functools import lru_cache
from typing import NamedTuple
from ledger import balanced, mark, transitions


@lru_cache(None)
def reward(a, b, c, d):
    # The first arm reads a,b while the second reads c,d.
    return max(
        x + y
        for g, x, _ in transitions(a, c, 3)
        for f, y, _ in transitions(b, d, g)
        if f == 3
    )


class Rotation(NamedTuple):
    m: int
    product: int
    omitted: int
    ends: int
    covalent: int

    @property
    def total(self):
        return (
            2 * self.m * self.m
            + self.product
            - self.omitted
            + self.ends
            - 2 * self.covalent
        )

    @property
    def bound(self):
        return (self.total + 4 * self.m - 1) // (4 * self.m) if self.m else 0


def summary(word, seq=None):
    if seq is None:
        seq = balanced(word)
    m = len(seq) // 2
    if not m:
        return Rotation(0, 0, 0, 0, 0)
    check = set(seq)
    h = sum(i + 1 in check for i in seq)
    if m == 1:
        return Rotation(1, 0, 0, 0, h)
    circle = word + "P" * (2 + len(word) % 2)
    x = [i for i in seq if i % 2 == 0]
    y = [i for i in seq if i % 2 == 1]
    assert len(x) == len(y) == m
    a = [mark(circle, i, x[(k + 1) % m], 1) for k, i in enumerate(x)]
    b = [mark(circle, j, y[k - 1], -1) for k, j in enumerate(y)]
    left = Counter(zip(a, a[1:] + a[:1]))
    right = Counter(zip(b, b[-1:] + b[:-1]))
    z = sum(
        r * s * reward(i, j, k, l)
        for (i, j), r in left.items()
        for (k, l), s in right.items()
    )
    I = [0]
    for v in seq + seq:
        I.append(I[-1] + int(v % 2 == 0))
    omitted = ends = 0
    for t in range(2 * m):
        q = I[t + m] - I[t]

        def pair(offset):
            return a[(I[t] + offset) % m], b[(t - I[t] - 1 - offset) % m]

        for j in range(max(0, q - 2), q):
            s, u = pair(j)
            v, w = pair(j + 1)
            omitted += reward(s, v, u, w)
        if q >= 2:
            ends += max(v for f, v, _ in transitions(*pair(0), 3) if f == 3)
            ends += max(v for f, v, _ in transitions(*pair(q - 2), 3))
    return Rotation(m, z, omitted, ends, h)
