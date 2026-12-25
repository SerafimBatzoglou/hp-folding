"""Generate the six exact-suffix certificates and verify them independently.

Run in HPCubic/Lean. No Lean theorem relies on the C++ search or Python.
The files in .lake are temporary inputs for further proof development.
"""

import argparse
from functools import lru_cache
from itertools import chain
import subprocess

from check_optimizer import HERE
from check_band_graph import offers
import check_notched_graph as rules

# num * price3 - 3 * den * (low * low_increase + high * high_increase)
BANDS = ((233, 10, 1, 1), (216, 1, 10, 9), (24, 1, 2, 1))
FLIP = {4: 6, 6: 4, 5: 7, 7: 5, 15: 17, 17: 15}
LETTERS = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 17, 18)


def search_input(band, first):
    a, b, l, h = BANDS[band]
    left, right = list(offers(band > 0, first)), list(offers(band > 0, not first))
    data = [a, b, h if first else l, l if first else h, len(left)]
    for (w, x), (v, y) in zip(left, right, strict=True):
        assert w == v
        data.extend([len(w), x, y, *(sum(1 << i for i in rules.allowed(s)) for s in w)])
    return " ".join(map(str, data)) + "\n"


def independent(band, high, rev):
    # Derive integer scores from the physical price and promotion rules
    # as in check_band_graph.final_tiles, without the searcher's table.
    out = []
    for w, u in rules.audit_rules("bridge"):
        if u == 9:
            size, m = 1, 3
        else:
            size = (2 * u + 34) // 35
            m = 7 * size - 2 * u // 5
        promoted = u in (9, 45, 80, 85, 100, 120, 150)
        promoted |= u == 50 and w != ("3", "0", "3", "*")
        promoted |= w in (("*", "*", "45"), ("1", "1", "1", "8"), ("1", "1", "8", "1"))
        price = 12 * size + ((band > 0) if high and promoted else -1 - (band > 0)) * m
        pattern = tuple(sum(1 << i for i in LETTERS if rules.matches(s, i)) for s in w)
        out.append((pattern[::-1] if rev else pattern, price))
    return tuple(out)


class Replay:
    def __init__(self, band, high, rev):
        self.rev = rev
        self.rules = independent(band, high, rev)
        self.keys = sorted({w[i:] for w, _ in self.rules for i in range(1, len(w))})
        self.index = {w: i for i, w in enumerate(self.keys)}
        self.block = lru_cache(maxsize=40000)(self.calculate)

    def calculate(self, marks, seq):
        # Tile the ENTIRE one- or two-letter block by an independent
        # forward recurrence. Also allow an unfinished match at its start.
        if self.rev:
            seq = tuple(FLIP.get(x, x) for x in seq)
        n = len(seq)
        best = [0] * (n + 1)
        due = {}
        for i in range(n):
            best[i + 1] = max(best[i], best[i + 1])
            prior = ((self.keys[k], h) for k, h in marks) if i == 0 else ()
            for w, value in chain(prior, ((w, best[i] + h) for w, h in self.rules)):
                if any(not (a >> x) & 1 for a, x in zip(w, seq[i:])):
                    continue
                if i + len(w) <= n:
                    best[i + len(w)] = max(best[i + len(w)], value)
                else:
                    k = self.index[w[n - i :]]
                    due[k] = max(due.get(k, 0), value)
        return best[n], {i: h - best[n] for i, h in due.items() if h > best[n]}


def node(line, tapes):
    it = iter(map(int, line.split()))
    flag, debt = next(it), next(it)
    state = []
    for t in tapes:
        size = next(it)
        marks = tuple((next(it), next(it)) for _ in range(size))
        assert 0 <= size <= len(t.keys) and len(dict(marks)) == size
        assert all(0 <= i < len(t.keys) and 0 < h <= 150 for i, h in marks)
        state.append(marks)
    assert next(it, None) is None
    return flag, debt, tuple(state)


def blocks(flag, pos):
    # Explicit crossing table indexed by length and two direct bits.
    table = ((2, 6, 4, 1), (3, 7, 5, 8), (13, 17, 15, 18))
    a, b = divmod(pos, 6)
    m, e = divmod(a, 2)
    n, f = divmod(b, 2)
    own = ((), (0,), (9,))
    left = own[m] + (table[n][2 * e + f],)
    right = (table[m][2 * (flag & 1) + e],) + own[n]
    cost = (3, 6, 8 if m and flag >= 2 else 6)[n]
    return left, right, f + 2 * bool(n), cost


def check(band, first, data):
    a, b, l, h = BANDS[band]
    weights = (h if first else l,) * 2 + (l if first else h,) * 2
    tapes = [Replay(band, first ^ (i // 2), i % 2) for i in range(4)]
    it = iter(data.splitlines())
    n = int(next(it))
    cert = [node(next(it), tapes) for _ in range(n)]
    for bit in (2, 3):
        assert any(f == bit and not any(m) for f, _, m in cert)
    assert all(0 <= f < 4 and 0 <= d <= 12 * a for f, d, _ in cert)
    restarts = adjustments = 0
    for flag, debt, marks in cert:
        edges = list(map(int, next(it).split()))
        assert len(edges) == 36
        for i, j in enumerate(edges):
            left, right, z, cost = blocks(flag, i)
            new = [
                t.block(m, u)
                for t, m, u in zip(tapes, marks, (left, left, right, right), strict=True)
            ]
            due = debt + a * cost - 3 * b * sum(w * g for w, (g, _) in zip(weights, new))
            if j == -1:
                restarts += 1
                assert due <= 0
                continue
            assert 0 <= j < n
            f, d, need = cert[j]
            assert z % 2 == f % 2 and z <= f
            gap = 0
            for w, (_, available), needed in zip(weights, new, need, strict=True):
                loss = max([0] + [v - available.get(k, 0) for k, v in needed])
                gap += 3 * b * w * loss
            assert due + gap <= d, (band, first, flag, i, due, gap, d)
            adjustments += int(gap > 0)
    assert next(it, None) is None
    for t in tapes:
        t.block.cache_clear()
    return n, 36 * n, restarts, adjustments


def run(replay):
    binary = HERE / ".lake" / "frontier"
    if not replay:
        subprocess.run(
            [
                "clang++",
                "-std=c++17",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Werror",
                str(HERE / "frontier.cpp"),
                "-o",
                str(binary),
            ],
            check=True,
        )
    seen = []
    for band in range(3):
        for first in range(2):
            path = HERE / ".lake" / f"frontier-{band}-{first}.txt"
            if not replay:
                r = subprocess.run(
                    [str(binary)],
                    input=search_input(band, first),
                    capture_output=True,
                    text=True,
                    check=True,
                )
                path.write_text(r.stdout)
            counts = check(band, first, path.read_text())
            seen.append(counts)
            print(band, first, *counts, flush=True)
    print("states, transitions, restarts, positive adjustments", *(sum(c) for c in zip(*seen)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the independent replay needs assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--replay", action="store_true")
    run(parser.parse_args().replay)
