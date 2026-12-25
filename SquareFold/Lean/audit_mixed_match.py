"""Cross-check the center specialization against the independent S83 move table."""

from collections import Counter
from pathlib import Path
from itertools import product
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from replay_swing import transition, stronger


def choices(flag, root):
    for turn in [True, False]:
        if root and not turn:
            continue
        for pair in [0, 1]:
            for e in [3] if turn else [2, 4]:
                if e == 2 and not pair and flag:
                    continue
                a = (3 if turn else 4,)
                b = (e, 2) if pair else (e,)
                yield a, b, (not pair or (e == 2 and flag)), turn


def closure(stats):
    keep = {}
    todo = [(None, False, False)]
    for row, bit, side in todo:
        if row is not None and row not in keep[bit, side]:
            continue
        for a, b, k, turn in choices(bit, row is None):
            for new in [True, False] if row is None else [side != turn]:
                z = transition(row, b, a) if new else transition(row, a, b)
                current = keep.setdefault((k, new), [])
                stats["replay steps"] += 1
                if any(stronger(z, u) for u in current):
                    continue
                keep[k, new] = [u for u in current if not stronger(u, z)] + [z]
                todo.append((z, k, new))
    for (bit, side), rows in [(k, v) for k, v in keep.items() if v]:
        stats["nondominated nodes"] += len(rows)
        for row in rows:
            assert max(row.values()) >= -1
            for a, b, k, turn in choices(bit, False):
                new = side != turn
                z = transition(row, b, a) if new else transition(row, a, b)
                assert any(stronger(z, u) for u in keep[k, new])
                stats["confirmed edges"] += 1


def endpoints(z, center, single):
    if center:
        return z, z
    return z - 1, z - 1 if single else z + 1


def gaps(stats):
    for i, s, j, t in product([True, False], repeat=4):
        for d in [2, 4, 6, 8]:
            old = endpoints(0, i, s)
            new = endpoints(d, j, t)
            dist = new[0] - old[1]
            if i != j:
                valid = dist >= 3
            elif i:
                valid = dist >= 4
            else:
                valid = dist >= 2 and (dist > 2 or not s)
            assert valid == (d >= 4 or (not i and s and j))
            stats["reference tests"] += 1


if __name__ == "__main__":
    assert __debug__
    stats = Counter()
    closure(stats)
    gaps(stats)
    print(stats)
