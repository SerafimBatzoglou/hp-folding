"""Propose small schedule certificates for S105/106. Run in SquareFold/Lean.

All data in ReplayPlain and ReplayMarked are untrusted until kernel checked.
Use the supplementary replay for search, then attach explicit witnesses
to every retained promise for each input of each state.
"""

from pathlib import Path
from collections import Counter
import sys
from itertools import product
from functools import lru_cache

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import replay_inserts as plain, replay_marked_inserts as marked
from replay_bilateral import FLIP
from replay_swing import routes
from replay_coupled_marks import horizontal


def requests(m, mode):
    root = mode == 3
    change = mode in (1, 2)
    allowed = [(4,), (4, 2)] + ([(2, 2)] if mode == 0 else [])
    for a, b in product(allowed, repeat=2):
        yield 0, (a, b, change, 2 + len(a) * len(b))
    if m and mode == 0:
        units = [(-4,), (-4, 2), (-2, 2), (4, -2), (2, -2)]
        for x, y in product(units, repeat=2):
            if (4, -2) in (x, y) and ((-2, 2) in (x, y) or (-4, 2) in (x, y)):
                continue
            yield 0, (x, y, False, 3 + len(x) * len(y) + int(x[0] == -4 or y[0] == -4))
        for x in [(4, 2), (2, 2)]:
            yield 0, (x, (-4, 2), False, 7)
            yield 0, ((-4, 2), x, False, 7)
        for x, y in product([(-4, -2), (-2, -2)], repeat=2):
            yield 0, (x, y, False, 8)
    if change:
        for x, y in product((2, 4), repeat=2):
            yield 2, ((x,), (y,), False, 2)
    else:
        yield (1 if root else 2), ((4,), (4,), True, 3 if m else 4)
    if m and mode == 0:
        for a, b in product([2, 4, -2, -4], repeat=2):
            yield 4, ((a,), (b,), False, 3 + int(a == -4 or b == -4 or a == b == -2))


def dominated(k):
    x, y, f = k
    return [(x, y, i) for i in range(4) if i != f and i & f == i] if f < 4 else []


@lru_cache(None)
def moves(m, k, x, y, change):
    """Start at zero and subtract 12 to defer clipping in the replay.
    Gains above 13 are conservatively reduced to 13 by the replay.
    """
    out = (marked if m else plain).after(
        None if k == None else {k: 0}, x, y, change, 12
    )
    return tuple((kk, g + 12) for kk, g in out.items())


def step(m, row, feed, floor, cap, length):
    x, y, change, cost = feed
    out = {}
    for k, v in row.items():
        for kk, g in moves(m, k, x, y, change):
            w = v - cost + g
            if (
                w < floor
                or w <= out.get(kk, -100)
                or len(kk[0]) > length
                or len(kk[1]) > length
            ):
                continue
            out[kk] = min(cap, w)
    keep = set(out)
    for k, v in out.items():
        for kk in dominated(k):
            if out.get(kk, -100) <= v:
                keep.discard(kk)
    return {k: out[k] for k in sorted(keep)}


def covers(s, t):
    return all(
        max(
            (
                s.get((x, y, i), -100)
                for i in (range(f, 4) if f < 4 else [f])
                if i & f == f
            ),
            default=-100,
        )
        >= v
        for (x, y, f), v in t.items()
    )


def bank(m, floor, cap, length):
    queue = [(3, {None: 0})]
    family = [[], [], [], [queue[0][1]]]
    for mode, s in queue:
        if s not in family[mode]:
            continue
        for i, feed in requests(m, mode):
            t = step(m, s, feed, floor, cap, length)
            if max(t.values(), default=-99) < (-2 if not m and i == 1 else -1):
                return "fail", len(queue), mode, i, feed
            if i == 4:
                continue
            if any(covers(t, k) for k in family[i]):
                continue
            family[i] = [k for k in family[i] if not covers(k, t)] + [t]
            queue.append((i, t))
    return [(i, t) for i in [3, 0, 1, 2] for t in family[i]]


def verify(m, rows):
    for mode, row in rows:
        if mode != 3:
            assert max(row.values()) >= (-2 if mode == 1 and not m else -1)
        for i, feed in requests(m, mode):
            out = step(m, row, feed, -4, 0, 2)
            if i == 4:
                assert max(out.values()) >= -1
            else:
                assert any(im == i and covers(out, t) for im, t in rows)


def trim(m, rows):
    """Delete a single record only when every feed still has a target.
    A bit represents a promise on a specific shape at a specific balance.
    A successor covers a target precisely when it contains all its bits.
    """
    keys = {}

    def bit(k, v):
        return 1 << keys.setdefault((k, v), len(keys))

    def mask(row):
        return sum(bit(k, v) for k, v in row.items())

    def coverbits(out, terminal):
        bits = 0
        for k, v in out.items():
            if terminal and v >= -1:
                return 1
            for kk in [k] + dominated(k):
                for w in range(-4, v + 1):
                    bits |= bit(kk, w)
        return 0 if terminal else bits

    def update():
        options = [[], [], [], [], [1]]
        for i, row in rows:
            options[i].append(mask(row))
        return options

    while True:
        old = len(rows), sum(len(t) for i, t in rows)
        options = update()
        print("begin", m, old, flush=True)
        for mode, row in rows:
            if mode == 3:
                continue
            gates = []
            for i, feed in requests(m, mode):
                get = {
                    k: coverbits(step(m, {k: v}, feed, -4, 0, 2), i == 4)
                    for k, v in row.items()
                }
                allbits = 0
                for bits in get.values():
                    allbits |= bits
                goals = [b for b in options[i] if b & allbits == b]
                assert goals
                gates.append((get, goals))
            for k in sorted(row, key=lambda k: (row[k], k)):
                if len(row) == 1:
                    break
                if max(v for l, v in row.items() if l != k) < (
                    -2 if mode == 1 and not m else -1
                ):
                    continue
                for get, goals in gates:
                    bits = 0
                    for l in row:
                        if l != k:
                            bits |= get[l]
                    if not any(bits & goal == goal for goal in goals):
                        break
                else:
                    del row[k]
        out = []
        for i, (mode, row) in enumerate(rows):
            if mode == 3 or all(
                j == i
                or jm != mode
                or not covers(row, other)
                or (j > i and covers(other, row))
                for j, (jm, other) in enumerate(rows)
            ):
                out.append((mode, row))
        rows = out
        if old == (len(rows), sum(len(t) for i, t in rows)):
            break
    verify(m, rows)
    print(
        "done",
        m,
        len(rows),
        sum(len(t) for i, t in rows),
        Counter(i for i, t in rows),
        flush=True,
    )
    return rows


@lru_cache(None)
def choices(m, a, b, f):
    result = {}

    def emit(i, j, t, side, options):
        for idx, (g, v) in enumerate(options):
            out = a[i:], b[j:], FLIP[g] if side else g
            w = (i - 1) + 4 * (j - 1) + 16 * t + 128 * side + 256 * idx
            assert i <= 4 and j <= 4 and t <= 4 and w < 4095
            result[out] = max(result.get(out, (-1, 0)), (v, -w - 1))

    for i in range(1, len(a) + 1):
        for j in range(1, len(b) + 1):
            x, y = a[:i], b[:j]
            if m and f < 4 and not a[0] % 2:
                emit(i, j, 0, 0, horizontal(x, y, f))
            for side, u, v, h in [(0, x, y, f), (1, y, x, FLIP[f])]:
                for t in range(1, len(v) + 1):
                    d, e, r = (sum(map(abs, k)) for k in (u, v[:t], v[t:]))
                    emit(i, j, t, side, routes(h, d, e, r))
    return tuple((k, v, -w) for k, (v, w) in result.items())


def paths(m, row, feed):
    """Keep a best route per record. Low four bits select the predecessor,
    the next three the opening, and each subsequent 12-bit field a move.
    """
    x, y, change, cost = feed
    seen = {}

    def visit(k, balance, w, depth):
        if seen.get(k, (-100, 0)) >= (balance, -w):
            return
        seen[k] = balance, -w
        for nxt, g, digit in choices(m, *k):
            assert depth < 4
            visit(nxt, balance + g, w + (digit << (7 + 12 * depth)), depth + 1)

    for idx, (k, v) in enumerate(row.items()):
        assert idx < 16
        if k is None:
            visit((x[1:], y[1:], 3), 2 - cost, idx, 0)
            if len(x) == 2:
                for f in (1, 7):
                    visit(((), y[1:], f), 4 - cost, idx + 16 * f, 0)
            if len(y) == 2:
                for f in (2, 6):
                    visit((x[1:], (), f), 4 - cost, idx + 16 * f, 0)
        else:
            a, b, f = k
            if change:
                if (a and a[0] % 2) or (b and b[0] % 2):
                    continue
                c, d = (5 if a else 3,) + x[1:], (5 if b else 3,) + y[1:]
            else:
                c, d = a + x, b + y
            visit((c, d, f), v - cost, idx, 0)
    return seen


def ticket(m, row, mode, feed, rows):
    seen = paths(m, row, feed)
    if mode == 4:
        return min(-w for v, w in seen.values() if v >= -1), []
    best = {}
    for k, (v, w) in seen.items():
        for out in [k] + dominated(k):
            best[out] = max(best.get(out, (-100, 0)), (v, w))
    opts = []
    for j, (kind, t) in enumerate(rows):
        if mode != kind or not all(
            best.get(k, (-100, 0))[0] >= v for k, v in t.items()
        ):
            continue
        path = [-best[k][1] for k in t]
        opts.append((len(path), sum(w.bit_length() for w in path), j, path))
    _, _, j, path = min(opts)
    return j, path


def record(k, v):
    if k is None:
        return "start"
    x, y, f = k
    return f"⟨{list(x)}, {list(y)}, {f}, {v}⟩"


def generate(m):
    rows = trim(m, bank(m, -4, 0, 2))
    name = "Marked" if m else "Plain"
    value = "true" if m else "false"
    nodes = []
    tests = []
    total = count = term = 0
    for mode, row in rows:
        records = ", ".join(record(k, v) for k, v in row.items())
        nodes.append(f"  ⟨{mode},[{records}]⟩")
        inputs = []
        for i, f in requests(m, mode):
            j, path = ticket(m, row, i, f, rows)
            inputs.append(f"({j},{path})")
            total += len(path) + int(i == 4)
            count += i != 4
            term += i == 4
        tests.append("  [" + ",\n   ".join(inputs) + "]")
    print(name, len(rows), "states", count, "feeds", term, "tails", total, "paths")
    body = (
        f"""module

public import SquareFold.ReplayCheck

/-! Generated by generate_replay.py. Every transition and all {total}
witness paths are subject to kernel reduction. -/
@[expose] public section
namespace SquareFold.Replay.{name}

def nodes : List Node := [
"""
        + ",\n".join(nodes)
        + """]

def tickets : List (List Ticket) := [
"""
        + ",\n".join(tests)
        + f"""]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem checked : valid {value} nodes tickets = true := by decide +kernel

theorem closed : Closed {value} := sound checked

end SquareFold.Replay.{name}
"""
    )
    Path(f"SquareFold/Replay{name}.lean").write_text(body)


if __name__ == "__main__":
    assert __debug__
    for mode in (0, 1):
        generate(mode)
