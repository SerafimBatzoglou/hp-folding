"""Remove unused pending offers. First run check_frontier.py.
The result is checked from scratch by the independent block recurrence.
"""

from functools import lru_cache
from collections import deque
from check_frontier import Replay, blocks, FLIP, BANDS, HERE, node, check


class Tape(Replay):
    def __init__(self, band, high, rev):
        super().__init__(band, high, rev)
        self.src = {}
        self.advance = lru_cache(maxsize=120000)(self.send)

    def fresh(self, x):
        if x not in self.src:
            vals = {}
            for w, v in self.rules:
                if (w[0] >> x) & 1:
                    k = self.index[w[1:]] if len(w) > 1 else -1
                    vals[k] = max(vals.get(k, 0), v)
            self.src[x] = vals
        return self.src[x]

    def send(self, marks, x):
        if self.rev:
            x = FLIP.get(x, x)
        raw = self.fresh(x).copy()
        who = {}
        for i, v in marks:
            w = self.keys[i]
            if (w[0] >> x) & 1:
                k = self.index[w[1:]] if len(w) > 1 else -1
                if v > raw.get(k, 0):
                    raw[k] = v
                    who[k] = i
        inc = raw.get(-1, 0)
        after = tuple((k, v - inc) for k, v in raw.items() if v > inc)
        return after, (inc, who, self.src[x])


def partial(k, v, step):
    # Back-propagate a suffix demand. A fresh match needs no input.
    # Index -1 requests the completed score on this letter.
    g, who, fresh = step
    if v + g > fresh.get(k, 0):
        return who[k], v + g
    return None


def prune(group, first):
    f = HERE / ".lake" / f"frontier-{group}-{first}.txt"
    it = iter(f.read_text().splitlines())
    n = int(next(it))
    tapes = [Tape(group, first ^ (i // 2), i % 2) for i in range(4)]
    nodes = [node(next(it), tapes) for _ in range(n)]
    edges = [list(map(int, next(it).split())) for _ in range(n)]
    a, b, l, h = BANDS[group]
    weights = [3 * b * j for j in ((h if first else l,) * 2 + (l if first else h,) * 2)]
    total = sum(len(m) for _, _, x in nodes for m in x)
    low = [tuple({} for _ in range(4)) for _ in nodes]
    deps = [[] for _ in nodes]
    # Pin each completion increment and the maximal deficit of each edge.
    for i, (flag, debt, marks) in enumerate(nodes):
        for pos, j in enumerate(edges[i]):
            left, right, z, cost = blocks(flag, pos)
            s = debt + a * cost - (0 if j < 0 else nodes[j][1])
            for d, (t, m, w) in enumerate(zip(tapes, marks, (left, left, right, right))):
                mid, init = t.advance(m, w[0])
                out, final = t.advance(mid, w[1]) if len(w) > 1 else (mid, None)
                dst = dict(out)
                keep = nodes[j][2][d] if j >= 0 else ()
                gap = max([0] + [v - dst.get(k, 0) for k, v in keep])
                s -= weights[d] * (init[0] + (final[0] if final else 0) - gap)
                needs = low[i][d]
                q = partial(-1, 0, init)
                if q:
                    needs[q[0]] = max(needs.get(q[0], 0), q[1])
                if final:
                    x = partial(-1, 0, final)
                    if x:
                        q = partial(*x, init)
                        if q:
                            needs[q[0]] = max(needs.get(q[0], 0), q[1])
                if j >= 0:
                    deps[j].append((d, gap, init, final, needs, i))
            assert s <= 0

    def count():
        return sum(len(m) for y in low for m in y)

    initial = count()
    # Close the remaining needs under all incoming transitions.
    q = deque(range(n))
    seen = set(q)
    while q:
        j = q.popleft()
        seen.remove(j)
        for d, gap, init, final, needs, i in deps[j]:
            for k, v in list(low[j][d].items()):
                if v <= gap:
                    continue
                step = partial(k, v - gap, final) if final else (k, v - gap)
                if not step:
                    continue
                step = partial(*step, init)
                if not step:
                    continue
                idx, u = step
                if needs.get(idx, 0) < u:
                    needs[idx] = u
                    if i not in seen:
                        q.append(i)
                        seen.add(i)
    for i, (_, _, x) in enumerate(nodes):
        for orig, m in zip(x, low[i]):
            assert all(dict(orig)[k] >= v for k, v in m.items())
    for t in tapes:
        t.advance.cache_clear()

    out = [str(n)]
    for i, (flag, debt, _) in enumerate(nodes):
        terms = [flag, debt]
        for m in low[i]:
            terms.append(len(m))
            for k, v in sorted(m.items()):
                terms.extend([k, v])
        out.append(" ".join(map(str, terms)))
    out.extend(" ".join(map(str, row)) for row in edges)
    text = "\n".join(out) + "\n"
    values = check(group, first, text)
    f.with_name("sparse-" + f.name).write_text(text)
    print(group, first, total, initial, count(), values, flush=True)
    return total, count(), values


def attack():
    # A false debt ceiling, a lost start bit, a false restart and
    # destruction of carried offers must all be rejected.
    path = HERE / ".lake" / "sparse-frontier-2-0.txt"
    original = path.read_text().splitlines()
    n = int(original[0])
    check(2, 0, "\n".join(original))
    for fault in ("ceiling", "root", "restart", "pending"):
        data = original.copy()
        if fault == "ceiling":
            row = data[1].split()
            row[1] = str(12 * 24 + 1)
            data[1] = " ".join(row)
        if fault == "root":
            for i in range(1, n + 1):
                if data[i].startswith("2 ") and len(data[i].split()) == 6:
                    data[i] = "3" + data[i][1:]
        if fault == "restart":
            for i in range(n + 1, 2 * n + 1):
                row = data[i].split()
                if any(x != "-1" for x in row):
                    data[i] = " ".join(["-1"] * 36)
                    break
        if fault == "pending":
            for i in range(1, n + 1):
                data[i] = " ".join(data[i].split()[:2] + ["0"] * 4)
        try:
            check(2, 0, "\n".join(data))
        except AssertionError:
            print(f"rejected {fault}")
        else:
            raise AssertionError(f"accepted {fault}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("the independent replay needs assertions")
    records = [prune(g, h) for g in range(3) for h in range(2)]
    print("original and sparse sizes", sum(r[0] for r in records), sum(r[1] for r in records))
    print(
        "states, transitions, restarts, positive adjustments",
        *(sum(c) for c in zip(*(r[2] for r in records))),
    )
    attack()
