"""Inductive verifier of the three weighted drawing guarantees with short X pairs."""

from functools import lru_cache
from hook_pairs import extended, options

START = 5
ROOT = ((START, (), (), 0),)


@lru_cache(None)
def steps(f, d, e, r, inside=False, flank=False):
    if inside:
        return tuple((g, pay) for g, kind, pay in extended(
            "O" if f == START else f, d, e, r, 3 if d == 6 else 0, 3 if e >= 16 else 0) if not (r and isinstance(kind,int)))

    return tuple((g, pay) for g, kind, pay in options(
        "O" if f == START else f, d, e, r, hook=3 if d == 6 else 0) if flank or not (r and isinstance(kind,int)))


def reduce(table, flank=False):
    rows = []
    for (f, xs, ys), v in table.items():
        if len(xs) > 1 or len(ys) > (2 if flank else 1 + len(xs)) or v < -2 - 4 * len(xs):
            continue
        if f < 3 and any(table.get((b, xs, ys), -100) >= v
                         for b in range(f + 1, 4) if b & f == f):
            continue
        rows.append((f, xs, ys, min(v, 2 + v % 2)))
    return tuple(sorted(rows))


@lru_cache(None)
def boundary(rows, flank=False):
    out = {}
    for f, xs, ys, v in rows:
        if not xs and len(ys) <= 1 + flank:
            out[f, (), ()] = max(out.get((f, (), ()), -100), v)
    return reduce(out)


@lru_cache(maxsize=40000)
def advance(rows, d, y, letter, inside=False, flank=False):
    # L or S starts a new Y cluster. T continues one. A star
    # feeds the first L but skips feeding the corresponding X.
    pair = letter in "ST"
    x = () if letter == "*" else (d,)
    gap = 2 if letter == "T" else y
    ys = (gap, 2) if pair else (gap,)
    price = 1 if letter == "*" else 3 + pair
    table = {(f, i + x, j + ys): v - price for f, i, j, v in rows}
    if x:
        for size in (2, 1):
            for (f, i, j), v in list(table.items()):
                if len(i) != size:
                    continue
                for k in range(1, min(len(j), 3) + 1):
                    for a in range(1, min(k, 2) + 1):
                        e, r = sum(j[:a]), sum(j[a:k])
                        for g, pay in steps(f, i[0], e, r, inside, flank):
                            key = g, i[1:], j[k:]
                            table[key] = max(table.get(key, -100), v + 2 * pay)
    return reduce(table, flank)


def induction(spare):
    # prev is the last symbol for X, zero before any center.
    # Ordinary tag 1 means at least two blocks. For the spare case,
    # 0,1,2 mean zero, odd, positive even L count respectively.
    root = ROOT, 0, 0
    todo, seen = [root], {root}
    edges = tested = 0
    for rows, prev, tag in todo:
        if not prev:
            gaps = (5,)
        else:
            gaps = (6,) if prev == 2 else (2, 4, 6) if prev >= 5 else (4, 6)
            if not spare:
                gaps += (3, 5)
        if spare and not tag:
            gaps += (0,)
        for d in gaps:
            opening = not prev and not tag
            change = bool(prev and d % 2)
            odd = opening or change
            for letter in ("*" if d == 0 else "LS" if odd else "LST"):
                if spare and not tag and letter == "L":
                    continue
                y = (5 if prev == 2 else 3) if odd else 4
                nxt = advance(boundary(rows) if change else rows, d, y, letter)
                if spare:
                    t = 1 if not d else 3 - tag if letter == "L" else tag
                else:
                    t = int(tag or change)
                if not spare or t == 2:
                    tested += 1
                    assert any(v >= (0 if t else -1) for _, _, _, v in boundary(nxt))
                # The 5 and 6 symbols allow exactly the same future X gaps.
                q = nxt, min(5, d or prev), t
                edges += 1
                if q not in seen:
                    seen.add(q)
                    todo.append(q)
    print("spare", spare, "states", len(todo), "edges", edges, "checks", tested)
    advance.cache_clear()
    boundary.cache_clear()


if __name__ == "__main__":
    induction(False)
    induction(True)
