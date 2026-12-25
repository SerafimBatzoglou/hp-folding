"""S72. A parallel pair of two-step advances contributes three half-units."""

from functools import lru_cache
from hook_pairs import options

OPEN = 5


@lru_cache(None)
def steps(f, d, e, r):
    return tuple((out, 2*gain) for out, _, gain in options(
        "O" if f == OPEN else f, d, e, r, hook=3 if d == 6 else 0, side=True))


def put(table, key, score):
    if table.get(key, -100) < score:
        table[key] = score


def wrap(table):
    rows = []
    for (f, x, y), v in table.items():
        if len(y) > 2 or len(x) > 1 or v < -4-4*len(x):
            continue
        if f < 3 and any(table.get((b, x, y), -100) >= v
                         for b in range(f+1, 4) if b & f == f):
            continue
        rows.append((f, x, y, min(v, 2+v%2)))
    return tuple(sorted(rows))


@lru_cache(None)
def change(rows):
    start = {}
    saved = None
    for f, x, y, v in rows:
        if x:
            continue
        # A pending Y adds at least two to the advance to the new X.
        # Future moves of a pending X may use this lower bound too.
        put(start, (f, (5 if y else 3,), ()), v)
        if f == 3 and y:
            saved = v if saved is None else max(v, saved)
    return wrap(start), saved


@lru_cache(maxsize=24000)
def feed(rows, d, t, saved, refund):
    # d=0 starts a new block with an X gap already supplied by change.
    paired = int(t in "ST")
    ygap = 3 if not d else 2 if t in "TZ" else 4
    newy = (ygap, 2) if paired else (ygap,)
    newx = (d,) if d else ()
    table = {(f, x+newx, y+newy): v-3-paired+refund for f, x, y, v in rows}
    for size in (2, 1):
        for (f, x, y), v in list(table.items()):
            if len(x) != size:
                continue
            for k in range(1, len(y)+1):
                for a in range(1, k+1):
                    for out, gain in steps(f, x[0], sum(y[:a]), sum(y[a:k])):
                        put(table, (out, x[1:], y[k:]), v+gain)
    if saved is not None and d == 2 and t in "LS":
        # Consume both X's, first two Y's, gain three. An S leaves its mate.
        put(table, (3, (), (2,) if paired else ()), saved-paired)
    return wrap(table)


def induction():
    opening = ((OPEN, (3,), (), 0),)
    root = (), False, None
    todo = [root]
    seen = {root}
    edges = turns = refunds = 0
    for rows, close, saved in todo:
        for d in ((0,) if not rows else (0, 2, 4, 6)):
            if not rows:
                start, gain = opening, None
            elif d == 0:
                start, gain = change(rows)
            else:
                start, gain = rows, None
            for t in "LS" if d == 0 else "LSTZ" if d == 2 else "LST":
                refund = close and d in (2, 4) and t != "Z"
                refunds += refund
                out = feed(start, d, t, saved, refund)
                assert any(not x and v >= -1 for f, x, y, v in out)
                key = out, (close if t == "Z" else d == 2), gain if t == "L" else None
                edges += 1
                turns += saved is not None and d == 2 and t in "LS"
                if key not in seen:
                    todo.append(key)
                    seen.add(key)
    print(len(todo), "states", edges, "edges", turns, "two-center prospects", refunds, "refunds")


if __name__ == "__main__":
    induction()
