"""Check slot batches and chronological ranks against direct Python sorting."""
from collections import Counter
from itertools import product
from random import Random

from check_row_opt import fixed_rules, rows, run
from check_row_joins import stretch


def fields():
    recipes = {0: (0, 0, 0, 0, [])}
    for line in run("CheckRowEdits"):
        _, *s = line.split()
        k, a, b, d, pad, *deleted = map(int, s)
        recipes[k] = a, b, d, pad, deleted
    assert len(recipes) == 76
    return recipes


def inputs(cases, rng):
    text = "".join(" ".join(map(str, (l, h, *w)))+"\n" for l, h, w in cases)
    for (l, h, w), line in zip(cases, run("CheckRowOpt", text), strict=True):
        it = iter(map(int, line.split()))
        moves = [(a, b) for a, b, _ in zip(it, it, it, strict=True)]
        ts = [t for t in stretch(w, rng) if t % 2 == 0]
        assert len(ts) == len(w)+1
        yield (l, h, w, ts, moves)


def row(spec, parity, rev, recipes):
    l, h, w, ts, moves = spec
    events = []
    start = 0
    for owner, (size, tag) in enumerate(moves):
        anchor, gross, direct, pad, deleted = recipes[tag]
        for j in range(size):
            if j not in deleted:
                credit = gross*(j == anchor)+direct*(j == size-1)
                events.append((start+j, owner, 0, credit))
        start += size
        if pad and ts[start]-ts[start-1] > 2:
            events.append((start-1, owner, 1, 0))
    assert start == len(w)
    events.append((start, len(moves), 0, 0))
    out = []
    for rank, owner, dummy, bonus in events:
        tick = ts[rank]+2*dummy
        date = (ts[-1]-tick if rev else tick)+parity
        out.append((date, parity, rank, owner, dummy, bonus))
    return [l, h, rev, len(w), *w, *ts], out


def main():
    rng = Random(39500)
    recipes = fields()
    _, seeds = fixed_rules()
    cases = list(product(range(2), range(2), sorted(set(rows(seeds)))))
    data = list(inputs(cases, rng))
    others = data[:]
    rng.shuffle(others)
    requests, expected, counts = [], [], Counter()
    for i, (x, y) in enumerate(zip(data, others, strict=True)):
        a, p = row(x, 0, i % 2, recipes)
        b, q = row(y, 1, (i//2) % 2, recipes)
        requests.append(" ".join(map(str, a+b)))
        cal = sorted(p+q)
        assert len({e[0] for e in cal}) == len(cal)
        expected.append([n for j, e in enumerate(cal) for n in (j, *e)])
        counts["empty interval rows"] += (not x[2]) + (not y[2])
        counts["events"] += len(cal)
        counts["dummies"] += sum(e[-2] for e in cal)
        counts["positive bonuses"] += sum(e[-1] > 0 for e in cal)
    lines = run("CheckCalendar", "\n".join(requests)+"\n")
    for inp, line, result in zip(requests, lines, expected, strict=True):
        assert list(map(int, line.split())) == result, inp
    assert all(counts[k] > 0 for k in ("dummies", "empty interval rows", "positive bonuses"))
    print("calendars", len(lines), dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
