"""Exact matching inequalities coupled to HH streaks. See STREAK_PROFILE.md."""
from pathlib import Path

import triple_profile


def forms():
    rows = (Path(__file__).with_name('streak_forms.txt')).read_text().splitlines()
    return [tuple(map(int, s.split())) for s in rows]


def edges():
    """Extend the two-arrow graph by completed and pending zero-run types."""
    for (a, k), (b, j), charge in triple_profile.graph()[1]:
        for prev in (1, 2):
            for n in ([0] if k else [1, 2]):
                src = (a, k, prev, n)
                dst = (b, j, n if j and n else prev, 0 if j else min(n+1, 2))
                y = int(n == 1 and j > 0)
                yield src, dst, charge+(y, y*int(prev == 2))


def certify(rows):
    arcs = list(edges())
    states = {i for i, _, _ in arcs} | {j for _, j, _ in arcs}
    spans = []
    for row in rows:
        if len(row) != 12:
            raise ValueError(row)
        costs = [(i, j, sum(x*y for x, y in zip(row, w, strict=True))) for i, j, w in arcs]
        price = dict.fromkeys(states, 0)
        for _ in range(len(states)):
            changed = False
            for i, j, w in costs:
                if price[j] > price[i]+w:
                    price[j] = price[i]+w
                    changed = True
            if not changed:
                break
        if any(w+price[i] < price[j] for i, j, w in costs):
            raise ValueError(('failed potential', row))
        spans.append(max(price.values())-min(price.values()))
    return len(states), len(arcs), tuple(spans)


def counts(gaps):
    """Finite linear counts, charging both terminal H runs if applicable."""
    from itertools import groupby
    types = [min(2, sum(1 for _ in items)) for zero, items in groupby(gaps, key=lambda a: a == 0)
             if zero]
    y = types.count(1)
    f = sum(u == 1 and (i == 0 or types[i-1] != 1) for i, u in enumerate(types))
    return triple_profile.counts(gaps)+(y, f)


if __name__ == '__main__':
    print('States, edges, potential spans', certify(forms()))
