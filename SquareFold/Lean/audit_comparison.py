"""Check reversal of exceptional indices and paid scores directly on small walks."""

from itertools import combinations


def paths(n):
    if not n:
        yield ()
        return

    def add(p):
        if len(p) == n:
            yield tuple(p)
            return
        x, y = p[-1]
        for v in ((x + 1, y), (x - 1, y), (x, y - 1), (x, y + 1)):
            if v not in p:
                yield from add(p + [v])

    yield from add([(0, 0)])


def cuts(p):
    r = {}
    for j, ((x, y), (u, v)) in enumerate(zip(p, p[1:]), start=1):
        if y != v:
            r.setdefault(max(y, v), set()).add(j)
    return r


def edges(p):
    return frozenset(
        (a, b)
        for a, b in combinations(range(len(p)), 2)
        if a + 1 < b and abs(p[a][0] - p[b][0]) + abs(p[a][1] - p[b][1]) == 1
    )


def main():
    total = cases = classes = 0
    for n in range(10):
        variants = set()
        for p in paths(n):
            total += 1
            c = cuts(p)
            assert cuts(p[::-1]) == {y: {n - i for i in s} for y, s in c.items()}
            e = edges(p)
            assert edges(p[::-1]) == {(n - 1 - b, n - 1 - a) for a, b in e}
            variants.add((max(map(len, c.values()), default=0), e))
        classes += len(variants)
        for t in range(2**n):
            selected = {i for i in range(n) if t >> i & 1}
            rev = {n - i - 1 for i in selected}
            best = {}
            for k, e in variants:
                paid = sum(a in selected and b in selected for a, b in e)
                assert paid == sum(n - 1 - a in rev and n - 1 - b in rev for a, b in e)
                best[k] = max(best.get(k, 0), paid)
                cases += 1
            for threshold in (1, 2, 4, 12):
                top = max(v for k, v in best.items() if k <= threshold)
                assert all(
                    max(2, top) >= max(2, v) for k, v in best.items() if k <= threshold
                )
    print(
        total,
        "rooted walks,",
        classes,
        "distinct crossing and contact patterns,",
        cases,
        "pattern/site-set pairs",
    )


if __name__ == "__main__":
    main()
