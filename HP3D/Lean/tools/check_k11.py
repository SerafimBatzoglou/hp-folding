"""Independent integer check of the k=11 local prices. No solver required."""
from itertools import combinations, product, chain
from collections import Counter, defaultdict
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

prices = {}
used = set()
for line in Path(__file__).with_name("k11.txt").read_text().splitlines():
    k, v = line.split()
    key = k[0], tuple(map(int, k[1:]))
    assert key not in prices
    prices[key] = int(v)


def price(kind, digits):
    key = kind, digits
    if key in prices:
        used.add(key)
        return prices[key]
    return 0


def corners(kind, leading, records):
    return price(kind, leading + tuple(chain.from_iterable(sorted(records))))


def dist(x, y):
    return sum((i-j)**2 for i, j in zip(x, y))


D = {v for v in product((-1, 0, 1), repeat=3) if sum(x*x for x in v) == 2}
link = {i: {j for j in D if dist(i, j) == 2} for i in D}
crowns = {frozenset(link[i] | {i}) for i in D}
faces = {frozenset(t) for t in combinations(D, 3)
         if all(j in link[i] for i, j in combinations(t, 2))}
assert (len(D), len(crowns), len(faces)) == (12, 12, 8)


def metrics(o):
    if o in crowns:
        return 1, 2, 0, 0
    if o in faces:
        return 0, 1, 0, 0
    n, slots = 0, set()
    for b in D - o:
        e = o & link[b]
        if len(e) == 1:
            n += 1
        if len(e) != 2 or dist(*e) != 4:
            continue
        n += 2
        for r in e:
            q = tuple(i-j for i, j in zip(r, b))
            t, = [t for t in faces if q in t and r in t]
            slots.add((t, r))
    return 0, 0, n, len(slots)


def stars():
    labels = set()
    count = 0
    for mask in range(4096):
        o = frozenset(x for i, x in enumerate(sorted(D)) if (mask >> i) & 1)
        ridge, f, n, s = metrics(o)
        entries = [[(u, link[u]-t) for u in t] for t in faces]
        for size in range(3):
            for marked in combinations(o, size):
                m = set(marked)
                loss = len(o) + 3*(size == 2) - sum(1+len(link[i] & o) for i in m)
                goal = 19*len(o) - 63*bool(m) - 44*ridge + 6*f + 9*n + 90*s
                fees = [0, 0]
                for row in entries:
                    mixed = [(len(ext & o), int(i in m), len(ext & m))
                             for i, ext in row if i in o]
                    if len(mixed) == 2:
                        labels.add((int(loss > 0), *sorted(mixed)))
                    for h in (0, 1):
                        if len(mixed) == 2:
                            fees[h] += corners('B', (h, int(loss > 0)), mixed)
                        record = [(int(h ^ (i in o)) + 2*(i in m),
                                   sum(h ^ (j in o) for j in ext)) for i, ext in row]
                        fees[h] += corners('C', (h,), record)
                assert max(fees[0], fees[1] + 4*goal) <= 2976*loss, (o, m, fees)
                count += 1
    assert count == 96256 and len(labels) == 53
    print(count, "stars in each color,", len(labels), "balanced labels")
    return labels


def balanced(labels):
    # Rows are black vertices, columns white. A row/column assigns
    # a descriptor to each incident mixed edge in the indicated order.
    by = defaultdict(list)
    for bad, x, y in labels:
        for a, b in {(x, y), (y, x)}:
            by[(a[:2], b[:2])].append((bad, a, b))
    count = 0
    for matrix in product(product(range(3), range(2)), repeat=4):
        def flip(t):
            return 2-t[0], t[1]

        choices = (by[matrix[:2]], by[matrix[2:]],
                   by[tuple(map(flip, matrix[::2]))], by[tuple(map(flip, matrix[1::2]))])
        for vertices in product(*choices):
            total = sum(corners('B', (int(i < 2), v[0]), v[1:])
                        for i, v in enumerate(vertices))
            for i, j in product(range(2), repeat=2):
                if matrix[2*i+j] != (1, 0):
                    continue
                a, b = vertices[i], vertices[2+j]
                t = a[0], a[2-j][1], a[1+j][2], b[0], b[2-i][1], b[1+i][2]
                u = t[0], t[2], t[1], t[3], t[5], t[4]
                total -= price('E', t) - price('E', u)
            assert total >= 0, (vertices, total)
            count += 1
    assert count == 69884
    print(count, "balanced arrangements")


def all_tetrahedra():
    pairs = list(combinations(range(4), 2))
    count = 0
    for h in product(range(2), repeat=4):
        mixed = [(i, j) for i, j in pairs if h[i] != h[j]]
        for bits in product(range(2), repeat=len(mixed)):
            mark = dict(zip(mixed, bits))
            if any(sum(mark.get(t, 0) for t in pairs if i in t) > 2 for i in range(4)):
                continue
            for values in product(range(3), repeat=6):
                rec = [[] for _ in h]
                for (i, j), b in zip(pairs, values):
                    z = 2*mark.get((i, j), 0)
                    rec[i].append((h[j]+z, b))
                    rec[j].append((h[i]+z, b))
                assert sum(corners('C', (a,), r) for a, r in zip(h, rec)) >= 0
                count += 1
    print(count, "tetrahedron arrangements including four-cycles")


if __name__ == '__main__':
    balanced(stars())
    all_tetrahedra()
    assert used == set(prices)
    print("Nonzero prices", dict(Counter(k for k, _ in prices)))
