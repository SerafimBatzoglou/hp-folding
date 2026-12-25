"""Compare the nine required keys directly against the padded-box bound."""
from itertools import product
from math import isqrt
from random import Random


def trial(g, active, n, rng):
    d = isqrt(g) + 1
    left, right = list(range(g)), list(range(g))
    rng.shuffle(left)
    rng.shuffle(right)
    addresses, occupied = set(), set()
    for i in range(g):
        u, col = divmod(i, d)
        slots = [3*g + 7*i + j for j in range(7)]
        if i in active:
            slots += [left[i], 2*g+i, g+right[i]]
        assert addresses.isdisjoint(slots)
        addresses.update(slots)
        for t in range(0 if i in active else 1, n, 1 if i in active else 2):
            occupied.update((t, u, 7*col + j) for j in range(7))
    missing = g - len(active)
    unused = 10*g - len(addresses)
    assert unused == 3*missing
    box = set(product(range(-1, n+1), range(-1, d+1), range(-1, 7*d+1)))
    assert occupied <= box and len(occupied) == 7*n*(g+len(active))//2
    holes = box - occupied
    lost = set()
    for t, u, v in occupied:
        for marker, row in [(t, u), (t-1, u+1-t%2), (t+1, u-t%2)]:
            for z in (v-1, v, v+1):
                if (marker, row, z) not in occupied:
                    assert (marker, row, z) in holes
                    lost.add((t, u, v))
    assert len(lost) <= 27*len(holes)
    assert len(holes) <= (7*missing+64*isqrt(g))*n+142*g
    assert 48*(len(lost)+unused*3*n//2) <= 200000*((missing+isqrt(g))*n+g)
    return len(occupied), len(lost), len(holes) > 0 and len(lost) > 0 and missing == 0


if __name__ == "__main__":
    rng = Random(411)
    cases = [(g, {i for i in range(g) if mask >> i & 1}, n)
             for g in range(1, 9) for mask in range(1 << g) for n in (2, 8)]
    for g in (9, 15, 16, 17, 24, 25, 26, 49):
        cases += [(g, set(rng.sample(range(g), m)), 216) for m in (0, g//2, g-1, g)]
    checks = [trial(*c, rng) for c in cases]
    assert any(test for _, _, test in checks)  # Perfect packings still have a boundary.
    print(len(cases), "arrays,", sum(x for x, _, _ in checks), "visits,",
          sum(y for _, y, _ in checks), "excluded by the nine-key test")
