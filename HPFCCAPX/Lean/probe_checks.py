"""Independent checks of the anchored decoder and two-bit comparison."""
from itertools import product

from turn_windows import windows


def probe(n, bonds):
    through, turns = {}, [set(), set()]
    for (s, i), (t, j) in bonds:
        if s == t:
            turns[s].update(((i, j), (j, i)))
        else:
            through[i] = j
    for i, j in through.items():
        for sign in (-1, 1):
            if not all(0 <= k < n for k in (i, j, i+2*sign, j+2*sign)):
                continue
            p, q = j+sign, j+2*sign
            if (p, q) not in turns[1]:
                continue
            # Read the direction from the input turn only.
            d = q-p
            left, right = i+d, i+d+d
            assert (left, right) in turns[0]
            other = i+3*d
            if other not in through or not 0 <= other < n:
                yield False, i != j, sign
                continue
            k = through[other]
            assert k == j+3*d
            assert (k+left-right, k+2*(left-right)) == (q, p)
            yield True, i != j, sign


def windows_check():
    rows = [item for n in range(3, 10) for skew in (-1, 0, 1)
            for bonds in windows(n, skew) for item in probe(n, bonds)]
    assert set(rows) == set(product((False, True), (False, True), (-1, 1)))
    print(f"{len(rows)} anchored turns, {sum(d for _, d, _ in rows)} shifted, "
          f"{sum(r for r, _, _ in rows)} reciprocal, "
          f"{sum(not r for r, _, _ in rows)} without a second source anchor in the window")


def compare():
    words = list(product((0, 1), repeat=2))
    accepted = 0
    for a, c, x, b, y, z in product(words, repeat=6):
        required, ab, bc = set(), set(), set()
        for j in range(2):
            required.update(((j, 0, a[j]), (j, 1, 0), (j, 1, 1), (j, 2, c[j])))
            ab.update(((j, 0, x[j]), (j, 1, b[j])))
            bc.update(((j, 1, 1-y[j]), (j, 2, z[j])))
        ok = required <= ab | bc
        assert ok == (a == x and b == y and c == z)
        if ok:
            assert ab.isdisjoint(bc) and required == ab | bc
            accepted += 1
    assert accepted == 64
    print(f"{accepted} of {len(words)**6} two-bit assignments cover all requests")


if __name__ == "__main__":
    windows_check()
    compare()
