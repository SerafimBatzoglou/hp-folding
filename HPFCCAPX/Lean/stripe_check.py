"""Direct finite FCC enumeration for the interior visit count."""
from itertools import product, permutations

dirs = {a for s, t in product((-1, 1), repeat=2) for a in permutations((s, t, 0))}
assert len(dirs) == 12


def cart(X, Y, Z):
    return X+Y+Z, Y-Z, X


def count(widths, index, remove=False):
    prev, left, right, nxt = widths
    a = (-left-prev, -left, 0, right, right+nxt)
    black = set()
    main = []
    for offset in (-1, 0, 1):
        i = index + offset
        for u, v in product(range(-1, 2), repeat=2):
            if remove and (offset, u, v) == (0, 0, 1):
                continue
            c = 5*(u+i//2) - i
            for x in range(a[1+offset], a[3+offset]+1):
                point = cart(x, c-1, v)
                assert point not in black
                black.add(point)
                if (offset, u, v) == (0, 0, 0):
                    main.append((x, point))
    total = 0
    for x, (l, m, n) in main:
        degree = sum((l+r, m+s, n+t) in black for r, s, t in dirs)
        if not remove:
            target = 9 - 2*(x in (-left, right)) + (x == 0) + 2*(abs(x) <= 1)
            assert degree == target
        total += degree
    word = "PH"*left + "H" + "HP"*right
    touched = {j for i, (l, r) in enumerate(zip(word, word[1:])) if l != r for j in (i, i+1)}
    h = word.count("H")
    assert h == len(main) and len(touched) == 2*h-2
    assert (total < 9*h+3) if remove else (total == 9*h+3)
    assert (2*total+3*len(touched) < 24*h) if remove else (2*total+3*len(touched) == 24*h)
    return h


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    cases = list(product(product(range(3, 7), repeat=4), range(-2, 2)))
    n = sum(count(w, i) for w, i in cases)
    assert n == sum(count(w, i, True) for w, i in cases)
    print(f"{len(cases)} neighborhoods, {n} interior H sites, {len(cases)} missing-stripe controls")
