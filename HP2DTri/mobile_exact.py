"""Optional small-instance check against optimal walks, including both tails."""
from fractions import Fraction
from itertools import product

from checks import audit, maps
from mobile import plans
from ports import upper
from rows import ends


def exact():
    words = ["".join(x) for n in range(11) for x in product("HP", repeat=n)]
    best = len(words)
    lowest = Fraction(1)
    first = None
    previous = -1
    for w, choices in zip(words, plans(words), strict=True):
        n = len(w)
        if previous != n:
            contacts = set(maps(n))
            previous = n
        eligible = sum(1 << (n * i + j) for i in range(n) for j in range(i - 1)
                       if w[i] == w[j] == "H")
        opt = max((c & eligible).bit_count() for c in contacts)
        score, walk = max(choices, key=lambda p: p[0])
        assert score == audit(w, walk)
        assert score <= opt <= upper(ends(w)[1])
        assert 3 * score >= 2 * opt and 7 * score >= 5 * opt - 39
        if score < opt:
            best -= 1
            if Fraction(score, opt) < lowest:
                lowest = Fraction(score, opt)
                first = w, score, opt
    print(len(words), "exact comparisons,", best, "optimal, minimum positive-OPT ratio",
          lowest, "first attained at", first)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    exact()
