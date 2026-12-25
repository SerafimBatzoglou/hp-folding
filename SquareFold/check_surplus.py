"""Check literal two-copy matchings and independent circular interval optima."""

from collections import Counter
from itertools import product
from random import Random

from check_balance import optimal
from check_recover import cyclic
from priced import maximum
from ranks import statistics
from surplus import bound, credit, shifts


def inspect(w, c, flip=False):
    a, s, l = (w.count(t) for t in "XSL")
    b = s + l
    if not a > b > 0:
        return
    h = maximum(w)[0]
    f = optimal(w.replace("L", "Y").replace("S", "Y"))
    e, m, _ = statistics(w)
    assert h >= bound(w)
    total = weight = events = internal = 0
    for pairs, marks in shifts(w, flip):
        assert cyclic([i for i,j in pairs], 1)
        assert cyclic([j for i,j in pairs], -1)
        assert all((w[i] == "X") != (w[j] == "X") for i,j in pairs)
        pay = sum(3 + ("S" in (w[i], w[j])) for i,j in pairs)
        assert len(pairs) <= 2*f and pay <= 2*h
        total += len(pairs)
        weight += pay
        events += len(marks)
        internal += sum(shared for i,t,shared in marks)
        c["shifts"] += 1
    assert events == credit(w) >= b
    assert total == 2*a*b-b*b+events
    q = 2*a*(4*b-l)-4*b*b+l*l
    assert weight >= q + 3*events + m
    assert 2*a*h >= weight
    c["circles"] += 1
    c["shared last slots"] += internal
    c["all recoveries"] += events
    c["improved S50 half-weight bound"] += ((q + 3*events + m + 2*a-1)//(2*a) >
                                            (q + 3*e + m + 2*a-1)//(2*a))


def main():
    counts = Counter()
    for n in range(3, 12):
        for w in map("".join, product("XSL", repeat=n)):
            inspect(w, counts)
    print(counts, flush=True)
    rng = Random(738472)
    for _ in range(500):
        a = rng.randint(3, 110)
        letters = list("X"*a) + rng.choices("LS", k=rng.randrange(1, a))
        rng.shuffle(letters)
        inspect("".join(letters), counts, True)
    print(counts)


if __name__ == "__main__":
    main()
