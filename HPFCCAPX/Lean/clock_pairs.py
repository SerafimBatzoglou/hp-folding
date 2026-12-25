"""Exhaust the minimum even cycle without testing any third layer.

Construct adjacent rows by matching the actual interval labels.  Enumerate
all ways of designating at most one arm of each even type.  Retain an
explicit failure when the spacing requirement on the designations is dropped.
"""
from itertools import product

Q = 16
arms = list(product(range(Q), (-1, 1)))


def flip(x):
    return x[0], -x[1]


def label(x):
    return (x[0] - int(x[1] < 0)) % Q


def destination(x):
    return (x[0] + 2*x[1]) % Q, x[1]


def check():
    adjacent = [(x, y) for x, y in product(arms, repeat=2)
                if label(x) == label(flip(y))]
    assert len(adjacent) == 4*Q
    masks = tests = passes = failures = 0
    example = None
    for choices in product((-1, 0, 1), repeat=Q//2):
        turns = {(2*i, s) for i, s in enumerate(choices) if s}
        spaced = all(not choices[(i//2-s) % (Q//2)] for i, s in turns)
        masks += int(spaced)
        for x, y in adjacent:
            # The only matches to test are the two actual normal destinations
            # and arbitrary pairs of designated facing arms.
            xs = {destination(x)}
            ys = {destination(y)}
            if x in turns:
                xs.update(map(flip, turns))
            if y in turns:
                ys.update(map(flip, turns))
            witnesses = [(a, b) for a, b in product(xs, ys)
                         if label(a) == label(flip(b))]
            if spaced:
                tests += 1
                passes += len(witnesses)
                assert bool(witnesses) == (x[1] == y[1])
                for a, b in witnesses:
                    if a[1] == b[1]:
                        assert (a, b) == (destination(x), destination(y))
            elif witnesses and x[1] != y[1]:
                failures += 1
                if example is None or len(turns) < len(example[0]):
                    example = (sorted(turns), (x, y), witnesses[0])
    assert failures and example and len(example[0]) == 2
    print(f"{masks} guarded masks, {tests} lower pairs, {passes} compatible quadruples")
    print(f"{failures} flipped pairs under unguarded masks")
    print("Two-designation counterexample without spacing", example)


if __name__ == "__main__":
    check()
