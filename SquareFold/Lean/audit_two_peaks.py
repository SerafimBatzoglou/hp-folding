"""Exhaust the simultaneous two-arm estimate on partitions through mass 13."""
from itertools import product


def partitions(n, ceiling):
    if n == 0:
        yield ()
    for top in range(1, min(n, ceiling) + 1):
        for tail in partitions(n - top, top):
            yield (top,) + tail


def packed(mass, cap):
    if cap <= 0:
        assert mass <= 0
        return ()
    copies, rem = divmod(max(0, mass), cap)
    return (cap,) * copies + (rem,)


def profile(values):
    return tuple(sum(x >= i for x in values) for i in range(1, max(values, default=0)+1))


def layers(left, right):
    return sum(a*b for a, b in zip(left, right))


def packings(xs):
    mass, n, t = sum(xs), len(xs), xs[0]
    # A singleton admits arbitrarily low pair bounds.
    for bound in {t+xs[1] if n > 1 else -2, 2*t+1}:
        h = min(t, bound-t)
        for e in {mass, mass-2}:
            assert e <= t + (n-1)*h
            two = (t-1,) + packed(e-n+1-t, h-1)
            one = packed(e-n, t-1)
            yield profile(two), profile(one)


def check():
    data = [(x, set(packings(x))) for m in range(1, 14) for x in partitions(m, m)]
    checks = tight = 0
    for (xs, xp), (ys, yp) in product(data, repeat=2):
        score = sum(min(x, y) for x in xs for y in ys)
        base = len(xs)*len(ys)
        for (x, _), (y, plain) in product(xp, yp):
            joint = base + layers(x, y)
            separate = base + layers(x, plain)
            if max(joint, separate) > score:
                raise AssertionError((xs, ys, x, y, plain, score, joint, separate))
            tight += joint > separate
            checks += 1
    print(f"{len(data)} partitions, {checks} simultaneous comparisons, "
          f"{tight} improved by the second peak")


if __name__ == "__main__":
    check()
